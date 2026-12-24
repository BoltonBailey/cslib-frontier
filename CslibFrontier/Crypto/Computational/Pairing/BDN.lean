/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Pairing.BLS
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.Uniform.ZModSMul

/-!
# BDN compact multi-signatures: algebraic core and typed ROM KOSK step

This module formalizes the algebraic core of the Boneh–Drijvers–Neven (BDN) weighted BLS
multi-signature scheme (after [BonehDrijversNeven2018]) over an arbitrary (asymmetric, Type-3)
bilinear map `e : G₀ →ₗ[F] G₁ →ₗ[F] GT`, together with a **fixed-group typed random-oracle model
(ROM) intermediate step** for unweighted BLS multi-signatures in the **knowledge-of-secret-key
(KOSK)** model (after [Boldyreva2003]), where the adversary hands over co-signer secret keys
directly.

This module does **not** prove the full plain-public-key or proof-of-possession multi-signature
theorems of [BonehDrijversNeven2018]: proof-of-possession (PoP) registration and verification and
the plain public-key forking reduction (`Pairing.BDN.Forking`) are not formalized here. Word-level
`IsOraclePPT` certification of `koskToBls` and asymptotic KOSK unforgeability under `CoCDH` live
in `CslibFrontier.Crypto.Computational.Pairing.BDN.Security` (`koskToBlsWord`,
`isOraclePPT_koskToBlsWord`, `runWith_koskToBlsWord_eq_koskToBls`, `CoCDH.koskWordUnforgeable`).

For a list of public keys `L = [pk₁, …, pkₙ]` and key-aggregation weights `a : G₁ → List G₁ → F`,
the algebraic scheme is:

* **Key aggregation**: `apk := ∑ᵢ a(pkᵢ, L) • pkᵢ` (`keyAgg`).
* **Signing** by `skᵢ` on hash point `h`: `σᵢ := (a(pkᵢ, L) * skᵢ) • h` (`sign`).
* **Aggregation**: sum `sigs.sum` of signature shares, or weighted sum
  `∑ᵢ a(pkᵢ, L) • σᵢ` of plain BLS signatures (`aggregateWeighted`).
* **Verification**: `e(σ, g₁) = e(h, apk)` (`multiVerify`), two pairings independent of `n`.

## Main definitions

* `Cslib.Crypto.BDN.keyAgg`, `Cslib.Crypto.BDN.sign`, `Cslib.Crypto.BDN.aggregateWeighted`,
  `Cslib.Crypto.BDN.multiVerify`, `Cslib.Crypto.BDN.plainMultiVerify`: algebraic BDN key
  aggregation, share signing, weighted aggregation, raw pairing verification, and standalone
  plain-public-key verification (requiring `L ≠ []` and `L.Nodup`).
* `Cslib.Crypto.BDN.KoskOutput`, `Cslib.Crypto.BDN.KoskForger`,
  `Cslib.Crypto.BDN.KoskForger.CallBounded`, `Cslib.Crypto.BDN.koskKeys`,
  `Cslib.Crypto.BDN.KoskWins`, `Cslib.Crypto.BDN.koskGame`, `Cslib.Crypto.BDN.koskToBls`:
  fixed-group typed ROM KOSK unweighted multi-signature game and its zero-loss reduction to
  single-signer typed BLS (`PairingGroupFamily.blsTypedROMScheme`).

## Main results

* `Cslib.Crypto.BDN.multiVerify_honest`, `Cslib.Crypto.BDN.multiVerify_weighted_of_verify`,
  `Cslib.Crypto.BDN.plainMultiVerify_honest`,
  `Cslib.Crypto.BDN.plainMultiVerify_weighted_of_verify`: correctness of honest share aggregation
  and of weighted aggregation of valid plain signatures for both `multiVerify` and
  `plainMultiVerify`.
* `Cslib.Crypto.BDN.keyAgg_perm`, `Cslib.Crypto.BDN.multiVerify_perm`,
  `Cslib.Crypto.BDN.plainMultiVerify_perm`: permutation invariance of key aggregation and
  verification.
* `Cslib.Crypto.BDN.unweighted_rogueKey_attack`: with constant weight `1`, the rogue key
  `pk₂ := β • g₁ - pk₁` makes `β • h` verify for `[pk₁, pk₂]`.
* `Cslib.Crypto.BDN.uniform_keyAgg`: in a prime-order group `G` of order `q`, for any
  duplicate-free key list `L` containing a nonzero honest key `pk₁` and any fixed weights for the
  remaining keys, drawing `pk₁`'s weight uniformly from `ZMod q` makes `keyAgg` uniform on `G`.
* `Cslib.Crypto.BDN.keyAgg_sub_of_agree`, `Cslib.Crypto.BDN.koskExtract_verify`,
  `Cslib.Crypto.BDN.forkExtract_eq`, `Cslib.Crypto.BDN.forkExtract_coCdh`: algebraic cancellation,
  zero-loss KOSK extraction, and two-run forking extraction.
* `Cslib.Crypto.BDN.KoskForger.CallBounded.koskToBls`,
  `Cslib.Crypto.BDN.succProbability_koskGame_le_single`,
  `Cslib.Crypto.BDN.succProbability_koskGame_le_coCdh`: intermediate fixed-group typed ROM
  zero-loss KOSK reduction to single-signer typed BLS and Coron co-CDH bound.

## References

* [D. Boneh, M. Drijvers, G. Neven, *Compact Multi-Signatures for Smaller Blockchains*,
  ASIACRYPT 2018][BonehDrijversNeven2018].
* [A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*, PKC 2003][Boldyreva2003].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5.1 (Theorem 15.1, eq. (15.9), p. 629).
-/

public section

namespace Cslib.Crypto.BDN

open Cslib.Probability Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature OracleComp
open scoped ENNReal NNReal

/-! ### The algebraic scheme -/

section Algebraic

variable {F G₀ G₁ GT : Type*} [CommSemiring F] [AddCommMonoid G₀] [AddCommMonoid G₁]
  [AddCommMonoid GT] [Module F G₀] [Module F G₁] [Module F GT]

/-- The BDN aggregate public key `apk := ∑ᵢ a(pkᵢ, L) • pkᵢ` of the key list `L`. -/
@[expose] def keyAgg (a : G₁ → List G₁ → F) (L : List G₁) : G₁ :=
  (L.map fun pk => a pk L • pk).sum

/-- The BDN signature share `(a(pk, L) * sk) • h` of signer `(sk, pk)` in `L` on hash point
`h`. -/
@[expose] def sign (a : G₁ → List G₁ → F) (sk : F) (pk : G₁) (L : List G₁) (h : G₀) : G₀ :=
  (a pk L * sk) • h

/-- Weighted aggregation of plain BLS signatures `σᵢ = skᵢ • h`: `∑ᵢ a(pkᵢ, L) • σᵢ`. -/
@[expose] def aggregateWeighted (a : G₁ → List G₁ → F) (L : List G₁) (sigs : List G₀) : G₀ :=
  (List.zipWith (fun pk σ => a pk L • σ) L sigs).sum

/-- Raw algebraic BDN multi-signature pairing equation for key list `L`:
`e(σ, g₁) = e(h, keyAgg a L)`. This raw equation does **not** check `L ≠ []` or `L.Nodup`
(it is intentionally shared with `KoskWins`, where `koskKeys` repeats `pk` `mult` times, and is
trivially satisfied by `L = []` or `L = List.replicate q pk` with `σ = 0`). For standalone
plain-public-key BDN verification enforcing `L ≠ [] ∧ L.Nodup`, use `plainMultiVerify`. -/
@[expose] def multiVerify (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) (a : G₁ → List G₁ → F)
    (L : List G₁) (h σ : G₀) : Prop :=
  e σ g₁ = e h (keyAgg a L)

instance [DecidableEq GT] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) (a : G₁ → List G₁ → F)
    (L : List G₁) (h σ : G₀) : Decidable (multiVerify e g₁ a L h σ) :=
  inferInstanceAs (Decidable (e σ g₁ = e h (keyAgg a L)))

/-- Standalone plain-public-key BDN multi-signature verifier for key list `L`: requires `L` to be
non-empty and duplicate-free (`L ≠ [] ∧ L.Nodup`) in addition to the raw pairing equation
`multiVerify e g₁ a L h σ`. -/
@[expose] def plainMultiVerify (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁) (a : G₁ → List G₁ → F)
    (L : List G₁) (h σ : G₀) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ multiVerify e g₁ a L h σ

instance [DecidableEq G₁] [DecidableEq GT] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁)
    (a : G₁ → List G₁ → F) (L : List G₁) (h σ : G₀) :
    Decidable (plainMultiVerify e g₁ a L h σ) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

variable (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁)

/-- Honest shares against a fixed key list `L` pair like the corresponding weighted keys. -/
private theorem pair_sum_honest (a : G₁ → List G₁ → F) (L : List G₁) (h : G₀) (sks : List F) :
    e (sks.map fun sk => sign a sk (sk • g₁) L h).sum g₁ =
      e h ((sks.map (· • g₁)).map fun pk => a pk L • pk).sum := by
  induction sks with
  | nil => simp
  | cons sk sks ih =>
    simp only [List.map_cons, List.sum_cons, map_add, LinearMap.add_apply]
    rw [ih]
    simp only [sign, map_smul, LinearMap.smul_apply, mul_smul]

/-- **Correctness** (after [BonehDrijversNeven2018]): honest BDN signature shares for the signers
`L = sks.map (· • g₁)` sum to a valid multi-signature for `L`. -/
theorem multiVerify_honest (a : G₁ → List G₁ → F) (sks : List F) (h : G₀) :
    multiVerify e g₁ a (sks.map (· • g₁)) h
      (sks.map fun sk => sign a sk (sk • g₁) (sks.map (· • g₁)) h).sum :=
  pair_sum_honest e g₁ a _ h sks

/-- **Correctness of `plainMultiVerify`** (after [BonehDrijversNeven2018]): honest BDN signature
shares for a non-empty list `sks` with duplicate-free public keys `sks.map (· • g₁)` satisfy
`plainMultiVerify`. -/
theorem plainMultiVerify_honest (a : G₁ → List G₁ → F) (sks : List F) (h : G₀)
    (hne : sks ≠ []) (hnd : (sks.map (· • g₁)).Nodup) :
    plainMultiVerify e g₁ a (sks.map (· • g₁)) h
      (sks.map fun sk => sign a sk (sk • g₁) (sks.map (· • g₁)) h).sum :=
  ⟨by simpa using hne, hnd, multiVerify_honest e g₁ a sks h⟩

/-- Weighted sums of individually valid signatures pair like the weighted keys. -/
private theorem pair_sum_weighted (h : G₀) (w : G₁ → F) :
    ∀ (L : List G₁) (sigs : List G₀), L.length = sigs.length →
      (∀ i (h₁ : i < sigs.length) (h₂ : i < L.length), e sigs[i] g₁ = e h L[i]) →
      e (List.zipWith (fun pk σ => w pk • σ) L sigs).sum g₁ = e h (L.map fun pk => w pk • pk).sum
  | [], _, _, _ => by simp
  | _ :: _, [], hlen, _ => by simp at hlen
  | pk :: L, σ :: sigs, hlen, hv => by
    have h0 := hv 0 (by simp) (by simp)
    simp only [List.getElem_cons_zero] at h0
    have ih := pair_sum_weighted h w L sigs (by simpa using hlen)
      fun i h₁ h₂ => by
        have := hv (i + 1) (by simpa using h₁) (by simpa using h₂)
        simpa only [List.getElem_cons_succ] using this
    simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons, map_add,
      LinearMap.add_apply, ih, map_smul, LinearMap.smul_apply, h0]

/-- **Correctness of weighted aggregation** (after [BonehDrijversNeven2018]): plain BLS signatures
that are individually valid for the keys of `L` combine with weights `a(pkᵢ, L)` into a valid
multi-signature for `L`. -/
theorem multiVerify_weighted_of_verify (a : G₁ → List G₁ → F) (L : List G₁) (h : G₀)
    (sigs : List G₀) (hlen : L.length = sigs.length)
    (hv : ∀ i (h₁ : i < sigs.length) (h₂ : i < L.length), e sigs[i] g₁ = e h L[i]) :
    multiVerify e g₁ a L h (aggregateWeighted a L sigs) :=
  pair_sum_weighted e g₁ h (fun pk => a pk L) L sigs hlen hv

/-- **Correctness of weighted aggregation for `plainMultiVerify`** (after
[BonehDrijversNeven2018]): individually valid plain BLS signatures for a non-empty duplicate-free
key list `L` combine with weights `a(pkᵢ, L)` into a multi-signature accepted by
`plainMultiVerify`. -/
theorem plainMultiVerify_weighted_of_verify (a : G₁ → List G₁ → F) (L : List G₁) (h : G₀)
    (sigs : List G₀) (hne : L ≠ []) (hnd : L.Nodup) (hlen : L.length = sigs.length)
    (hv : ∀ i (h₁ : i < sigs.length) (h₂ : i < L.length), e sigs[i] g₁ = e h L[i]) :
    plainMultiVerify e g₁ a L h (aggregateWeighted a L sigs) :=
  ⟨hne, hnd, multiVerify_weighted_of_verify e g₁ a L h sigs hlen hv⟩

/-- **Order invariance of key aggregation**: permuting `L₁` to `L₂` preserves `keyAgg`, provided
the weights agree on every key in `L₁`. -/
theorem keyAgg_perm {a : G₁ → List G₁ → F} {L₁ L₂ : List G₁} (hp : L₁.Perm L₂)
    (ha : ∀ pk ∈ L₁, a pk L₁ = a pk L₂) : keyAgg a L₁ = keyAgg a L₂ := by
  unfold keyAgg
  rw [List.map_congr_left fun pk hpk => by rw [ha pk hpk]]
  exact (hp.map _).sum_eq

/-- **Order invariance of verification**: a multi-signature for `L₁` verifies for any permutation
`L₂` when the weights agree on every key in `L₁`. -/
theorem multiVerify_perm {a : G₁ → List G₁ → F} {L₁ L₂ : List G₁} (hp : L₁.Perm L₂)
    (ha : ∀ pk ∈ L₁, a pk L₁ = a pk L₂) (h σ : G₀) :
    multiVerify e g₁ a L₁ h σ ↔ multiVerify e g₁ a L₂ h σ := by
  unfold multiVerify
  rw [keyAgg_perm hp ha]

/-- **Order invariance of `plainMultiVerify`**: permuting `L₁` to `L₂` preserves
`plainMultiVerify` when the weights agree on every key in `L₁`. -/
theorem plainMultiVerify_perm {a : G₁ → List G₁ → F} {L₁ L₂ : List G₁} (hp : L₁.Perm L₂)
    (ha : ∀ pk ∈ L₁, a pk L₁ = a pk L₂) (h σ : G₀) :
    plainMultiVerify e g₁ a L₁ h σ ↔ plainMultiVerify e g₁ a L₂ h σ := by
  unfold plainMultiVerify
  have hnil : L₁ ≠ [] ↔ L₂ ≠ [] := by
    simp only [ne_eq, ← List.length_eq_zero_iff, hp.length_eq]
  rw [hnil, hp.nodup_iff, multiVerify_perm e g₁ hp ha h σ]

end Algebraic

/-! ### Rogue keys and weight cancellation -/

section GroupAlgebra

variable {F G₀ G₁ GT : Type*} [CommRing F] [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
  [Module F G₀] [Module F G₁] [Module F GT]

/-- **Rogue-key attack on unweighted aggregation**: with constant weight `1`, for any honest key
`pk₁`, hash point `h`, and scalar `β`, the rogue key `pk₂ := β • g₁ - pk₁` makes `β • h` a valid
multi-signature for `[pk₁, pk₂]`. -/
theorem unweighted_rogueKey_attack (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ pk₁ : G₁) (h : G₀) (β : F) :
    multiVerify e g₁ (fun _ _ => 1) [pk₁, β • g₁ - pk₁] h (β • h) := by
  simp [multiVerify, keyAgg, map_smul]

/-- Two aggregate keys of the same duplicate-free list `L ∋ pk` whose weights agree on every key
other than `pk` differ by `(a₁(pk, L) - a₂(pk, L)) • pk`. -/
theorem keyAgg_sub_of_agree {a₁ a₂ : G₁ → List G₁ → F} {L : List G₁} {pk : G₁}
    (hnd : L.Nodup) (hmem : pk ∈ L) (hagree : ∀ x ∈ L, x ≠ pk → a₁ x L = a₂ x L) :
    keyAgg a₁ L - keyAgg a₂ L = (a₁ pk L - a₂ pk L) • pk := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hmem
  have hnd' := List.nodup_append.mp hnd
  have hnot₁ : pk ∉ l₁ := fun h => hnd'.2.2 pk h pk List.mem_cons_self rfl
  have hnot₂ : pk ∉ l₂ := (List.nodup_cons.mp hnd'.2.1).1
  have h1 : l₁.map (fun x => a₁ x (l₁ ++ pk :: l₂) • x) =
      l₁.map (fun x => a₂ x (l₁ ++ pk :: l₂) • x) :=
    List.map_congr_left fun x hx => by
      rw [hagree x (List.mem_append_left _ hx) fun h => hnot₁ (h ▸ hx)]
  have h2 : l₂.map (fun x => a₁ x (l₁ ++ pk :: l₂) • x) =
      l₂.map (fun x => a₂ x (l₁ ++ pk :: l₂) • x) :=
    List.map_congr_left fun x hx => by
      rw [hagree x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) fun h => hnot₂ (h ▸ hx)]
  simp only [keyAgg, List.map_append, List.map_cons, List.sum_append, List.sum_cons, h1, h2,
    sub_smul]
  abel

end GroupAlgebra

/-! ### Algebraic extraction lemmas -/

section FieldExtraction

variable {F G₀ G₁ GT : Type*} [Field F] [AddCommGroup G₀] [AddCommGroup G₁] [AddCommGroup GT]
  [Module F G₀] [Module F G₁] [Module F GT] (e : G₀ →ₗ[F] G₁ →ₗ[F] GT) (g₁ : G₁)

/-- **Zero-loss KOSK extraction for unweighted multi-signatures** (after [Boldyreva2003]): if `L`
is a permutation of `c` copies of `pk` together with `sks.map (· • g₁)` and `(c : F) ≠ 0`, then a
valid unweighted multi-signature `σ` yields the plain BLS signature `c⁻¹ • (σ - ∑ sk • h)` on `h`
under `pk`. -/
theorem koskExtract_verify {L : List G₁} {pk : G₁} {c : ℕ} {sks : List F}
    (hL : L.Perm (List.replicate c pk ++ sks.map (· • g₁))) (hc : (c : F) ≠ 0) {h σ : G₀}
    (hσ : multiVerify e g₁ (fun _ _ => 1) L h σ) :
    e ((c : F)⁻¹ • (σ - (sks.map (· • h)).sum)) g₁ = e h pk := by
  have hagg : keyAgg (fun _ _ => (1 : F)) L = (c : F) • pk + (sks.map (· • g₁)).sum := by
    simp only [keyAgg, one_smul, List.map_id']
    rw [hL.sum_eq, List.sum_append, List.sum_replicate, Nat.cast_smul_eq_nsmul]
  have hpair : e (sks.map (· • h)).sum g₁ = e h (sks.map (· • g₁)).sum := by
    simpa [sign, Function.comp_def] using pair_sum_honest e g₁ (fun _ _ => (1 : F)) [] h sks
  have hσ' : e σ g₁ = e h ((c : F) • pk + (sks.map (· • g₁)).sum) := hagg ▸ hσ
  rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply, hσ', hpair, map_add,
    add_sub_cancel_right, map_smul, inv_smul_smul₀ hc]

/-- **Algebraic forking extraction step** (after [BonehDrijversNeven2018]): two valid
multi-signatures `σ₁, σ₂` for the same duplicate-free key list `L ∋ α • g₁`, on hash points
`r₁ • v` and `r₂ • v` (`r₁, r₂ ≠ 0`), under weights agreeing on `L` except at `α • g₁` and
differing at `α • g₁`, determine `α • v`. -/
theorem forkExtract_eq (hinj : Function.Injective fun σ : G₀ => e σ g₁)
    {a₁ a₂ : G₁ → List G₁ → F} {L : List G₁} {α : F} {v σ₁ σ₂ : G₀} {r₁ r₂ : F}
    (hnd : L.Nodup) (hmem : α • g₁ ∈ L)
    (hagree : ∀ x ∈ L, x ≠ α • g₁ → a₁ x L = a₂ x L) (hdiff : a₁ (α • g₁) L ≠ a₂ (α • g₁) L)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (h₁ : multiVerify e g₁ a₁ L (r₁ • v) σ₁)
    (h₂ : multiVerify e g₁ a₂ L (r₂ • v) σ₂) :
    (a₁ (α • g₁) L - a₂ (α • g₁) L)⁻¹ • (r₁⁻¹ • σ₁ - r₂⁻¹ • σ₂) = α • v := by
  have hsub := keyAgg_sub_of_agree hnd hmem hagree
  have hδ : a₁ (α • g₁) L - a₂ (α • g₁) L ≠ 0 := sub_ne_zero.mpr hdiff
  apply hinj
  simp only [multiVerify] at h₁ h₂
  have key : e (r₁⁻¹ • σ₁ - r₂⁻¹ • σ₂) g₁ = e v (keyAgg a₁ L - keyAgg a₂ L) := by
    rw [map_sub, LinearMap.sub_apply, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, h₁, h₂, map_smul, map_smul, LinearMap.smul_apply,
      LinearMap.smul_apply, inv_smul_smul₀ hr₁, inv_smul_smul₀ hr₂, map_sub]
  change e (_ • _) g₁ = e (α • v) g₁
  rw [map_smul, LinearMap.smul_apply, key, hsub, map_smul, map_smul, smul_smul,
    inv_mul_cancel₀ hδ, one_smul, map_smul, LinearMap.smul_apply]

end FieldExtraction

/-- **Forking extraction in a pairing group family** (algebraic step after
[BonehDrijversNeven2018]): specializes `forkExtract_eq` via
`PairingGroupFamily.pair_right_generator_injective` to recover `(α * β) • g₀`. -/
theorem forkExtract_coCdh (P : PairingGroupFamily) (d : P.G₀.Desc)
    {a₁ a₂ : P.G₁.Carrier d → List (P.G₁.Carrier d) → ZMod (P.G₀.order d)}
    {L : List (P.G₁.Carrier d)} {α β r₁ r₂ : ZMod (P.G₀.order d)} {σ₁ σ₂ : P.G₀.Carrier d}
    (hnd : L.Nodup) (hmem : α • P.G₁.generator d ∈ L)
    (hagree : ∀ x ∈ L, x ≠ α • P.G₁.generator d → a₁ x L = a₂ x L)
    (hdiff : a₁ (α • P.G₁.generator d) L ≠ a₂ (α • P.G₁.generator d) L)
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0)
    (h₁ : multiVerify (P.pair d) (P.G₁.generator d) a₁ L (r₁ • β • P.G₀.generator d) σ₁)
    (h₂ : multiVerify (P.pair d) (P.G₁.generator d) a₂ L (r₂ • β • P.G₀.generator d) σ₂) :
    (a₁ (α • P.G₁.generator d) L - a₂ (α • P.G₁.generator d) L)⁻¹ •
        (r₁⁻¹ • σ₁ - r₂⁻¹ • σ₂) =
      (α * β) • P.G₀.generator d := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  rw [forkExtract_eq (P.pair d) (P.G₁.generator d) (P.pair_right_generator_injective d) hnd hmem
    hagree hdiff hr₁ hr₂ h₁ h₂, mul_smul]

/-! ### Uniformity of the weighted aggregate key -/

/-- **Uniformity of the weighted aggregate key** (after [BonehDrijversNeven2018]): in a group `G`
of prime order `q`, for any duplicate-free key list `L` containing a nonzero honest key `pk₁` and
any fixed weights `w : G → ZMod q` for the remaining keys, drawing `pk₁`'s weight uniformly from
`ZMod q` makes `keyAgg` uniform on `G` (so every target is hit with probability `q⁻¹`, in contrast
to probability `1` without weights via `unweighted_rogueKey_attack`). -/
theorem uniform_keyAgg {q : ℕ} [Fact q.Prime] {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    [Fintype G] [DecidableEq G] (hcard : Fintype.card G = q) {L : List G} {pk₁ : G}
    (hnd : L.Nodup) (hmem : pk₁ ∈ L) (hpk₁ : pk₁ ≠ 0) (w : G → ZMod q) :
    ((PMF.uniformOfFintype (ZMod q)).map fun a₁ =>
      keyAgg (fun pk _ => Function.update w pk₁ a₁ pk) L) = PMF.uniformOfFintype G := by
  set rest : G := keyAgg (fun pk _ => Function.update w pk₁ 0 pk) L
  have hdecomp : (fun a₁ : ZMod q => keyAgg (fun pk _ => Function.update w pk₁ a₁ pk) L) =
      fun a₁ => rest + a₁ • pk₁ := funext fun a₁ => by
    have hsub := keyAgg_sub_of_agree
      (a₁ := fun pk _ => Function.update w pk₁ a₁ pk)
      (a₂ := fun pk _ => Function.update w pk₁ 0 pk) hnd hmem
      fun x _ hx => by simp [Function.update, hx]
    simp only [Function.update_self, sub_zero] at hsub
    rw [add_comm]
    exact eq_add_of_sub_eq hsub
  rw [hdecomp]
  exact Cslib.Probability.PMF.uniformOfFintype_map_add_smul_of_card_eq hcard hpk₁ rest

/-! ### Fixed-group typed ROM knowledge-of-secret-key (KOSK) step -/

section KnowledgeOfSecretKey

variable (P : PairingGroupFamily) (d : P.G₀.Desc)

/-- Output of a KOSK unweighted multi-signature forger: multiplicity `mult` of the challenge key,
revealed secret keys `coSignerSks` of the co-signers, forged message `msg`, and candidate
multi-signature `sig`. -/
structure KoskOutput where
  /-- Multiplicity of the challenge key in the key list. -/
  mult : ℕ
  /-- Revealed secret keys of the co-signers. -/
  coSignerSks : List (ZMod (P.G₀.order d))
  /-- Forged message. -/
  msg : List Bool
  /-- Candidate unweighted multi-signature. -/
  sig : P.G₀.Carrier d

/-- A fixed-group typed ROM forger against unweighted BLS multi-signatures in the
knowledge-of-secret-key (KOSK) model (after [Boldyreva2003]): it queries the BLS signer for `pk*`
and the random oracle `H₀`, and outputs a `KoskOutput` carrying co-signer secret keys directly
(proof-of-possession registration and verification are not formalized here). -/
structure KoskForger where
  /-- The forger's coins. -/
  Coins : Type
  /-- Distribution over the forger's coins. -/
  coins : PMF Coins
  /-- Forging oracle computation calling `Sign` and `H₀`. -/
  forge : P.G₁.Carrier d → Coins →
    OracleComp (ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (KoskOutput P d)

variable {P d}

/-- `A` makes at most `Qs` signing queries and `Qro` random-oracle hash queries on every path. -/
@[expose] def KoskForger.CallBounded (A : KoskForger P d) (Qs Qro : ℕ) : Prop :=
  ∀ pk coins, IsCostBounded signingCost (A.forge pk coins) Qs ∧
    IsCostBounded hashCost (A.forge pk coins) Qro

/-- Key list consisting of `c` copies of `pk` followed by `sks.map (· • g₁)`. -/
@[expose] def koskKeys (pk : P.G₁.Carrier d) (c : ℕ) (sks : List (ZMod (P.G₀.order d))) :
    List (P.G₁.Carrier d) :=
  List.replicate c pk ++ sks.map (· • P.G₁.generator d)

/-- Winning condition for the KOSK unweighted multi-signature game: the challenge-key multiplicity
is nonzero modulo the group order, `out.msg` was never queried to the signing oracle, and `out.sig`
is a valid unweighted multi-signature for `koskKeys pk out.mult out.coSignerSks` on
`h = H₀(out.msg)`. -/
@[expose] def KoskWins (pk : P.G₁.Carrier d) (out : KoskOutput P d) (h : P.G₀.Carrier d)
    (signed : List (List Bool)) : Prop :=
  (out.mult : ZMod (P.G₀.order d)) ≠ 0 ∧ out.msg ∉ signed ∧
    multiVerify (P.pair d) (P.G₁.generator d) (fun _ _ => 1)
      (koskKeys pk out.mult out.coSignerSks) h out.sig

instance (pk : P.G₁.Carrier d) (out : KoskOutput P d) (h : P.G₀.Carrier d)
    (signed : List (List Bool)) : Decidable (KoskWins pk out h signed) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Fixed-group typed ROM KOSK unweighted multi-signature game (intermediate model step after
[Boldyreva2003]; proof-of-possession registration/verification from [BonehDrijversNeven2018] is not
formalized here): draws BLS keys, answers `Sign` and `H₀` via the typed BLS ROM handler, evaluates
`H₀(out.msg)`, and tests `KoskWins`. -/
noncomputable def koskGame (P : PairingGroupFamily) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : KoskForger P d) : Game := do
  let keys ← (P.blsTypedROMScheme d).keyGen
  let s ← A.coins
  let ⟨out, cache, signed⟩ ←
    (interpret (handler (P.blsTypedROMScheme d) keys.2) (A.forge keys.1 s)).run ([], [])
  let h ← (oracle (P.G₀.Carrier d) out.msg).run cache
  return decide (KoskWins keys.1 out h.1 signed)

/-- Specification equation for `koskGame`. -/
theorem koskGame_eq (P : PairingGroupFamily) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : KoskForger P d) :
    koskGame P d A = do
      let keys ← (P.blsTypedROMScheme d).keyGen
      let s ← A.coins
      let ⟨out, cache, signed⟩ ←
        (interpret (handler (P.blsTypedROMScheme d) keys.2) (A.forge keys.1 s)).run ([], [])
      let h ← (oracle (P.G₀.Carrier d) out.msg).run cache
      return decide (KoskWins keys.1 out h.1 signed) := by
  rfl

/-- Fixed-group typed ROM KOSK reduction from an unweighted multi-signature forger to a
single-signer typed BLS forger: runs `A`, queries `H₀(out.msg)`, and outputs the extracted
signature `mult⁻¹ • (sig - ∑ sk • h)`. Certified at the word level via `koskToBlsWord`,
`isOraclePPT_koskToBlsWord`, and `runWith_koskToBlsWord_eq_koskToBls` in `Pairing.BDN.Security`. -/
@[expose] def koskToBls (A : KoskForger P d) :
    ROMSignature.Forger (P.G₁.Carrier d) (List Bool) (P.G₀.Carrier d) (List Bool)
      (P.G₀.Carrier d) where
  Coins := A.Coins
  coins := A.coins
  forge pk s := do
    let out ← A.forge pk s
    let h ← OracleComp.query
      (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (.inr out.msg)
    return (out.msg,
      (out.mult : ZMod (P.G₀.order d))⁻¹ • (out.sig - (out.coSignerSks.map (· • h)).sum))

/-- `koskToBls` runs `A.forge`, queries `H₀(out.msg)`, and extracts the single-signer BLS
signature. -/
theorem koskToBls_eq (A : KoskForger P d) :
    koskToBls A =
      { Coins := A.Coins
        coins := A.coins
        forge := fun pk s => do
          let out ← A.forge pk s
          let h ← OracleComp.query
            (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
            (.inr out.msg)
          return (out.msg,
            (out.mult : ZMod (P.G₀.order d))⁻¹ •
              (out.sig - (out.coSignerSks.map (· • h)).sum)) } := by
  rfl

/-- `koskToBls` preserves the signing-query budget and adds one random-oracle hash query. -/
theorem KoskForger.CallBounded.koskToBls {A : KoskForger P d} {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) : (koskToBls A).CallBounded Qs (Qro + 1) := by
  intro pk s
  refine ⟨((hA pk s).1.bind fun out => (IsCostBounded.query
      (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
      (Sum.inr out.msg)).bind fun _ =>
    IsCostBounded.pure _ 0).mono (by simp), ((hA pk s).2.bind fun out =>
    (IsCostBounded.query (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d)
      (P.G₀.Carrier d)) (Sum.inr out.msg)).bind fun _ => IsCostBounded.pure _ 0).mono
      (by simp)⟩

private theorem koskGame_apply_true_le_eufCmaGame [Fintype (P.G₀.Carrier d)]
    (A : KoskForger P d) :
    koskGame P d A true ≤ eufCmaGame (P.blsTypedROMScheme d) (koskToBls A) true := by
  unfold koskGame eufCmaGame
  simp only [pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun keys hkeys => ?_
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun s _ => ?_
  simp only [koskToBls, interp_norm, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨out, cache, signed⟩ _ => ?_
  simp only [handler, StateT.run, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun hh hhs => ?_
  have hlook := (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _
    (fun _ => PMF.uniformOfFintype (P.G₀.Carrier d)) out.msg _ _ _ hhs).1
  obtain ⟨α, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hkeys
  change _ ≤ (PMF.map _ ((oracle (P.G₀.Carrier d) out.msg).run hh.2)).bind _ true
  rw [run_oracle_of_lookup_eq_some hlook]
  simp only [pmf_norm]
  by_cases hw : KoskWins (α • P.G₁.generator d) out hh.1 signed
  · obtain ⟨hc, hm, hv⟩ := hw
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    have hx := (koskExtract_verify (P.pair d) (P.G₁.generator d) (List.Perm.refl _) hc hv).symm
    simp only [hx, hm, decide_true, List.contains_eq_mem, decide_false, Bool.not_false,
      Bool.and_self, PMF.pure_apply]
    split_ifs <;> simp
  · simp [hw]

/-- **Intermediate fixed-group typed ROM step (zero-loss KOSK reduction to single-signer BLS)**
(after [Boldyreva2003]): proof-of-possession registration/verification from
[BonehDrijversNeven2018] is not formalized here; the certified word-level reduction and asymptotic
KOSK theorem live in `Pairing.BDN.Security` (`koskToBlsWord`, `CoCDH.koskWordUnforgeable`). For
fixed `d`, the winning probability of `A` in `koskGame` is at most the typed BLS EUF-CMA winning
probability of `koskToBls A`. -/
theorem succProbability_koskGame_le_single [Fintype (P.G₀.Carrier d)] (A : KoskForger P d) :
    Game.succProbability (koskGame P d A) ≤
      Game.succProbability (eufCmaGame (P.blsTypedROMScheme d) (koskToBls A)) := by
  exact ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) (koskGame_apply_true_le_eufCmaGame A)

/-- **Intermediate fixed-group typed ROM step (KOSK unweighted multi-signatures to co-CDH)**
(after [Boldyreva2003]): proof-of-possession registration/verification from [BonehDrijversNeven2018]
is not formalized here; the certified word-level KOSK reduction and asymptotic theorem under
`CoCDH` live in `Pairing.BDN.Security` (`CoCDH.koskWordUnforgeable`). Combines
`succProbability_koskGame_le_single` with
`PairingGroupFamily.succProbability_eufCmaGame_blsTypedROMScheme_le` ([BonehShoup2023], Theorem
15.1, eq. (15.9), p. 629) to bound `koskGame` by `2.72 * (Qs + 1)` times the co-CDH winning
probability of `P.blsBankedReduction` on `koskToBls A`. -/
theorem succProbability_koskGame_le_coCdh [Fintype (P.G₀.Carrier d)] (A : KoskForger P d)
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    (Game.succProbability (koskGame P d A) : ℝ) ≤
      2.72 * (Qs + 1 : ℝ) * (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let z ← P.blsBankedReduction d (koskToBls A) (Qs + (Qro + 1) + 1)
          ((PMF.uniformOfFintype (Fin (Qs + 1))).map fun i => decide (i.val = 0))
          (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d)
        return decide (z = (α * β) • P.G₀.generator d)) : ℝ) :=
  (NNReal.coe_le_coe.mpr (succProbability_koskGame_le_single A)).trans
    (P.succProbability_eufCmaGame_blsTypedROMScheme_le d (koskToBls A) hA.koskToBls)

end KnowledgeOfSecretKey

end Cslib.Crypto.BDN
