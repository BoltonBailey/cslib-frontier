/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack
public import CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.Basic

import Mathlib.Tactic.Ring

/-!
# HintlessPIR with End-to-End InspiRING 2-KSK Response Packing

Formalizes the complete InspiRING-packed HintlessPIR variant over `R_Q = ℤ_Q[X] / (X^d + 1)`
(`d = 2^m`, `1 ≤ m`):

* The client sends `HintlessPackedQuery`: the outer SimplePIR query vector `qVec` together with `n`
  scalar LWE ciphertexts `(aLWE k, bLWE k)` encrypting `(Q / q) · s_int k` under `s_rlwe.coeffs`.
* The server computes the query-independent offline slot masks `hintSlotMask` (linear combinations
  of `aLWE` weighted by the server-side hint `H = simplePIRHint D A`), evaluates the online scalar
  bodies `hintSlotBody` (linear combinations of `bLWE` weighted by `H`), and packs every `d`-row
  block into a single RLWE ciphertext via `InspiRING.pack ∘ InspiRING.preprocessPack`
  (`hintlessPackedAnswer`), returning a standard `HintlessAnswer` decoded by `hintlessDecode`.
* `hintlessPackedPIR_correct` derives the exact homomorphic slot phase and slot noise bound from
  the client query's LWE noise bound `B_lwe` (with no assumed slot-phase oracle), combines it with
  InspiRING's sharp `2^b - 1` packing noise bound `InspiRING.packNoiseBound`, and proves exact
  recovery of `D (i, j)` via `ZMod.modulusSwitch_scale_add_eq` and `simplePIROnline_correct`.

## Scope

This module proves deterministic worst-case correctness of the end-to-end InspiRING-packed
HintlessPIR server computation and client decoding. Fixed-index, single-query uniform strict-PPT
query privacy for this packed variant (whose client also sends an InspiRING `KeyBundle`) is proved
in `CslibFrontier.Crypto.Protocols.PIR.Computational.HintlessPIR.PackSecurity`
(`hintlessPackedViewLaw_eq_hintlessPackedQuery`,
`hintlessPackedPIR_query_indistinguishable_uniform_of_automorphCircularSecure`,
`hintlessPackedPIR_query_private_of_automorphCircularSecure`) under `DecisionLWE`, rank-1
`DecisionModuleLWEWith`, and the novel assumption `InspiRING.AutomorphCircularSecure`. (For the
direct-RLWE variant, adaptive multi-query privacy in the `OfflineOnlineCPIR` model is proved by
`isMultiQueryCompPrivate_hintlessPIROfflineOnline` in `OfflineOnline.HintlessPIR.Privacy`.) For the
packed variant, adaptive multi-query privacy in the `OfflineOnlineCPIR` model, a fair-coin
strict-PPT client sampler, sampled-noise failure probabilities, and runtime certificates remain open
under #12909. No primary-source internal theorem/section locators or `register_result` entries are
claimed.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.HintlessPackedQuery`,
  `hintlessPackedQuery`: client query with SimplePIR vector and `n` scalar LWE secret encryptions.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintSlotMask`,
  `hintSlotBody`, `hintlessPackedAnswer`: offline mask preprocessing, online scalar linear
  combination of `H = simplePIRHint D A`, and InspiRING 2-KSK block packing.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.phase_hintlessPackedAnswer_slot`: exact
  derived scalar LWE slot phase from the server's homomorphic linear combination of `H`.
* `Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR.hintlessPackedPIR_correct`: end-to-end
  correctness of InspiRING-packed HintlessPIR recovering `D (i, j)` via `hintlessDecode`.

## References

Background references (primary PDFs were not locally inspected for internal theorem/section
locators):

* [B. Li, D. Micciancio, M. Raykova, and M. Schultz-Wu, *Hintless Single-Server Private Information
  Retrieval*][LiMicciancioRaykovaSchultzWu2024], CRYPTO 2024.
* [R. Akhavan Mahdavi, S. Patel, J. Y. Seo, and K. Yeo, *InsPIRe: Communication-Efficient PIR with
  Server-Side Preprocessing*][AkhavanMahdaviPatelSeoYeo2026], IEEE S&P 2026.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Crypto.RLWE.InspiRING
open Cslib.Crypto.Protocols.PIR.Computational
open scoped BigOperators _root_.Matrix

/-- A client query for InspiRING-packed HintlessPIR: the outer SimplePIR query vector `qVec`
together with `n` scalar LWE ciphertexts `(aLWE k, bLWE k)` over `ZMod P.Q` encrypting the scaled
LWE secret coordinates `(Q / q) · s_int k` under `s_rlwe.coeffs`. -/
structure HintlessPackedQuery (P : HintlessPIRParams) where
  /-- Outer SimplePIR online query vector `q_vec = A *ᵥ s + e + Δ · e_{j*}`. -/
  qVec : Fin P.c → ZMod P.q
  /-- Query-independent scalar LWE mask vectors `a_lwe k ∈ (ZMod Q)^d`. -/
  aLWE : Fin P.n → Fin P.d → ZMod P.Q
  /-- Online scalar LWE bodies `b_lwe k = ⟨a_lwe k, s_rlwe⟩ + Δ_Q · s_int k + e_lwe k`. -/
  bLWE : Fin P.n → ZMod P.Q

/-- Deterministic client query generator for InspiRING-packed HintlessPIR. -/
@[expose] def hintlessPackedQuery (P : HintlessPIRParams)
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ) (j : Fin P.c)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_lwe : Fin P.n → Fin P.d → ZMod P.Q) (e_lwe : Fin P.n → ℤ) : HintlessPackedQuery P where
  qVec := simplePIROnlineQuery P.B A s e j
  aLWE := a_lwe
  bLWE k := a_lwe k ⬝ᵥ s_rlwe.coeffs + (((P.rlweScale : ℤ) * s_int k + e_lwe k : ℤ) : ZMod P.Q)

/-- Server-side offline slot mask for block `b` and slot `t`: query-independent linear combination
of the scalar LWE masks `a_lwe` weighted by the centered hint entries `hintBlockPoly`. -/
@[expose] def hintSlotMask (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (a_lwe : Fin P.n → Fin P.d → ZMod P.Q) (b : Fin P.numBlocks) (t : Fin P.d) :
    Fin P.d → ZMod P.Q :=
  ∑ k : Fin P.n, ((hintBlockPoly P (simplePIRHint D A) b k).coeffs t : ZMod P.Q) • a_lwe k

/-- Server-side online slot body for block `b` and slot `t`: linear combination of the client's
scalar LWE bodies `b_lwe` weighted by the centered hint entries `hintBlockPoly`. -/
@[expose] def hintSlotBody (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (b_lwe : Fin P.n → ZMod P.Q) (b : Fin P.numBlocks) (t : Fin P.d) : ZMod P.Q :=
  ∑ k : Fin P.n, ((hintBlockPoly P (simplePIRHint D A) b k).coeffs t : ZMod P.Q) * b_lwe k

/-- Server-side InspiRING-packed HintlessPIR answer generator: evaluates `ans = D *ᵥ q.qVec`,
homomorphically forms the `d` scalar LWE hint-product ciphertexts `(hintSlotMask, hintSlotBody)`
for every block `b : Fin P.numBlocks`, and packs each block into one RLWE ciphertext via
`InspiRING.pack ∘ InspiRING.preprocessPack`. -/
@[expose] def hintlessPackedAnswer (P : HintlessPIRParams) {ℓ : ℕ} (b_dec : ℕ)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (kb : KeyBundle P.d P.Q ℓ) (q : HintlessPackedQuery P) : HintlessAnswer P where
  ans := simplePIROnlineAnswer D q.qVec
  ctH b :=
    pack (preprocessPack b_dec (hintSlotMask P D A q.aLWE b) kb) (hintSlotBody P D A q.bLWE b)

/-- Derived scalar LWE slot phase for the server's homomorphic linear combination of
`H = simplePIRHint D A` on `hintlessPackedQuery`. -/
theorem phase_hintlessPackedAnswer_slot (P : HintlessPIRParams)
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ) (j : Fin P.c)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_lwe : Fin P.n → Fin P.d → ZMod P.Q) (e_lwe : Fin P.n → ℤ)
    (b : Fin P.numBlocks) (t : Fin P.d) :
    let H := simplePIRHint D A
    let q := hintlessPackedQuery P A s s_int e j s_rlwe a_lwe e_lwe
    hintSlotBody P D A q.bLWE b t - hintSlotMask P D A q.aLWE b t ⬝ᵥ s_rlwe.coeffs =
      (((P.rlweScale : ℤ) * (∑ k : Fin P.n, (hintBlockPoly P H b k).coeffs t * s_int k) +
        ∑ k : Fin P.n, (hintBlockPoly P H b k).coeffs t * e_lwe k : ℤ) : ZMod P.Q) := by
  dsimp only
  have hmask : hintSlotMask P D A (hintlessPackedQuery P A s s_int e j s_rlwe a_lwe e_lwe).aLWE
      b t ⬝ᵥ s_rlwe.coeffs =
      ∑ k : Fin P.n, ((hintBlockPoly P (simplePIRHint D A) b k).coeffs t : ZMod P.Q) *
        (a_lwe k ⬝ᵥ s_rlwe.coeffs) := by
    simp only [hintSlotMask, hintlessPackedQuery, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [hmask]
  simp only [hintSlotBody, hintlessPackedQuery, ← Finset.sum_sub_distrib, ← mul_sub,
    add_sub_cancel_left]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **End-to-end correctness of InspiRING-packed HintlessPIR**: given valid `P.B < P.w`, `1 ≤ P.m`,
a valid InspiRING 2-KSK key bundle `kb`, bounded SimplePIR error `B_e`, bounded LWE secret lift
`B_s`, and bounded inner scalar LWE query noise `B_lwe`, the server's homomorphic hint-product
evaluation and InspiRING 2-KSK block packing (`hintlessPackedAnswer`) decodes via `hintlessDecode`
to the exact database entry `D (i, j)`. -/
theorem hintlessPackedPIR_correct (P : HintlessPIRParams) {ℓ B_ksk B_s B_lwe B_e : ℕ}
    (b_dec : ℕ) (hBw : P.B < P.w) (hm : 1 ≤ P.m) (hOdd : Odd P.Q)
    (hQ_decomp : P.Q ≤ 2 ^ (ℓ * b_dec))
    (D : Fin P.r × Fin P.c → Fin (2 ^ P.B))
    (A : _root_.Matrix (Fin P.c) (Fin P.n) (ZMod P.q))
    (s : Fin P.n → ZMod P.q) (s_int : Fin P.n → ℤ) (e : Fin P.c → ℤ)
    (i : Fin P.r) (j : Fin P.c)
    (s_rlwe : Negacyclic (ZMod P.Q) P.d)
    (a_lwe : Fin P.n → Fin P.d → ZMod P.Q) (e_lwe : Fin P.n → ℤ)
    (kb : KeyBundle P.d P.Q ℓ) (e5 eNeg : Fin ℓ → Negacyclic ℤ P.d)
    (hkb : IsKeyBundle b_dec s_rlwe kb e5 eNeg)
    (he5 : ∀ r t, |(e5 r).coeffs t| ≤ B_ksk)
    (heNeg : ∀ r t, |(eNeg r).coeffs t| ≤ B_ksk)
    (he : ∀ k, (e k).natAbs ≤ B_e)
    (hs_cast : ∀ k, (s_int k : ZMod P.q) = s k)
    (hs_bound : ∀ k, |s_int k| ≤ B_s)
    (he_lwe : ∀ k, |e_lwe k| ≤ B_lwe)
    (hLWE_noise : 2 * 2 ^ P.B * (P.c * (2 ^ P.B - 1) * B_e) < P.q)
    (hPack_noise :
      2 * (P.q * (P.n * (P.q / 2) * B_lwe + packNoiseBound P.m b_dec ℓ B_ksk) +
        (P.Q % P.q) * (P.n * (P.q / 2) * B_s)) < P.Q) :
    hintlessDecode P s_rlwe
      (hintlessPackedAnswer P b_dec D A kb
        (hintlessPackedQuery P A s s_int e j s_rlwe a_lwe e_lwe)) i = D (i, j) := by
  have : NeZero P.Q := ⟨by omega⟩
  set H := simplePIRHint D A
  set b : Fin P.numBlocks := ⟨i.val / P.d, P.row_div_lt_numBlocks i⟩
  set t : Fin P.d := ⟨i.val % P.d, Nat.mod_lt _ P.d_pos⟩
  set M : ℤ := ∑ k : Fin P.n, (hintBlockPoly P H b k).coeffs t * s_int k
  set e_slot : ℤ := ∑ k : Fin P.n, (hintBlockPoly P H b k).coeffs t * e_lwe k
  set q := hintlessPackedQuery P A s s_int e j s_rlwe a_lwe e_lwe
  have hM_le : |M| ≤ (P.n * (P.q / 2) * B_s : ℕ) :=
    abs_sum_hintBlockPoly_mul_le P H b t s_int hs_bound
  have he_slot_le : |e_slot| ≤ (P.n * (P.q / 2) * B_lwe : ℕ) :=
    abs_sum_hintBlockPoly_mul_le P H b t e_lwe he_lwe
  have hphase := pack_phase hm hOdd b_dec hQ_decomp s_rlwe kb e5 eNeg hkb
    (hintSlotMask P D A q.aLWE b) (hintSlotBody P D A q.bLWE b)
  have hnoise := abs_packNoise_le hm b_dec (hintSlotMask P D A q.aLWE b) kb e5 eNeg he5 heNeg t
  have hcoeff :
      (((hintlessPackedAnswer P b_dec D A kb q).ctH b).phase s_rlwe).coeffs t =
        (((P.rlweScale : ℤ) * M +
          (e_slot + (packNoise b_dec (hintSlotMask P D A q.aLWE b) kb e5 eNeg).coeffs t) : ℤ) :
            ZMod P.Q) := by
    change ((pack (preprocessPack b_dec (hintSlotMask P D A q.aLWE b) kb)
      (hintSlotBody P D A q.bLWE b)).phase s_rlwe).coeffs t = _
    rw [hphase, Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_ofCoeffs,
      phase_hintlessPackedAnswer_slot P D A s s_int e j s_rlwe a_lwe e_lwe b t,
      castPoly, coeffs_mapPoly]
    simp only [M, e_slot, H, Int.coe_castRingHom]
    push_cast
    ring
  have he_tot : |e_slot + (packNoise b_dec (hintSlotMask P D A q.aLWE b) kb e5 eNeg).coeffs t| ≤
      (P.n * (P.q / 2) * B_lwe + packNoiseBound P.m b_dec ℓ B_ksk : ℕ) := by
    rw [Nat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add he_slot_le hnoise)
  have hM_mod : (M : ZMod P.q) = (H *ᵥ s) i :=
    sum_hintBlockPoly_mul_cast_eq P H s s_int i hs_cast
  have hhint : hintlessDecodeHint P s_rlwe (hintlessPackedAnswer P b_dec D A kb q).ctH i =
      (H *ᵥ s) i := by
    dsimp only [hintlessDecodeHint]
    rw [hcoeff]
    exact (ZMod.modulusSwitch_scale_add_eq hM_le he_tot hPack_noise).trans hM_mod
  exact hintlessDecode_eq_of_decodeHint P D A s e s_rlwe _ i j B_e hBw he hLWE_noise rfl hhint

end Cslib.Crypto.Protocols.PIR.Computational.HintlessPIR
