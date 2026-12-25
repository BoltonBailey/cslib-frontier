/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BGLS
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Crypto.Computational.Pairing.BGLS.Distinct
import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level PPT reductions and asymptotic security steps for BGLS aggregate signatures

This module certifies word-level polynomial-time reductions for the two fixed-group typed ROM BGLS
aggregate signature reductions (`BGLS.koskToSingleForger` in
`CslibFrontier.Crypto.Computational.Pairing.BGLS` and `BGLS.bankedReduction` in
`CslibFrontier.Crypto.Computational.Pairing.BGLS.Distinct`), proving intermediate asymptotic
unforgeability steps in the random-oracle model against uniform strict oracle-PPT word forgers
under the standard co-Computational Diffie–Hellman assumption `PrimeOrderGroupFamily.CoCDH`
([BonehShoup2023], Attack Game 15.1 and Definition 15.3, p. 628; tracking `#5293` and `#5739`).
Neither theorem is registered as a cited endpoint result:

1. **Generalized KOSK step (`WordKoskEUFCMA`, `CoCDH.wordKoskEufCma_bgls`):**
   over any `DecodablePairingGroupFamily` (asymmetric Type-3 pairing, no homomorphism `ψ`) and any
   polynomial-time computable deterministic group schedule `description : ℕ → P.G₀.Desc`, certifies
   the direct uniform strict oracle-PPT reduction `wordKoskToSingleForger`
   (`isOraclePPT_wordKoskToSingleForger`) to native single-signer BLS
   (`DecodablePairingGroupFamily.blsNativeROMScheme`) and connects it by exact `PMF` law equality
   to `BGLS.koskToSingleForger`, applying `PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`.
2. **Distinct-message step without KOSK (`WordDistinctEUFCMA`, `CoCDH.wordDistinctEufCma_bgls`):**
   over any `BiDecodablePairingGroupFamily` equipped with an efficiently computable `ZMod q`-linear
   pairing homomorphism `ψ : G₁ →ₗ[ZMod q] G₀` satisfying `ψ g₁ = g₀` (generalizing symmetric
   Type-1 pairings `G₁ = G₀` with `ψ = LinearMap.id`) and any polynomially bounded deterministic
   schedule `description`, certifies the uniform strict-PPT banked Coron co-CDH reduction
   `bglsDistinctBankedCoCDHAdversary` (`isPPT_bglsDistinctBankedCoCDHAdversary`) reusing the shared
   banked-step machinery of `CslibFrontier.Crypto.Computational.Pairing.BLSSecurity` and connects
   it by exact `PMF` law equality to `BGLS.bankedReduction`.

## Model scope and deviations

* **Deterministic per-parameter descriptions:** both asymptotic theorems fix a deterministic
  per-parameter group description schedule `description : ℕ → P.G₀.Desc` (`PMF.pure (description n)`
  in `P.G₀.CoCDH P.G₁`), matching `PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`;
  randomized group-generation setups are not covered. `CoCDH.wordKoskEufCma_bgls` additionally
  requires `ComputableInPolyTime description encUnary P.G₀.encDesc` so `wordKoskToSingleForger`
  computes `description n` from `1ⁿ`.
* **No artificial list-length cap `N` in the word games:** unlike the fixed-group typed games
  `koskGame P d N` and `distinctGame P d N`, `wordKoskGame` and `wordDistinctGame` impose no
  external bound `N` on aggregate list lengths; every strict oracle-PPT adversary's output length is
  automatically bounded by its saved-coin polynomial clock.
* **KOSK model (`WordKoskEUFCMA`):** requires the forger to certify every non-challenge public key
  with a scalar secret key `sk : ℕ` (`sk • g₁ = pkᵢ`) and allows arbitrary repeated occurrences of
  the challenge key on already-signed messages alongside a unique fresh `(pk*, m*)`; it does not
  replace a proof-of-possession protocol or remove the distinct-message condition without KOSK.
* **Distinct-message model (`WordDistinctEUFCMA`):** requires `forged.ms.Nodup`, canonical `G₁`
  public-key encodings (`P.isElem₁`), and an efficiently computable homomorphism `ψ : G₁ → G₀`
  (`ψEncoded`, `ComputableInPolyTime`), matching [BonehGentryLynnShacham2003], Section 3.2.

## Main definitions

* `Cslib.Crypto.BGLS.wordAggregateVerify`: word-level BGLS aggregate verifier over a
  `BiDecodablePairingGroupFamily`, enforcing non-empty key lists, canonical non-identity `G₁`
  subgroup membership (`P.isElem₁ (d, pk) && pk != P.G₁.encode d 0`), canonical `G₀` signature
  membership (`P.isElem₀ (d, sig)`), and the pairing equation.
* `Cslib.Crypto.BGLS.WordKoskForgery`, `Cslib.Crypto.BGLS.encWordKoskForgery`,
  `Cslib.Crypto.BGLS.decWordKoskForgery`, `Cslib.Crypto.BGLS.wordKoskCertified`,
  `Cslib.Crypto.BGLS.wordKoskAdmissible`, `Cslib.Crypto.BGLS.wordKoskGame`,
  `Cslib.Crypto.BGLS.WordKoskEUFCMA`: native word-level generalized KOSK BGLS game and security.
* `Cslib.Crypto.BGLS.wordKoskToSingleForger`: uniform strict oracle-PPT KOSK-to-single-signer BLS
  reduction certifying `BGLS.koskToSingleForger`.
* `Cslib.Crypto.BGLS.WordForgery`, `Cslib.Crypto.BGLS.encWordForgery`,
  `Cslib.Crypto.BGLS.decWordForgery`, `Cslib.Crypto.BGLS.wordDistinctGame`,
  `Cslib.Crypto.BGLS.WordDistinctEUFCMA`: native word-level distinct-message BGLS game and security.
* `Cslib.Crypto.BGLS.bglsDistinctBankedCoCDHAdversary`: uniform strict-PPT banked Coron co-CDH
  reduction certifying `BGLS.bankedReduction`.

## Main results

* `Cslib.Crypto.BGLS.wordAggregateVerify_eq_true_iff`,
  `Cslib.Crypto.BGLS.wordAggregateVerify_honest`,
  `Cslib.Crypto.BGLS.wordAggregateVerify_nil`,
  `Cslib.Crypto.BGLS.wordAggregateVerify_eq_false_of_not_isElem₁`,
  `Cslib.Crypto.BGLS.wordAggregateVerify_eq_false_of_mem_zero`,
  `Cslib.Crypto.BGLS.wordAggregateVerify_eq_false_of_not_isElem₀`: exact characterization, honest
  completeness, and subgroup/non-identity/empty-list rejection guarantees for
  `wordAggregateVerify`.
* `Cslib.Crypto.BGLS.isOraclePPT_wordKoskToSingleForger`: efficiency certificate for
  `wordKoskToSingleForger`.
* `Cslib.Crypto.BGLS.CoCDH.wordKoskEufCma_bgls`: intermediate asymptotic generalized KOSK BGLS
  unforgeability step under `PrimeOrderGroupFamily.CoCDH` (deterministic schedule, KOSK without
  proof-of-possession).
* `Cslib.Crypto.BGLS.isPPT_bglsDistinctBankedCoCDHAdversary`: efficiency certificate for
  `bglsDistinctBankedCoCDHAdversary`.
* `Cslib.Crypto.BGLS.CoCDH.wordDistinctEufCma_bgls`: intermediate asymptotic distinct-message BGLS
  unforgeability step under `PrimeOrderGroupFamily.CoCDH` (deterministic schedule, computable
  homomorphism `ψ : G₁ → G₀`).

## References

* [D. Boneh, C. Gentry, B. Lynn, H. Shacham, *Aggregate and Verifiably Encrypted Signatures from
  Bilinear Maps*, EUROCRYPT 2003][BonehGentryLynnShacham2003], Section 3.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.5.1–15.5.2 (pp. 627–633).
-/

public section

namespace Cslib.Crypto.BGLS

open Cslib.Probability Cslib.OracleComp Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Cslib.Crypto.DecodablePairingGroupFamily
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
open scoped ENNReal NNReal

/-! ### Shared word-level verification and saved-coin replay helpers -/

/-- Word-level BGLS aggregate verification against decoded hash points
`hs : List (P.G₀.Carrier d)` over a `BiDecodablePairingGroupFamily`: requires a non-empty
public-key list (`!pks.isEmpty`), matching lengths (`pks.length = hs.length`), canonical
non-identity `G₁` subgroup membership on every public key
(`P.isElem₁ (d, pk) && pk != P.G₁.encode d 0`), canonical `G₀` subgroup membership on the
signature (`P.isElem₀ (d, sig)`), and `e(sig, g₁) = ∑ᵢ e(hᵢ, pkᵢ)` in `P.GT`.

For distinct-message BGLS aggregate unforgeability without KOSK, callers must additionally enforce
pairwise distinct messages (`ms.Nodup`, as in `wordDistinctGame`) to prevent the duplicate-message
rogue-key attack `[pk, -pk]`. -/
@[expose] def wordAggregateVerify (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pks : List (List Bool)) (hs : List (P.G₀.Carrier d)) (sig : List Bool) : Bool :=
  !pks.isEmpty && decide (pks.length = hs.length) &&
    pks.all (fun pk => P.isElem₁ (d, pk) && (pk != P.G₁.encode d 0)) &&
    P.isElem₀ (d, sig) &&
    (P.pairEncoded (d, sig, P.G₁.encode d (P.G₁.generator d)) ==
      (List.zipWith (fun h pk => P.pairEncoded (d, P.G₀.encode d h, pk)) hs pks).foldl
        (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d 0))

private theorem foldl_gt_add_encode (P : PairingGroupFamily) (d : P.G₀.Desc) :
    ∀ (zs : List (P.GT.Carrier d)) (z : P.GT.Carrier d),
      (zs.map (P.GT.encode d)).foldl (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d z) =
        P.GT.encode d (z + zs.sum)
  | [], z => by simp
  | a :: zs, z => by
    simp only [List.map_cons, List.foldl_cons, P.GT.add_encode, foldl_gt_add_encode P d zs,
      List.sum_cons, add_assoc]

private theorem clean_encode₀ (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) :
    (if P.isElem₀ (d, w) then w else P.G₀.encode d 0) = P.G₀.encode d ((P.decode₀ d w).getD 0) :=
  (P.toDecodableG₀.encode_decode_getD d w (0 : P.G₀.Carrier d)).symm

private theorem clean_encode₁ (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc) (w : List Bool) :
    (if P.isElem₁ (d, w) then w else P.G₁.encode d 0) = P.G₁.encode d ((P.decode₁ d w).getD 0) :=
  (P.G₁Dec.encode_decode_getD d w (0 : P.G₁.Carrier d)).symm

private theorem isElem₀_encode (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (x : P.G₀.Carrier d) : P.isElem₀ (d, P.G₀.encode d x) = true :=
  P.toDecodableG₀.isElem_encode d x

private theorem pairingEq_encode_iff (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (typedPks : List (P.G₁.Carrier d)) (hs : List (P.G₀.Carrier d)) (sig : List Bool) :
    (decide ((typedPks.map (P.G₁.encode d)).length = hs.length) && P.isElem₀ (d, sig) &&
      (P.pairEncoded (d, sig, P.G₁.encode d (P.G₁.generator d)) ==
        (List.zipWith (fun h pk => P.pairEncoded (d, P.G₀.encode d h, pk)) hs
            (typedPks.map (P.G₁.encode d))).foldl
          (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d 0))) = true ↔
      P.isElem₀ (d, sig) = true ∧
        verify (P.pair d) (P.G₁.generator d) typedPks hs ((P.decode₀ d sig).getD 0) := by
  have hzip :
      List.zipWith (fun h pk => P.pairEncoded (d, P.G₀.encode d h, pk)) hs
          (typedPks.map (P.G₁.encode d)) =
        (List.zipWith (fun h pk => P.pair d h pk) hs typedPks).map (P.GT.encode d) :=
    List.ext_getElem (by simp) fun i _ _ => by simp [P.pairEncoded_encode]
  simp only [List.length_map, hzip, foldl_gt_add_encode P.toPairingGroupFamily d, zero_add,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, verify]
  by_cases his : P.isElem₀ (d, sig) = true
  · have hsig : sig = P.G₀.encode d ((P.decode₀ d sig).getD 0) := by
      simpa only [his, ↓reduceIte] using clean_encode₀ P d sig
    simp only [his, true_and, and_true]
    rw [hsig, P.decode₀_encode, Option.getD_some, P.pairEncoded_encode,
      (P.GT.encode_injective d).eq_iff]
  · simp [his]

/-- `wordAggregateVerify` rejects the empty public-key list `[]`. -/
@[simp] theorem wordAggregateVerify_nil (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (hs : List (P.G₀.Carrier d)) (sig : List Bool) :
    wordAggregateVerify P d [] hs sig = false := rfl

/-- `wordAggregateVerify` rejects any public-key list containing a non-canonical or out-of-subgroup
`G₁` word (`P.isElem₁ (d, pk) = false`). -/
theorem wordAggregateVerify_eq_false_of_not_isElem₁ (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {pks : List (List Bool)} {pk : List Bool}
    (hmem : pk ∈ pks) (hnot : P.isElem₁ (d, pk) = false)
    (hs : List (P.G₀.Carrier d)) (sig : List Bool) :
    wordAggregateVerify P d pks hs sig = false := by
  have hall : pks.all (fun pk' => P.isElem₁ (d, pk') && (pk' != P.G₁.encode d 0)) = false :=
    List.all_eq_false.mpr ⟨pk, hmem, by simp [hnot]⟩
  simp [wordAggregateVerify, hall]

/-- `wordAggregateVerify` rejects any public-key list containing the encoded `G₁` identity
element `P.G₁.encode d 0`. -/
theorem wordAggregateVerify_eq_false_of_mem_zero (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {pks : List (List Bool)} (hmem : P.G₁.encode d 0 ∈ pks)
    (hs : List (P.G₀.Carrier d)) (sig : List Bool) :
    wordAggregateVerify P d pks hs sig = false := by
  have hall : pks.all (fun pk' => P.isElem₁ (d, pk') && (pk' != P.G₁.encode d 0)) = false :=
    List.all_eq_false.mpr ⟨P.G₁.encode d 0, hmem, by simp⟩
  simp [wordAggregateVerify, hall]

/-- `wordAggregateVerify` rejects any non-canonical or out-of-subgroup `G₀` signature word
(`P.isElem₀ (d, sig) = false`). -/
theorem wordAggregateVerify_eq_false_of_not_isElem₀ (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (pks : List (List Bool)) (hs : List (P.G₀.Carrier d))
    {sig : List Bool} (hnot : P.isElem₀ (d, sig) = false) :
    wordAggregateVerify P d pks hs sig = false := by
  simp [wordAggregateVerify, hnot]

/-- Exact characterization of `wordAggregateVerify`: it accepts `(pks, hs, sig)` if and only if
`pks` is the canonical `G₁` encoding of a non-empty list `typedPks` of non-identity group elements,
`sig` decodes canonically to some `σ : P.G₀.Carrier d`, and algebraic `BGLS.verify` holds. -/
theorem wordAggregateVerify_eq_true_iff (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pks : List (List Bool)) (hs : List (P.G₀.Carrier d)) (sig : List Bool) :
    wordAggregateVerify P d pks hs sig = true ↔
      ∃ (typedPks : List (P.G₁.Carrier d)) (σ : P.G₀.Carrier d),
        typedPks ≠ [] ∧ (∀ pk ∈ typedPks, pk ≠ 0) ∧
          pks = typedPks.map (P.G₁.encode d) ∧ P.decode₀ d sig = some σ ∧
          verify (P.pair d) (P.G₁.generator d) typedPks hs σ := by
  constructor
  · intro h
    simp only [wordAggregateVerify, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨hne, hlen⟩, hall⟩, his₀⟩, hpair⟩ := h
    set typedPks := pks.map fun w => (P.decode₁ d w).getD 0
    have hmapEnc : typedPks.map (P.G₁.encode d) = pks := by
      rw [List.map_map]
      exact (List.map_congr_left fun w hw => by
        simpa only [Function.comp_def, id_eq, (hall w hw).1, ↓reduceIte] using
          (clean_encode₁ P d w).symm).trans (List.map_id pks)
    obtain ⟨σ, hdec, -⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem his₀
    change P.G₀.Carrier d at σ
    change P.decode₀ d sig = some σ at hdec
    have hpeq :
        (decide ((typedPks.map (P.G₁.encode d)).length = hs.length) && P.isElem₀ (d, sig) &&
          (P.pairEncoded (d, sig, P.G₁.encode d (P.G₁.generator d)) ==
            (List.zipWith (fun h pk => P.pairEncoded (d, P.G₀.encode d h, pk)) hs
                (typedPks.map (P.G₁.encode d))).foldl
              (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d 0))) = true := by
      simp only [hmapEnc, hlen, decide_true, his₀, Bool.true_and, hpair]
    have hver := ((pairingEq_encode_iff P.toDecodablePairingGroupFamily d typedPks hs sig).mp
      hpeq).2
    refine ⟨typedPks, σ, by simpa [typedPks] using hne, fun u hu hzero => ?_, hmapEnc.symm, hdec,
      by simpa [hdec] using hver⟩
    have hmem : P.G₁.encode d 0 ∈ pks := by
      rw [← hmapEnc, ← hzero]
      exact List.mem_map_of_mem hu
    exact (hall _ hmem).2 rfl
  · rintro ⟨typedPks, σ, hne, hnz, rfl, hdec, hver⟩
    have henc : sig = P.G₀.encode d σ := P.encode_eq_of_decode₀_eq_some hdec
    have his₀ : P.isElem₀ (d, sig) = true :=
      henc ▸ isElem₀_encode P.toDecodablePairingGroupFamily d σ
    have hpeq := (pairingEq_encode_iff P.toDecodablePairingGroupFamily d typedPks hs sig).mpr
      ⟨his₀, by simpa [hdec] using hver⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpeq
    simp only [wordAggregateVerify, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, decide_eq_true_eq, List.all_eq_true, bne_iff_ne]
    refine ⟨⟨⟨⟨by simp [hne], hpeq.1.1⟩, fun w hw => ?_⟩, his₀⟩, hpeq.2⟩
    rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
    exact ⟨P.G₁Dec.isElem_encode d u, fun heq => hnz u hu (P.G₁.encode_injective d heq)⟩

/-- Honest completeness of `wordAggregateVerify`: for any non-empty list of nonzero secret scalars
`sks` aligned with hash points `hs`, the encoded honest aggregate signature verifies. -/
theorem wordAggregateVerify_honest (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sks : List (ZMod (P.G₀.order d))) (hs : List (P.G₀.Carrier d))
    (hne : sks ≠ []) (hlen : sks.length = hs.length) (hsk : ∀ sk ∈ sks, sk ≠ 0) :
    wordAggregateVerify P d (sks.map fun sk => P.G₁.encode d (sk • P.G₁.generator d)) hs
      (P.G₀.encode d (List.zipWith (· • ·) sks hs).sum) = true := by
  rw [wordAggregateVerify_eq_true_iff]
  refine ⟨sks.map (· • P.G₁.generator d), (List.zipWith (· • ·) sks hs).sum, by simp [hne],
    fun pk hpk => ?_, by simp [List.map_map, Function.comp_def], P.decode₀_encode d _,
    verify_sum_honest (P.pair d) (P.G₁.generator d) hlen⟩
  rcases List.mem_map.mp hpk with ⟨sk, hmem, rfl⟩
  intro hzero
  have h0 : sk • P.G₁.generator d = (0 : ZMod (P.G₀.order d)) • P.G₁.generator d := by
    simpa only [zero_smul] using hzero
  exact hsk sk hmem (P.G₁.toFamily.smul_generator_injective d h0)

private theorem add_cleanSig_neg_encode (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (sig : List Bool) (corr : P.G₀.Carrier d) :
    P.G₀.add (d, if P.isElem₀ (d, sig) then sig else P.G₀.encode d 0,
      P.G₀.smul (d, P.G₀.order d - 1, P.G₀.encode d corr)) =
      P.G₀.encode d ((P.decode₀ d sig).getD 0 - corr) := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rw [clean_encode₀, P.G₀.smul_encode, ZMod.natCast_self_sub_one, neg_one_smul, P.G₀.add_encode,
    sub_eq_add_neg]

private theorem frames_length_le (w : List Bool) : (frames w).length ≤ w.length := by
  by_cases h : w = []
  · simp [h]
  · rw [frames_of_ne_nil h, List.length_cons]
    have hlt := length_dropDelimited_lt h
    have ih := frames_length_le (dropDelimited w)
    omega
termination_by w.length

private theorem succProbability_wordAggGame_le_typed {WordF TypedF : Type}
    {encW : WordF ↪ List Bool} (dec : Decoder encW)
    (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : ℕ → List Bool → FunctionOracleComp Bool WordF)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ)
    (hkey : ∀ u : P.G₁.Carrier d, (P.G₁.encode d u).length ≤ keyC * (n + 1) ^ keyD)
    (hreplay : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type)
        (handler : (q : List Bool ⊕ List Bool) →
          StateT Store PMF (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) q)) s,
        ProbOracleComp.runWith handler
            (routeWordProgram ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (A n pk)) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            (OracleComp.interpret handler
              (dec.decode <$>
                OracleComp.interpret
                  (fun req => wordQuery ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ req.1 req.2)
                  (savedRawWordReplay machine
                    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                    c e keyC keyD (n, pk, coins)))).run s)
    (decodeF : P.G₁.Carrier d → WordF → TypedF)
    (getMs : WordF → List (List Bool))
    (getTypedMs : TypedF → List (List Bool))
    (hgetMs : ∀ pk f, getTypedMs (decodeF pk f) = getMs f)
    (wordAccept : List Bool → WordF → List (P.G₀.Carrier d) → List (List Bool) → Bool)
    (typedAccept : P.G₁.Carrier d → TypedF → List (P.G₀.Carrier d) → List (List Bool) → Bool)
    (hacc : ∀ (pk : P.G₁.Carrier d) (w : List Bool) (hs : List (P.G₀.Carrier d))
      (signed : List (List Bool)),
      w.length ≤ savedCoinBudget c e keyC keyD n →
      wordAccept (P.G₁.encode d pk) (dec.decode w) hs signed = true →
      typedAccept pk (decodeF pk (dec.decode w)) hs signed = true) :
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    (Game.succProbability (do
      let (pk, sk) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
      let ⟨forged, cache, signed⟩ ←
        ProbOracleComp.runWith (ROMSignature.handler (P.blsNativeROMScheme n d) sk)
          (routeWordProgram digestEnc (A n pk)) ([], [])
      let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
        (hashAll P.toPairingGroupFamily d (getMs forged))).run cache
      return wordAccept pk forged hs.1 signed) : ℝ) ≤
      (Game.succProbability (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order d))
        let pk := α • P.G₁.generator d
        let coins ← BitString.uniformList (savedCoinBudget c e keyC keyD n)
        let ⟨forged, cache, signed⟩ ←
          (OracleComp.interpret
            (ROMSignature.handler (P.toPairingGroupFamily.blsTypedROMScheme d) α)
            ((decodeF pk ∘ dec.decode) <$>
              OracleComp.interpret (blsEncodeSignRoute P.toPairingGroupFamily d)
                (OracleComp.interpret (fun req => wordQuery digestEnc req.1 req.2)
                  (savedRawWordReplay machine
                    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                    c e keyC keyD (n, P.G₁.encode d pk, coins))))).run ([], [])
        let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
          (hashAll P.toPairingGroupFamily d (getTypedMs forged))).run cache
        return typedAccept pk forged hs.1 signed) : ℝ) + 1 / 2 ^ n := by
  intro digestEnc
  let idealGame : Game := do
    let (pk, sk) ← P.G₁.toFamily.schnorrIdealKeyGen d
    let ⟨forged, cache, signed⟩ ←
      ProbOracleComp.runWith (ROMSignature.handler (P.blsNativeROMScheme n d) sk)
        (routeWordProgram digestEnc (A n pk)) ([], [])
    let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
      (hashAll P.toPairingGroupFamily d (getMs forged))).run cache
    return wordAccept pk forged hs.1 signed
  have hadv := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (Game.closeTo_iff_advantage_le.mp ((P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).symm.bind_left
      (fun (pk, sk) => do
        let ⟨forged, cache, signed⟩ ←
          ProbOracleComp.runWith (ROMSignature.handler (P.blsNativeROMScheme n d) sk)
            (routeWordProgram digestEnc (A n pk)) ([], [])
        let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
          (hashAll P.toPairingGroupFamily d (getMs forged))).run cache
        return wordAccept pk forged hs.1 signed) : CloseTo _ idealGame ((1 : ℝ≥0) / 2 ^ n : ℝ≥0))))
  refine hadv.trans ?_
  push_cast
  refine add_le_add (mod_cast Game.succProbability_mono ?_) le_rfl
  dsimp only [idealGame, PrimeOrderGroupFamily.schnorrIdealKeyGen,
    PrimeOrderGroupFamily.Companion.toFamily]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
  refine PMF.bind_apply_mono_on_support _ true fun α _ => ?_
  set pk := α • P.G₁.generator d
  rw [hreplay (P.G₁.encode d pk) (hkey pk), PMF.bind_bind]
  refine PMF.bind_apply_mono_on_support _ true fun coins _ => ?_
  rw [OracleComp.interpret_map, StateT.run_map, interpret_handler_blsNative_eq_typed,
    OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map, PMF.monad_map_eq_map,
    PMF.bind_map, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨w, cache, signed⟩ hw => ?_
  have hwLen : w.length ≤ savedCoinBudget c e keyC keyD n :=
    length_of_mem_support_savedRawWordReplay machine _ c e keyC keyD n (hkey pk)
      (by simpa only [OracleComp.interpret_interpret] using hw)
  simp only [Function.comp_def, hgetMs]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨hs, _⟩ _ => ?_
  simp only [PMF.monad_pure_eq_pure, PMF.pure_apply]
  by_cases h1 : wordAccept (P.G₁.encode d pk) (dec.decode w) hs signed = true
  · simp [h1, hacc pk w hs signed hwLen h1]
  · simp [h1]

/-! ### Part 1: Generalized KOSK word-level security (`koskToSingleForger`) -/

/-- Word-level candidate KOSK aggregate forgery `(pks, ms, sks, sig)` where `sks` optionally reveals
scalar secret keys certifying non-challenge public keys. -/
structure WordKoskForgery where
  /-- Encoded public-key list (`G₁` words). -/
  pks : List (List Bool)
  /-- Message list. -/
  ms : List (List Bool)
  /-- Optional certifying secret keys aligned with `pks`. -/
  sks : List (Option ℕ)
  /-- Candidate aggregate signature (`G₀` word). -/
  sig : List Bool
  deriving DecidableEq

/-- Canonical framed encoding of `WordKoskForgery` and its total decoder. -/
dec_structure encWordKoskForgery decWordKoskForgery : WordKoskForgery where
  pks : Decoder.bits.list,
  ms : Decoder.bits.list,
  sks : Decoder.nat.option.list,
  sig : Decoder.bits

/-- Word-level certification of one KOSK entry `(pkᵢ, skᵢ?)` relative to challenge public key word
`pk`: either `pkᵢ = pk`, or `skᵢ? = some skᵢ` with `skᵢ • g₁ = pkᵢ`. -/
@[expose] def wordKoskCertified (P : PairingGroupFamily) (d : P.G₀.Desc) (pk : List Bool)
    (entry : List Bool × Option ℕ) : Bool :=
  (entry.1 == pk) || entry.2.any fun sk =>
    P.G₁.smul (d, sk, P.G₁.encode d (P.G₁.generator d)) == entry.1

/-- Word-level generalized KOSK admissibility: `pks`, `ms`, and `sks` have equal length; every
non-challenge key is certified by `wordKoskCertified`; and there is a unique index `i` with
`pks[i] = pk` and `ms[i] ∉ signed`. -/
@[expose] def wordKoskAdmissible (P : PairingGroupFamily) (d : P.G₀.Desc) (pk : List Bool)
    (pks ms : List (List Bool)) (sks : List (Option ℕ)) (signed : List (List Bool)) : Bool :=
  decide (pks.length = ms.length) && decide (pks.length = sks.length) &&
    decide ((pks.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) = 1) &&
    (pks.zip sks).all (wordKoskCertified P d pk)

/-- Native word-level generalized KOSK BGLS aggregate EUF-CMA game in the random-oracle model:
samples `(pk, sk)` via `P.G₁.toFamily.schnorrSigKeyGen n d`, runs `forger pk` with signing on
channel `false` and random oracle `H : List Bool → G₀` on channel `true` (shared lazily with
verification), and accepts iff `wordKoskAdmissible` (which certifies every key in `forged.pks` as
either the challenge key `pk` or `skᵢ • g₁`), canonical signature membership `P.isElem₀`, and the
aggregate pairing equation hold. No artificial length cap `N` restricts output list lengths. -/
@[expose] noncomputable def wordKoskGame (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (forger : List Bool → FunctionOracleComp Bool WordKoskForgery) : Game := do
  let (pk, sk) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
  let ⟨forged, cache, signed⟩ ←
    ProbOracleComp.runWith (ROMSignature.handler (P.blsNativeROMScheme n d) sk)
      (routeWordProgram digestEnc (forger pk)) ([], [])
  let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
    (hashAll P.toPairingGroupFamily d forged.ms)).run cache
  return wordKoskAdmissible P.toPairingGroupFamily d pk forged.pks forged.ms forged.sks signed &&
    (decide (forged.pks.length = hs.1.length) && P.isElem₀ (d, forged.sig) &&
      (P.pairEncoded (d, forged.sig, P.G₁.encode d (P.G₁.generator d)) ==
        (List.zipWith (fun h pk' => P.pairEncoded (d, P.G₀.encode d h, pk')) hs.1 forged.pks).foldl
          (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d 0)))

/-- **Asymptotic generalized KOSK unforgeability of word-level BGLS aggregate signatures** in the
random-oracle model against uniform strict oracle-PPT forgers (`IsOraclePPT encWordKoskForgery`):
allows arbitrary repeated occurrences of the challenge key on already-signed messages alongside a
unique fresh `(pk*, m*)`, over a deterministic per-parameter group schedule `description`. -/
@[expose] def WordKoskEUFCMA (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))] : Prop :=
  Game.Indistinguishable
    (fun (forger : ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery) n =>
      wordKoskGame P n (description n) (forger n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encWordKoskForgery)

/-! #### Word-level KOSK correction and certified reduction -/

private structure WordKoskPkMsg where
  pkWord : List Bool
  msg : List Bool

private enc_structure encWordKoskPkMsg : WordKoskPkMsg where
  pkWord : encBits,
  msg : encBits

private structure WordKoskCertHash where
  sk : Option ℕ
  hashWord : List Bool

private enc_structure encWordKoskCertHash : WordKoskCertHash where
  sk : (encSilentOption encNat),
  hashWord : encBits

private structure WordKoskEntry where
  pkWord : List Bool
  msg : List Bool
  sk : Option ℕ
  hashWord : List Bool

private enc_structure encWordKoskEntry : WordKoskEntry where
  pkWord : encBits,
  msg : encBits,
  sk : (encSilentOption encNat),
  hashWord : encBits

private structure WordKoskCorrInput (P : PairingGroupFamily) where
  groupParameters : P.G₀.Desc
  challengePK : List Bool
  pairs : List (List Bool × List Bool)
  pks : List (List Bool)
  ms : List (List Bool)
  sks : List (Option ℕ)
  hs : List (List Bool)

private enc_structure encWordKoskCorrInput (P : PairingGroupFamily) : WordKoskCorrInput P where
  groupParameters : (P.G₀.encDesc),
  challengePK : encBits,
  pairs : (encList (encProd encBits encBits)),
  pks : (encList encBits),
  ms : (encList encBits),
  sks : (encList (encSilentOption encNat)),
  hs : (encList encBits)

private structure WordKoskCorrPar (P : PairingGroupFamily) where
  groupParameters : P.G₀.Desc
  challengePK : List Bool
  pairs : List (List Bool × List Bool)

private enc_structure encWordKoskCorrPar (P : PairingGroupFamily) : WordKoskCorrPar P where
  groupParameters : (P.G₀.encDesc),
  challengePK : encBits,
  pairs : (encList (encProd encBits encBits))

private def wordKoskEntries (pks ms : List (List Bool)) (sks : List (Option ℕ))
    (hs : List (List Bool)) : List WordKoskEntry :=
  let left := (pks.zip ms).map fun p => WordKoskPkMsg.mk p.1 p.2
  let right := (sks.zip hs).map fun p => WordKoskCertHash.mk p.1 p.2
  (left.zip right).map fun p => WordKoskEntry.mk p.1.pkWord p.1.msg p.2.sk p.2.hashWord

private def wordKoskEntryTerm (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk : List Bool) (pairs : List (List Bool × List Bool)) (entry : WordKoskEntry) :
    List Bool :=
  let zero₀ := P.G₀.encode d 0
  if entry.pkWord == pk then
    let sigW := (pairs.lookup entry.msg).getD zero₀
    if P.isElem₀ (d, sigW) then sigW else zero₀
  else
    match entry.sk with
    | some sk =>
      if P.G₁.smul (d, sk, P.G₁.encode d (P.G₁.generator d)) == entry.pkWord then
        let hW := if P.isElem₀ (d, entry.hashWord) then entry.hashWord else zero₀
        P.G₀.smul (d, sk, hW)
      else zero₀
    | none => zero₀

private def wordKoskCorrection (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk : List Bool) (pairs : List (List Bool × List Bool))
    (pks ms : List (List Bool)) (sks : List (Option ℕ)) (hs : List (List Bool)) : List Bool :=
  (wordKoskEntries pks ms sks hs).foldl
    (fun acc e => P.G₀.add (d, acc, wordKoskEntryTerm P d pk pairs e))
    (P.G₀.encode d 0)

private def wordLogSignHandler (limit : ℕ) (request : Bool × List Bool)
    (pairs : List (List Bool × List Bool)) :
    FunctionOracleComp Bool (List Bool × List (List Bool × List Bool)) := do
  let reply ← List.take limit <$> ProbOracleComp.query request
  return (reply, if request.1 then pairs else (request.2, reply) :: pairs)

/-- Uniform strict oracle-PPT word-level KOSK-to-single-signer BLS reduction certifying
`BGLS.koskToSingleForger`: logs `(m, σ)` from channel-`false` signing queries (truncating oracle
replies to `replyLimit n`), hashes all forged messages via channel `true`, strips logged challenge
signatures and certified co-signer contributions via `wordKoskCorrection`, and outputs
`(forged.ms.getD j [], forged.sig - corr)`. -/
def wordKoskToSingleForger (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (replyLimit : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery) :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun n pk => do
    let (forged, pairs) ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (wordLogSignHandler (replyLimit n)))
        (A n pk)).run []
    let hs ← forged.ms.mapM fun m =>
      List.take (replyLimit n) <$> ProbOracleComp.query (true, m)
    let d := description n
    let j := (forged.pks.zip forged.ms).findIdx fun p =>
      decide (p.1 = pk ∧ p.2 ∉ pairs.map Prod.fst)
    let corr := wordKoskCorrection P d pk pairs forged.pks forged.ms forged.sks hs
    let sigWord := if P.isElem₀ (d, forged.sig) then forged.sig else P.G₀.encode d 0
    return (forged.ms.getD j [],
      P.G₀.add (d, sigWord, P.G₀.smul (d, P.G₀.order d - 1, corr)))

private theorem exists_encode_wordKoskEntryTerm (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk : List Bool) (pairs : List (List Bool × List Bool)) (entry : WordKoskEntry) :
    ∃ x : P.G₀.Carrier d, wordKoskEntryTerm P d pk pairs entry = P.G₀.encode d x := by
  dsimp only [wordKoskEntryTerm]
  by_cases hpk : (entry.pkWord == pk) = true
  · simp only [hpk, ↓reduceIte]
    exact ⟨_, clean_encode₀ P d _⟩
  · simp only [hpk, Bool.false_eq_true, ↓reduceIte]
    cases entry.sk with
    | none => exact ⟨0, rfl⟩
    | some sk =>
      dsimp only
      by_cases hc : (P.G₁.smul (d, sk, P.G₁.encode d (P.G₁.generator d)) == entry.pkWord) = true
      · simp only [hc, ↓reduceIte]
        exact ⟨_, by rw [clean_encode₀, P.G₀.smul_encode]⟩
      · simp [hc]

private theorem computableInPolyTime_wordKoskCorrection (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun inp : WordKoskCorrInput P.toPairingGroupFamily =>
        wordKoskCorrection P inp.groupParameters inp.challengePK inp.pairs
          inp.pks inp.ms inp.sks inp.hs)
      (encWordKoskCorrInput P.toPairingGroupFamily) encBits := by
  refine ComputableInPolyTime.foldlWith_inv
    (par := fun inp : WordKoskCorrInput P.toPairingGroupFamily =>
      WordKoskCorrPar.mk inp.groupParameters inp.challengePK inp.pairs)
    (list := fun inp : WordKoskCorrInput P.toPairingGroupFamily =>
      wordKoskEntries inp.pks inp.ms inp.sks inp.hs)
    (init := fun inp => P.G₀.encode inp.groupParameters 0)
    (step := fun par acc e =>
      P.G₀.add (par.groupParameters, acc,
        wordKoskEntryTerm P par.groupParameters par.challengePK par.pairs e))
    (by realize_ppt) (by realize_ppt [wordKoskEntries]) (by realize_ppt)
    (by realize_ppt [wordKoskEntryTerm])
    (fun inp acc => ∃ x : P.G₀.Carrier inp.groupParameters,
      acc = P.G₀.encode inp.groupParameters x)
    (fun _ => ⟨0, rfl⟩)
    (fun inp _ e _ ⟨x, hx⟩ =>
      let ⟨y, hy⟩ := exists_encode_wordKoskEntryTerm P inp.groupParameters inp.challengePK
        inp.pairs e
      ⟨x + y, by rw [hx, hy, P.G₀.add_encode]⟩)
    (size := fun inp => P.G₀.elemLenBound inp.groupParameters)
    (by simpa only [encUnary_apply, List.length_replicate] using
      (P.G₀.computableInPolyTime_elemLenBound (by realize_ppt)).polyBounded_length)
    (fun inp _ ⟨x, hx⟩ => hx ▸ P.G₀.length_encode_le_elemLenBound inp.groupParameters x)

private structure KoskStage1Out where
  secParam : ℕ
  pkWord : List Bool
  forged : WordKoskForgery
  pairs : List (List Bool × List Bool)

private enc_structure encKoskStage1Out : KoskStage1Out where
  secParam : encUnary,
  pkWord : encBits,
  forged : encWordKoskForgery,
  pairs : (encList (encProd encBits encBits))

private theorem isOraclePPTOn_koskLogRun
    {replyLimit : ℕ → ℕ} (hlimit : ComputableInPolyTime replyLimit encUnary encUnary)
    {A : ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery}
    (hA : IsOraclePPT encWordKoskForgery A) :
    IsOraclePPTOn (encProd encUnary encBits)
      (encProd encWordKoskForgery (encList (encProd encBits encBits)))
      (fun inp : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (wordLogSignHandler (replyLimit inp.1)))
          (A inp.1 inp.2)).run []) := by
  let HIn := (ℕ × List Bool) × (Bool × List Bool) × List (List Bool × List Bool)
  let encH := encHandlerCall (encProd encUnary encBits) (encFinEnum Bool)
    (encList (encProd encBits encBits))
  have hhand : IsOraclePPTOn encH (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨inp, req, log⟩ => wordLogSignHandler (replyLimit inp.1) req log) := by
    have _ : ComputableInPolyTime (fun ⟨_, ⟨op, _⟩, _⟩ => op : HIn → Bool) encH encBool :=
      (ComputableInPolyTime.of_finite (encIn := encFinEnum Bool) (encOut := encBool) id).comp
        (by realize_ppt [encH, encHandlerCall])
    have _ : IsOraclePPTOn encH encBits
        (fun ⟨⟨n, _⟩, req, _⟩ => List.take (replyLimit n) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) req) :=
      IsOraclePPTOn.query_take_with (opEncoding := encFinEnum Bool)
        (op := fun (⟨_, ⟨op, _⟩, _⟩ : HIn) => op) (request := fun (⟨_, ⟨_, msg⟩, _⟩ : HIn) => msg)
        (limit := fun (⟨⟨n, _⟩, _, _⟩ : HIn) => replyLimit n)
        (by realize_ppt [encH, encHandlerCall]) (by realize_ppt [encH, encHandlerCall])
        (by realize_ppt [encH, encHandlerCall])
    realize_ppt [encH, wordLogSignHandler, encHandlerCall]
  refine hA.on.run_interpret_preprocess_open_of_cons_le
    (input := encProd encUnary encBits) (operationEncoding := encFinEnum Bool)
    (entryEncoding := encProd encBits encBits) (prepare := id) (by realize_ppt) hhand
    (by realize_ppt)
    (entryBound := fun inp w => 2 * w.length + replyLimit inp.1 + 4)
    (by simpa only [encUnary_apply, List.length_replicate] using
      (by realize_ppt : ComputableInPolyTime
        (fun ⟨⟨n, _⟩, w⟩ => 2 * w.length + replyLimit n + 4 : (ℕ × List Bool) × List Bool → ℕ)
        (encProd (encProd encUnary encBits) encBits) encUnary).polyBounded_length) ?_
  intro inp req log result hres
  supp_cases hres [wordLogSignHandler] with ⟨reply, ⟨w, -, rfl⟩, rfl⟩
  cases req.1 with
  | true => exact Or.inl rfl
  | false =>
    refine Or.inr ⟨(req.2, _), rfl, ?_⟩
    have _ := List.length_take_le (replyLimit inp.1) w
    enc_len

/-- **`wordKoskToSingleForger` is uniformly strict oracle-PPT** whenever `description` and
`replyLimit` are computable in polynomial time and `A` is uniform strict oracle-PPT. -/
theorem isOraclePPT_wordKoskToSingleForger (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc} (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {replyLimit : ℕ → ℕ} (hlimit : ComputableInPolyTime replyLimit encUnary encUnary)
    {A : ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery}
    (hA : IsOraclePPT encWordKoskForgery A) :
    IsOraclePPT (encProd encBits encBits) (wordKoskToSingleForger P description replyLimit A) := by
  have hstage1 : IsOraclePPTOn (encProd encUnary encBits) encKoskStage1Out
      (fun inp : ℕ × List Bool => (fun r => KoskStage1Out.mk inp.1 inp.2 r.1 r.2) <$>
        (OracleComp.interpret (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (wordLogSignHandler (replyLimit inp.1))) (A inp.1 inp.2)).run []) :=
    (isOraclePPTOn_koskLogRun hlimit hA).map_with (by realize_ppt)
  have hstage2 : IsOraclePPTOn encKoskStage1Out (encList encBits)
      (fun s : KoskStage1Out => s.forged.ms.mapM fun m => List.take (replyLimit s.secParam) <$>
        ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, m)) :=
    IsOraclePPTOn.mapM_query_take true (by realize_ppt) (by realize_ppt)
  have _ := (computableInPolyTime_wordKoskCorrection P).comp
    (by realize_ppt : ComputableInPolyTime
      (fun p : KoskStage1Out × List (List Bool) =>
        WordKoskCorrInput.mk (description p.1.secParam) p.1.pkWord p.1.pairs
          p.1.forged.pks p.1.forged.ms p.1.forged.sks p.2)
      (encProd encKoskStage1Out (encList encBits)) (encWordKoskCorrInput P.toPairingGroupFamily))
  refine ((hstage1.bind hstage2.keep_input).map (by realize_ppt : ComputableInPolyTime
    (fun p : KoskStage1Out × List (List Bool) =>
      let s := p.1
      let d := description s.secParam
      let j := (s.forged.pks.zip s.forged.ms).findIdx fun q =>
        decide (q.1 = s.pkWord ∧ q.2 ∉ s.pairs.map Prod.fst)
      let corr := wordKoskCorrection P d s.pkWord s.pairs s.forged.pks s.forged.ms s.forged.sks p.2
      let sigW := if P.isElem₀ (d, s.forged.sig) then s.forged.sig else P.G₀.encode d 0
      (s.forged.ms.getD j [], P.G₀.add (d, sigW, P.G₀.smul (d, P.G₀.order d - 1, corr))))
    (encProd encKoskStage1Out (encList encBits)) (encProd encBits encBits))).congr
    fun _ _ _ _ => by
      simp only [wordKoskToSingleForger, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure, pmf_norm, PMF.map, Prod.map, id_eq, Function.comp_def]

/-! #### Bridging word-level KOSK to `BGLS.koskToSingleForger` -/

private def decodeKoskEntry (P : PairingGroupFamily) (d : P.G₀.Desc) (pk : P.G₁.Carrier d)
    (pkWord : List Bool) (sk? : Option ℕ) : P.G₁.Carrier d × Option (ZMod (P.G₀.order d)) :=
  if pkWord = P.G₁.encode d pk then (pk, sk?.map Nat.cast)
  else match sk? with
    | some sk =>
      if pkWord = P.G₁.encode d ((sk : ZMod (P.G₀.order d)) • P.G₁.generator d) then
        ((sk : ZMod (P.G₀.order d)) • P.G₁.generator d, some (sk : ZMod (P.G₀.order d)))
      else (P.G₁.generator d + pk, none)
    | none => (P.G₁.generator d + pk, none)

private def decodeKoskEntries (P : PairingGroupFamily) (d : P.G₀.Desc) (pk : P.G₁.Carrier d) :
    List (List Bool) → List (Option ℕ) →
      List (P.G₁.Carrier d) × List (Option (ZMod (P.G₀.order d)))
  | [], sks => ([], sks.map (Option.map Nat.cast))
  | pkW :: pks, [] =>
    let rest := decodeKoskEntries P d pk pks []
    ((if pkW = P.G₁.encode d pk then pk else P.G₁.generator d + pk) :: rest.1, [])
  | pkW :: pks, sk? :: sks =>
    let e := decodeKoskEntry P d pk pkW sk?
    let rest := decodeKoskEntries P d pk pks sks
    (e.1 :: rest.1, e.2 :: rest.2)

private def decodeWordKoskForgery (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk : P.G₁.Carrier d) (forged : WordKoskForgery) :
    KoskForgery P.toPairingGroupFamily d :=
  let entries := decodeKoskEntries P.toPairingGroupFamily d pk forged.pks forged.sks
  ⟨entries.1, forged.ms, entries.2, (P.decode₀ d forged.sig).getD 0⟩

private theorem decodeKoskEntry_fst_eq_iff (P : PairingGroupFamily) (d : P.G₀.Desc)
    (pk : P.G₁.Carrier d) (pkWord : List Bool) (sk? : Option ℕ) :
    (decodeKoskEntry P d pk pkWord sk?).1 = pk ↔ pkWord = P.G₁.encode d pk := by
  dsimp only [decodeKoskEntry]
  by_cases h1 : pkWord = P.G₁.encode d pk
  · simp [h1]
  · rcases sk? with _ | sk
    · simp [h1, P.G₁.toFamily.generator_ne_zero]
    · dsimp only
      split_ifs with h2
      · exact ⟨fun heq => absurd (h2.trans (congrArg (P.G₁.encode d) heq)) h1, fun h => absurd h h1⟩
      · simp [h1, P.G₁.toFamily.generator_ne_zero]

private theorem decodeKoskEntry_certified_iff (P : PairingGroupFamily) (d : P.G₀.Desc)
    (pk : P.G₁.Carrier d) (pkWord : List Bool) (sk? : Option ℕ) :
    koskCertified P d pk (decodeKoskEntry P d pk pkWord sk?) =
      wordKoskCertified P d (P.G₁.encode d pk) (pkWord, sk?) := by
  dsimp only [decodeKoskEntry, koskCertified, wordKoskCertified]
  by_cases h1 : pkWord = P.G₁.encode d pk
  · simp [h1]
  · rcases sk? with _ | sk
    · simp [h1, P.G₁.toFamily.generator_ne_zero]
    · by_cases h2 : pkWord = P.G₁.encode d ((sk : ZMod (P.G₀.order d)) • P.G₁.generator d)
      · simp [h2, h2 ▸ h1, P.G₁.smul_encode]
      · simp [h1, h2, Ne.symm h2, P.G₁.smul_encode, P.G₁.toFamily.generator_ne_zero]

private theorem decodeKoskEntries_spec (P : PairingGroupFamily) (d : P.G₀.Desc)
    (pk : P.G₁.Carrier d) :
    ∀ (pks : List (List Bool)) (sks : List (Option ℕ)),
      let res := decodeKoskEntries P d pk pks sks
      res.1.length = pks.length ∧ res.2.length = sks.length ∧
        (∀ i (hi : i < pks.length) (hi' : i < res.1.length),
          (res.1[i]'hi' = pk ↔ pks[i]'hi = P.G₁.encode d pk)) ∧
        (pks.length = sks.length →
          (res.1.zip res.2).all (koskCertified P d pk) =
            (pks.zip sks).all (wordKoskCertified P d (P.G₁.encode d pk)) ∧
          ((pks.zip sks).all (wordKoskCertified P d (P.G₁.encode d pk)) = true →
            res.1.map (P.G₁.encode d) = pks))
  | [], sks => by simp [decodeKoskEntries]
  | pkW :: pks, [] => by
    obtain ⟨hl1, -, hiff, -⟩ := decodeKoskEntries_spec P d pk pks []
    refine ⟨by simp [decodeKoskEntries, hl1], rfl, fun i hi hi' => ?_, fun h => by cases h⟩
    cases i with
    | zero =>
      by_cases h1 : pkW = P.G₁.encode d pk <;>
        simp [decodeKoskEntries, h1, P.G₁.toFamily.generator_ne_zero]
    | succ i => exact hiff i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
  | pkW :: pks, sk? :: sks => by
    obtain ⟨hl1, hl2, hiff, hcert⟩ := decodeKoskEntries_spec P d pk pks sks
    refine ⟨by simp [decodeKoskEntries, hl1], by simp [decodeKoskEntries, hl2], fun i hi hi' => ?_,
      fun hlen => ?_⟩
    · cases i with
      | zero => exact decodeKoskEntry_fst_eq_iff P d pk pkW sk?
      | succ i => exact hiff i (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')
    · obtain ⟨hall, hmap⟩ := hcert (Nat.succ.inj hlen)
      refine ⟨by simp [decodeKoskEntries, decodeKoskEntry_certified_iff, hall], fun htrue => ?_⟩
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at htrue
      simp only [decodeKoskEntries, List.map_cons, hmap htrue.2, List.cons.injEq, and_true]
      by_cases h1 : pkW = P.G₁.encode d pk
      · simp [decodeKoskEntry, h1]
      · rcases sk? with _ | sk
        · simp [wordKoskCertified, beq_false_of_ne h1] at htrue
        · simp only [wordKoskCertified, beq_false_of_ne h1, Bool.false_or, Option.any_some,
            P.G₁.smul_encode, beq_iff_eq] at htrue
          simp [decodeKoskEntry, htrue.1 ▸ h1, htrue.1.symm]

private theorem countP_findIdx_decodeKoskEntries (P : PairingGroupFamily) (d : P.G₀.Desc)
    (pk : P.G₁.Carrier d) (pks ms signed : List (List Bool)) (sks : List (Option ℕ)) :
    let pksT := (decodeKoskEntries P d pk pks sks).1
    (pksT.zip ms).countP (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) =
      (pks.zip ms).countP (fun p => decide (p.1 = P.G₁.encode d pk ∧ p.2 ∉ signed)) ∧
    (pksT.zip ms).findIdx (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) =
      (pks.zip ms).findIdx (fun p => decide (p.1 = P.G₁.encode d pk ∧ p.2 ∉ signed)) := by
  obtain ⟨hl, _, hiff, _⟩ := decodeKoskEntries_spec P d pk pks sks
  set pksT := (decodeKoskEntries P d pk pks sks).1
  have hmap :
      (pksT.zip ms).map (fun p => decide (p.1 = pk ∧ p.2 ∉ signed)) =
        (pks.zip ms).map (fun p => decide (p.1 = P.G₁.encode d pk ∧ p.2 ∉ signed)) := by
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    simp only [List.getElem_map, List.getElem_zip, decide_eq_decide]
    have hi : i < pks.length := by
      simp only [List.length_map, List.length_zip, hl, lt_min_iff] at h1
      exact h1.1
    exact and_congr_left' (hiff i hi (by omega))
  refine ⟨?_, ?_⟩
  · simpa only [List.count_eq_countP, List.countP_map, Function.comp_def, beq_true] using
      congrArg (List.count true) hmap
  · simpa only [List.findIdx_map, Function.comp_def, id_eq] using
      congrArg (List.findIdx id) hmap

private theorem wordKoskAdmissible_iff (P : PairingGroupFamily) (d : P.G₀.Desc)
    (pk : P.G₁.Carrier d) (pks ms signed : List (List Bool)) (sks : List (Option ℕ)) :
    let res := decodeKoskEntries P d pk pks sks
    koskAdmissible P d pk res.1 ms res.2 signed =
      wordKoskAdmissible P d (P.G₁.encode d pk) pks ms sks signed := by
  obtain ⟨hl1, hl2, _, hcert⟩ := decodeKoskEntries_spec P d pk pks sks
  obtain ⟨hcnt, _⟩ := countP_findIdx_decodeKoskEntries P d pk pks ms signed sks
  dsimp only [koskAdmissible, wordKoskAdmissible]
  rw [hl1, hl2, hcnt]
  by_cases hlen : pks.length = sks.length
  · rw [(hcert hlen).1]
  · simp [hlen]

private theorem wordKoskCorrection_foldl_eq (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk : P.G₁.Carrier d) (pairsT : List (List Bool × P.G₀.Carrier d)) :
    ∀ (pks ms : List (List Bool)) (sks : List (Option ℕ)) (hsT : List (P.G₀.Carrier d))
      (acc : P.G₀.Carrier d),
      let res := decodeKoskEntries P.toPairingGroupFamily d pk pks sks
      let pairsW := pairsT.map fun p => (p.1, P.G₀.encode d p.2)
      (wordKoskEntries pks ms sks (hsT.map (P.G₀.encode d))).foldl
          (fun a e => P.G₀.add (d, a, wordKoskEntryTerm P d (P.G₁.encode d pk) pairsW e))
          (P.G₀.encode d acc) =
        P.G₀.encode d (acc + koskCorrection P.toPairingGroupFamily d pk pairsT res.1 ms res.2 hsT)
  | pkW :: pks, m :: ms, sk? :: sks, h :: hsT, acc => by
    dsimp only [wordKoskEntries, decodeKoskEntries, koskCorrection]
    simp only [List.zip_cons_cons, List.map_cons, List.foldl_cons]
    have hterm :
        wordKoskEntryTerm P d (P.G₁.encode d pk) (pairsT.map fun p => (p.1, P.G₀.encode d p.2))
            ⟨pkW, m, sk?, P.G₀.encode d h⟩ =
          P.G₀.encode d
            (if (decodeKoskEntry P.toPairingGroupFamily d pk pkW sk?).1 = pk then
              (pairsT.lookup m).getD 0
            else (decodeKoskEntry P.toPairingGroupFamily d pk pkW sk?).2.getD 0 • h) := by
      dsimp only [wordKoskEntryTerm]
      by_cases hpk : pkW = P.G₁.encode d pk
      · have hfst : (decodeKoskEntry P.toPairingGroupFamily d pk pkW sk?).1 = pk :=
          (decodeKoskEntry_fst_eq_iff P.toPairingGroupFamily d pk pkW sk?).mpr hpk
        rw [ite_eq_left hfst]
        simp only [hpk, beq_self_eq_true, ↓reduceIte, List.lookup_map_snd]
        cases pairsT.lookup m <;> simp [isElem₀_encode]
      · rcases sk? with _ | sk
        · simp [decodeKoskEntry, hpk, beq_false_of_ne hpk, P.G₁.toFamily.generator_ne_zero]
        · by_cases hsk : pkW = P.G₁.encode d ((sk : ZMod (P.G₀.order d)) • P.G₁.generator d)
          · have hne : (sk : ZMod (P.G₀.order d)) • P.G₁.generator d ≠ pk := fun h =>
              hpk (hsk.trans (congrArg (P.G₁.encode d) h))
            simp [decodeKoskEntry, hsk, hsk ▸ hpk, hne, P.G₁.smul_encode, isElem₀_encode,
              P.G₀.smul_encode]
          · simp [decodeKoskEntry, hpk, hsk, Ne.symm hsk, beq_false_of_ne hpk,
              P.G₁.smul_encode, P.G₁.toFamily.generator_ne_zero]
    rw [hterm, P.G₀.add_encode]
    simpa only [wordKoskEntries, add_assoc] using
      wordKoskCorrection_foldl_eq P d pk pairsT pks ms sks hsT
        (acc + if (decodeKoskEntry P.toPairingGroupFamily d pk pkW sk?).1 = pk then
          (pairsT.lookup m).getD 0
        else (decodeKoskEntry P.toPairingGroupFamily d pk pkW sk?).2.getD 0 • h)
  | [], _, _, _, _ | _ :: _, [], _, _, _ | _ :: _, _ :: _, [], _, _
  | _ :: _, _ :: _, _ :: _, [], _ => by simp [wordKoskEntries, decodeKoskEntries, koskCorrection]

private noncomputable def savedCoinKoskForger (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) : KoskForger P.toPairingGroupFamily d where
  Coins := List Bool
  coins := BitString.uniformList (savedCoinBudget c e keyC keyD n)
  forge pk coins :=
    (decodeWordKoskForgery P d pk ∘ decWordKoskForgery.decode) <$>
      OracleComp.interpret (blsEncodeSignRoute P.toPairingGroupFamily d)
        (OracleComp.interpret
          (fun req => wordQuery ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ req.1 req.2)
          (savedRawWordReplay machine
            (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
            c e keyC keyD (n, P.G₁.encode d pk, coins)))

private theorem decWordKoskForgery_ms_length_le (w : List Bool) :
    (decWordKoskForgery.decode w).ms.length ≤ w.length := by
  change ((frames (undelimit (dropDelimited w))).map Decoder.bits.decode).length ≤ w.length
  rw [List.length_map]
  exact (frames_length_le _).trans ((length_undelimit_le _).trans (length_dropDelimited_le w))

private noncomputable def typedLogSignHandler (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (αs : ZMod (P.G₀.order d)) :
    (q : List Bool ⊕ List Bool) →
      StateT (List (List Bool × List Bool) × List (List Bool × P.G₀.Carrier d) ×
        List (List Bool)) PMF (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) q)
  | .inl m, (pairsW, cache, signed) => (ROMSignature.oracle (P.G₀.Carrier d) m cache).bind
      fun ⟨h, cache'⟩ =>
        let sig := P.G₀.encode d (αs • h)
        PMF.pure (sig, ((m, sig) :: pairsW, (cache', m :: signed)))
  | .inr x, (pairsW, cache, signed) => (ROMSignature.oracle (P.G₀.Carrier d) x cache).bind
      fun ⟨h, cache'⟩ => PMF.pure (h, (pairsW, (cache', signed)))

private theorem run_wordLogSign_eq_logSign {α : Type}
    (P : DecodablePairingGroupFamily) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (αs : ZMod (P.G₀.order d)) (prog : OracleComp RawWordSpec α)
    (pairsT : List (List Bool × P.G₀.Carrier d))
    (cache : List (List Bool × P.G₀.Carrier d)) (signed : List (List Bool)) :
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    (OracleComp.interpret (fun req => OracleComp.interpret (typedLogSignHandler P d αs)
          (wordQuery digestEnc req.1 req.2)) prog).run
        (pairsT.map (fun p => (p.1, P.G₀.encode d p.2)), (cache, signed)) =
      ((OracleComp.interpret (ROMSignature.handler (P.toPairingGroupFamily.blsTypedROMScheme d) αs)
        ((OracleComp.interpret (logSignHandler P.toPairingGroupFamily d)
          (OracleComp.interpret (blsEncodeSignRoute P.toPairingGroupFamily d)
            (OracleComp.interpret (fun req => wordQuery digestEnc req.1 req.2) prog))).run
          pairsT)).run (cache, signed)).map
        fun ⟨⟨a, pT⟩, st2⟩ => (a, (pT.map (fun p => (p.1, P.G₀.encode d p.2)), st2)) := by
  intro digestEnc
  induction prog using OracleComp.induction generalizing pairsT cache signed with
  | pure a => simp [interp_norm, pmf_norm]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind]
    rcases q with ⟨op, word⟩
    cases op <;> (
      simp only [interp_norm, wordQuery, blsEncodeSignRoute, OracleComp.sumHandler, logSignHandler,
        PairingGroupFamily.blsTypedROMScheme, StateT.run_bind, StateT.run_map, pmf_norm]
      dsimp only [StateT.run]
      simp only [typedLogSignHandler, ROMSignature.handler, interp_norm, pmf_norm]
      dsimp only [StateT.run, Functor.map, StateT.map]
      simp only [pmf_norm])
    · exact PMF.bind_congr_on_support _ _ _ fun hc _ => by
        simpa only [StateT.run, Functor.map, blsEncodeSignRoute, wordQuery,
          PairingGroupFamily.blsTypedROMScheme, List.map_cons] using
          ih (P.G₀.encode d (αs • hc.1)) ((word, αs • hc.1) :: pairsT) hc.2 (word :: signed)
    · exact PMF.bind_congr_on_support _ _ _ fun hc _ => by
        simpa only [StateT.run, Functor.map, blsEncodeSignRoute, wordQuery,
          PairingGroupFamily.blsTypedROMScheme, digestEnc, Function.Embedding.coeFn_mk] using
          ih (P.G₀.encode d hc.1) pairsT hc.2 signed

private theorem run_mapM_hash_take_eq
    (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (αs : ZMod (P.G₀.order d)) {limit : ℕ}
    (hlim : ∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ limit)
    (ms : List (List Bool)) (cache : List (List Bool × P.G₀.Carrier d))
    (signed : List (List Bool)) :
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    ProbOracleComp.runWith
        (ROMSignature.handler (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d αs))
        (routeWordProgram digestEnc
          (ms.mapM fun m => List.take limit <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, m)))
        (cache, signed) =
      ((OracleComp.interpret
          (ROMSignature.handler (P.toPairingGroupFamily.blsTypedROMScheme d) αs)
          (ms.mapM fun m =>
            OracleComp.query (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d)
              (P.G₀.Carrier d)) (.inr m))).run (cache, signed)).map
        fun ⟨hs, st⟩ => (hs.map (P.G₀.encode d), st) := by
  induction ms generalizing cache signed with
  | nil => simp [routeWordProgram, runWith_norm, interp_norm, pmf_norm]
  | cons m ms ih =>
    simp only [List.mapM_cons, routeWordProgram, wordQuery, liftOracleForger, interp_norm,
      ProbOracleComp.query, ProbOracleComp.runWith_eq_run_interpret, StateT.run_bind,
      StateT.run_map, StateT.run_pure, ROMSignature.handler, pmf_norm]
    dsimp only [StateT.run]
    simp only [pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun hc _ => ?_
    dsimp only [Function.Embedding.coeFn_mk]
    rw [List.take_of_length_le (hlim hc.1)]
    simpa only [routeWordProgram, wordQuery, liftOracleForger, ProbOracleComp.query,
      ProbOracleComp.runWith_eq_run_interpret, StateT.run, PMF.map, Function.comp_def,
      Function.Embedding.coeFn_mk, pmf_norm, List.map_cons] using
      congrArg (PMF.map fun r : List (List Bool) × _ => (P.G₀.encode d hc.1 :: r.1, r.2))
        (ih hc.2 signed)

private theorem run_wordLogSign_stage1 (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc)
    [Fintype (P.G₀.Carrier d)] (limit : ℕ)
    (hlim : ∀ x : P.G₀.Carrier d, (P.G₀.encode d x).length ≤ limit)
    (A : FunctionOracleComp Bool WordKoskForgery)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (α : ZMod (P.G₀.order d))
    (hreplay : ∀ (Store : Type)
      (handler : (q : List Bool ⊕ List Bool) →
        StateT Store PMF (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) q)) s,
      ProbOracleComp.runWith handler
          (routeWordProgram ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ A) s =
        (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
          (OracleComp.interpret handler
            (decWordKoskForgery.decode <$>
              OracleComp.interpret
                (fun req => wordQuery ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ req.1 req.2)
                (savedRawWordReplay machine
                  (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                  c e keyC keyD (n, P.G₁.encode d (α • P.G₁.generator d), coins)))).run s) :
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    ProbOracleComp.runWith
        (ROMSignature.handler (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d α))
        (routeWordProgram digestEnc
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (wordLogSignHandler limit)) A).run [])) ([], []) =
      (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
        ((OracleComp.interpret (ROMSignature.handler (P.toPairingGroupFamily.blsTypedROMScheme d) α)
          ((OracleComp.interpret (logSignHandler P.toPairingGroupFamily d)
            (OracleComp.interpret (blsEncodeSignRoute P.toPairingGroupFamily d)
              (OracleComp.interpret (fun req => wordQuery digestEnc req.1 req.2)
                (savedRawWordReplay machine
                  (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                  c e keyC keyD (n, P.G₁.encode d (α • P.G₁.generator d), coins))))).run
            [])).run ([], [])).map
          fun ⟨⟨w, pT⟩, st2⟩ =>
            ((decWordKoskForgery.decode w, pT.map fun p => (p.1, P.G₀.encode d p.2)), st2) := by
  intro digestEnc
  let h0 := ROMSignature.handler (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d α)
  have hstep :
      (fun req st =>
        (ProbOracleComp.runWith (fun r => OracleComp.interpret h0 (wordQuery digestEnc r.1 r.2))
          (StateT.run (wordLogSignHandler limit req) st.1) st.2).map
          fun ⟨⟨rep, p'⟩, st2⟩ => (rep, (p', st2))) =
      fun req => OracleComp.interpret (typedLogSignHandler P d α)
        (wordQuery digestEnc req.1 req.2) := by
    funext ⟨op, word⟩ ⟨pairsW, st2⟩
    cases op with
    | false =>
      have hnt := interpret_handler_blsNative_eq_typed P n d α (OracleComp.query (Sum.inl word)) st2
      simp only [interp_norm, StateT.run] at hnt
      dsimp only [StateT.run, wordLogSignHandler]
      simp only [h0, wordQuery, runWith_norm, interp_norm, pmf_norm, Bool.false_eq_true, ↓reduceIte]
      rw [hnt]
      simp only [typedLogSignHandler, blsEncodeSignRoute, OracleComp.sumHandler, interp_norm,
        ROMSignature.handler, PairingGroupFamily.blsTypedROMScheme, StateT.run_map, PMF.bind_const,
        pmf_norm]
      dsimp only [StateT.run, Functor.map, StateT.map]
      simp only [pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun hc _ => by
        simp [List.take_of_length_le (hlim (α • hc.1))]
    | true =>
      dsimp only [StateT.run, wordLogSignHandler]
      simp only [h0, wordQuery, runWith_norm, interp_norm, ROMSignature.handler, pmf_norm]
      dsimp only [StateT.run, Functor.map, StateT.map]
      simp only [typedLogSignHandler, pmf_norm]
      exact PMF.bind_congr_on_support _ _ _ fun hc _ => by
        simp [digestEnc, List.take_of_length_le (hlim hc.1)]
  rw [run_interpret_routeWordProgram, ProbOracleComp.runWith_run_interpret, hstep,
    ← run_interpret_routeWordProgram, hreplay _ (typedLogSignHandler P d α) ([], [], []),
    PMF.map_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  rw [OracleComp.interpret_map, StateT.run_map, OracleComp.interpret_interpret,
    ← List.map_nil (f := fun p : List Bool × P.G₀.Carrier d => (p.1, P.G₀.encode d p.2)),
    run_wordLogSign_eq_logSign P d α _ [] [] [], PMF.monad_map_eq_map, PMF.map_comp, PMF.map_comp]
  rfl

/-- Exact `PMF` law equality linking `wordEufCmaGame` of the certified word-level reduction
`wordKoskToSingleForger` (under ideal key generation) to `eufCmaGame` of
`BGLS.koskToSingleForger` on the saved-coin KOSK forger. -/
private theorem wordEufCmaGame_wordKoskToSingleForger_eq_typed
    (P : DecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (replyLimit : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ)
    (hlim : ∀ x : P.G₀.Carrier (description n),
      (P.G₀.encode (description n) x).length ≤ replyLimit n)
    (hkey : ∀ u : P.G₁.Carrier (description n),
      (P.G₁.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD)
    (hreplay : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type)
        (handler : (q : List Bool ⊕ List Bool) →
          StateT Store PMF
            (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier (description n)) q)) s,
        ProbOracleComp.runWith handler
            (routeWordProgram ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩ (A n pk)) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            (OracleComp.interpret handler
              (decWordKoskForgery.decode <$>
                OracleComp.interpret
                  (fun req => wordQuery ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
                    req.1 req.2)
                  (savedRawWordReplay machine
                    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                    c e keyC keyD (n, pk, coins)))).run s) :
    wordEufCmaGame ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
        { P.blsNativeROMScheme n (description n) with
          keyGen := P.G₁.toFamily.schnorrIdealKeyGen (description n) }
        (wordKoskToSingleForger P description replyLimit A n) =
      eufCmaGame (P.toPairingGroupFamily.blsTypedROMScheme (description n))
        (koskToSingleForger P.toPairingGroupFamily (description n)
          (savedCoinBudget c e keyC keyD n)
          (savedCoinKoskForger P (description n) machine c e keyC keyD n)) := by
  let d := description n
  let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
  rw [wordEufCmaGame_eq_handler_bind]
  dsimp only [eufCmaGame, PairingGroupFamily.blsTypedROMScheme,
    PrimeOrderGroupFamily.schnorrIdealKeyGen, PrimeOrderGroupFamily.Companion.toFamily,
    koskToSingleForger, savedCoinKoskForger]
  simp only [PMF.monad_bind_eq_bind, PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun α _ => ?_
  set pk := α • P.G₁.generator d
  set pkWord := P.G₁.encode d pk
  change (ProbOracleComp.runWith
    (ROMSignature.handler (P.blsNativeROMScheme n d) (P.G₁.toFamily.encScalar d α))
    (routeWordProgram digestEnc (wordKoskToSingleForger P description replyLimit A n pkWord))
    ([], [])).bind _ = _
  dsimp only [wordKoskToSingleForger]
  have hrouteBind {α β} (p : FunctionOracleComp Bool α) (f : α → FunctionOracleComp Bool β) :
      routeWordProgram digestEnc (p >>= f) =
        routeWordProgram digestEnc p >>= fun a => routeWordProgram digestEnc (f a) :=
    OracleComp.interpret_bind ..
  rw [hrouteBind, ProbOracleComp.runWith_bind,
    run_wordLogSign_stage1 P n d (replyLimit n) hlim (A n pkWord) machine c e keyC keyD α
      (hreplay pkWord (hkey pk)), PMF.bind_bind, PMF.bind_bind]
  refine PMF.bind_congr_on_support _ _ _ fun coins _ => ?_
  simp only [OracleComp.interpret_bind, StateT.run_bind, OracleComp.interpret_map,
    StateT.run_map, pmf_norm, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨w, pairsT⟩, cache, signed⟩ hmem => ?_
  have hwLen : w.length ≤ savedCoinBudget c e keyC keyD n := by
    rw [OracleComp.run_interpret_run_interpret, PMF.monad_map_eq_map,
      PMF.mem_support_map_iff] at hmem
    rcases hmem with ⟨⟨w', _, _, _⟩, hmem', h⟩
    cases h
    exact length_of_mem_support_savedRawWordReplay machine _ c e keyC keyD n (hkey pk)
      (by simpa only [OracleComp.interpret_interpret] using hmem')
  set forged := decWordKoskForgery.decode w
  rw [ite_eq_left (show (decodeWordKoskForgery P d pk forged).ms.length ≤
      savedCoinBudget c e keyC keyD n from (decWordKoskForgery_ms_length_le w).trans hwLen)]
  dsimp only [decodeWordKoskForgery]
  rw [hrouteBind, ProbOracleComp.runWith_bind, OracleComp.interpret_bind, StateT.run_bind,
    run_mapM_hash_take_eq P n d α hlim forged.ms cache signed,
    PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨hsT, cache', signed'⟩ _ => ?_
  simp only [routeWordProgram, OracleComp.interpret_pure, ProbOracleComp.runWith_pure,
    StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_bind, Function.comp_def]
  rw [show (pairsT.map fun p => (p.1, P.G₀.encode d p.2)).map Prod.fst = pairsT.map Prod.fst by
      simp [Function.comp_def],
    ← (countP_findIdx_decodeKoskEntries P.toPairingGroupFamily d pk
      forged.pks forged.ms (pairsT.map Prod.fst) forged.sks).2,
    wordKoskCorrection, wordKoskCorrection_foldl_eq P d pk pairsT forged.pks forged.ms forged.sks
      hsT 0, zero_add, add_cleanSig_neg_encode]
  simp only [blsNativeROMScheme, interp_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨hStar, _⟩ _ =>
    congrArg PMF.pure (Bool.eq_iff_iff.mpr ?_)
  dsimp only [d, pkWord]
  simp only [isElem₀_encode, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
    P.pairEncoded_encode, (P.GT.encode_injective (description n)).eq_iff, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem]

private theorem succProbability_wordKoskGame_le_koskGame
    (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ)
    (hkey : ∀ u : P.G₁.Carrier d, (P.G₁.encode d u).length ≤ keyC * (n + 1) ^ keyD)
    (hreplay : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type)
        (handler : (q : List Bool ⊕ List Bool) →
          StateT Store PMF (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) q)) s,
        ProbOracleComp.runWith handler
            (routeWordProgram ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (A n pk)) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            (OracleComp.interpret handler
              (decWordKoskForgery.decode <$>
                OracleComp.interpret
                  (fun req => wordQuery ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ req.1 req.2)
                  (savedRawWordReplay machine
                    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                    c e keyC keyD (n, pk, coins)))).run s) :
    (Game.succProbability (wordKoskGame P n d (A n)) : ℝ) ≤
      (Game.succProbability (koskGame P.toPairingGroupFamily d
        (savedCoinBudget c e keyC keyD n)
        (savedCoinKoskForger P d machine c e keyC keyD n)) : ℝ) + 1 / 2 ^ n := by
  simpa only [wordKoskGame, koskGame_eq, savedCoinKoskForger, Function.comp_def,
    OracleComp.interpret_map, StateT.run_map, PMF.monad_bind_eq_bind, PMF.bind_map] using
    succProbability_wordAggGame_le_typed decWordKoskForgery P n d A machine c e keyC keyD
      hkey hreplay (decodeWordKoskForgery P d) WordKoskForgery.ms KoskForgery.ms (fun _ _ => rfl)
      (fun pk f hs signed =>
        wordKoskAdmissible P.toPairingGroupFamily d pk f.pks f.ms f.sks signed &&
          (decide (f.pks.length = hs.length) && P.isElem₀ (d, f.sig) &&
            (P.pairEncoded (d, f.sig, P.G₁.encode d (P.G₁.generator d)) ==
              (List.zipWith (fun h pk' => P.pairEncoded (d, P.G₀.encode d h, pk')) hs f.pks).foldl
                (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d 0))))
      (fun pk f hs signed =>
        decide (f.pks.length ≤ savedCoinBudget c e keyC keyD n) &&
          koskAdmissible P.toPairingGroupFamily d pk f.pks f.ms f.sks signed &&
          decide (verify (P.pair d) (P.G₁.generator d) f.pks hs f.sig))
      fun pk w hs signed hwLen hwin => by
        set forged := decWordKoskForgery.decode w
        have ⟨hadm, hv⟩ := Bool.and_eq_true _ _ |>.mp hwin
        obtain ⟨⟨⟨hlen1, hlen2⟩, _⟩, hcert⟩ := by
          simpa only [wordKoskAdmissible, Bool.and_eq_true, decide_eq_true_eq] using hadm
        obtain ⟨hl1, _, _, hcertSpec⟩ := decodeKoskEntries_spec P.toPairingGroupFamily d pk
          forged.pks forged.sks
        rw [← (hcertSpec hlen2).2 hcert, pairingEq_encode_iff] at hv
        simp only [Bool.and_eq_true]
        exact ⟨⟨decide_eq_true (by
          simpa only [decodeWordKoskForgery, hl1, hlen1] using
            (decWordKoskForgery_ms_length_le w).trans hwLen),
          by simpa only [decodeWordKoskForgery, wordKoskAdmissible_iff] using hadm⟩,
          decide_eq_true hv.2⟩

/-- Concrete zero-multiplicative-loss KOSK-to-single-BLS reduction for a fixed replay machine
`(machine, c, e, keyC, keyD)` at parameter `n`: reduces `wordKoskGame` to `wordEufCmaGame` of
`P.blsNativeROMScheme n (description n)` on `wordKoskToSingleForger` with `2 / 2 ^ n` key-sampling
slack. -/
theorem succProbability_wordKoskGame_le_wordEufCmaGame (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (replyLimit : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Bool WordKoskForgery)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ)
    (hreplyLimit : ∀ x : P.G₀.Carrier (description n),
      (P.G₀.encode (description n) x).length ≤ replyLimit n)
    (hkey : ∀ u : P.G₁.Carrier (description n),
      (P.G₁.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD)
    (hreplay : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type)
        (handler : (q : List Bool ⊕ List Bool) →
          StateT Store PMF
            (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier (description n)) q)) s,
        ProbOracleComp.runWith handler
            (routeWordProgram
              ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩ (A n pk)) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            (OracleComp.interpret handler
              (decWordKoskForgery.decode <$>
                OracleComp.interpret
                  (fun req => wordQuery
                    ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩
                    req.1 req.2)
                  (savedRawWordReplay machine
                    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                    c e keyC keyD (n, pk, coins)))).run s) :
    (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ) ≤
      (Game.succProbability (wordEufCmaGame
        ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
        (P.blsNativeROMScheme n (description n))
        (wordKoskToSingleForger P description replyLimit A n)) : ℝ) + 2 / 2 ^ n := by
  let d := description n
  let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
  let idealBLS := { P.blsNativeROMScheme n d with keyGen := P.G₁.toFamily.schnorrIdealKeyGen d }
  have h3 := Game.coe_succProbability_le_add_of_advantage_le (NNReal.coe_le_coe.mpr
    (Game.closeTo_iff_advantage_le.mp ((P.G₁.toFamily.closeTo_schnorrSigKeyGen n d).bind_left _ :
      CloseTo (wordEufCmaGame digestEnc idealBLS
        (wordKoskToSingleForger P description replyLimit A n))
        (wordEufCmaGame digestEnc (P.blsNativeROMScheme n d)
          (wordKoskToSingleForger P description replyLimit A n)) ((1 : ℝ≥0) / 2 ^ n : ℝ≥0))))
  calc (Game.succProbability (wordKoskGame P n d (A n)) : ℝ)
      ≤ (Game.succProbability (koskGame P.toPairingGroupFamily d
          (savedCoinBudget c e keyC keyD n)
          (savedCoinKoskForger P d machine c e keyC keyD n)) : ℝ) + 1 / 2 ^ n :=
        succProbability_wordKoskGame_le_koskGame P n d A machine c e keyC keyD hkey hreplay
    _ ≤ (Game.succProbability (wordEufCmaGame digestEnc idealBLS
          (wordKoskToSingleForger P description replyLimit A n)) : ℝ) + 1 / 2 ^ n := by
        dsimp only [idealBLS, d, digestEnc]
        rw [wordEufCmaGame_wordKoskToSingleForger_eq_typed P description replyLimit A machine c e
          keyC keyD n hreplyLimit hkey hreplay]
        exact add_le_add (mod_cast succProbability_koskGame_le_single P.toPairingGroupFamily
          (description n) _ _) le_rfl
    _ ≤ ((Game.succProbability (wordEufCmaGame digestEnc (P.blsNativeROMScheme n d)
          (wordKoskToSingleForger P description replyLimit A n)) : ℝ) +
          ((1 : ℝ≥0) / 2 ^ n : ℝ)) + 1 / 2 ^ n := add_le_add h3 le_rfl
    _ = _ := by
        push_cast
        ring

/-- Intermediate asymptotic step toward generalized KOSK BGLS aggregate unforgeability from co-CDH
(unregistered step after [BonehGentryLynnShacham2003] and [BonehShoup2023], Sections 15.5.1–15.5.2;
**not** a registered cited endpoint theorem, tracking `#5293` and `#5739`): if
`P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n))` holds for a polynomial-time computable
deterministic group schedule `description`, then `WordKoskEUFCMA P description` holds against
every uniform strict oracle-PPT word forger over any asymmetric `DecodablePairingGroupFamily` (no
homomorphism `ψ`). Proved via the certified reduction `wordKoskToSingleForger`
(`isOraclePPT_wordKoskToSingleForger`), exact `PMF` law equality with `BGLS.koskToSingleForger`,
`BGLS.succProbability_koskGame_le_single`, and
`PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`.

Scope relative to full cited BGLS aggregate security:
1. **KOSK model without proof-of-possession:** the forger certifies non-challenge public keys by
   outputting scalar secret keys directly rather than through a PoP protocol.
2. **Deterministic description schedule:** fixes `PMF.pure (description n)` rather than a
   randomized group-generation setup. -/
theorem CoCDH.wordKoskEufCma_bgls (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    WordKoskEUFCMA P description := by
  have hdescPB : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length :=
    polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate] using hdesc.polyBounded_length.exists_le)
  have hEuf := PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme P hCoCDH hdescPB
  let replyLimit (n : ℕ) : ℕ := P.G₀.elemLenBound (description n)
  obtain ⟨keyC, keyD, hkey⟩ := exists_keyLenBound_G₁ P.toPairingGroupFamily description hdescPB
  refine Game.Indistinguishable.of_negligible_succProbability fun A hA => ?_
  obtain ⟨k, Control, _, machine, c, e, _, hreplay⟩ :=
    exists_savedRawWordReplay decWordKoskForgery keyC keyD hA
  have hnegBls := hEuf.negligible (wordKoskToSingleForger P description replyLimit A)
    (isOraclePPT_wordKoskToSingleForger P hdesc (P.G₀.computableInPolyTime_elemLenBound hdesc) hA)
  have hle (n : ℕ) :
      (Game.succProbability (wordKoskGame P n (description n) (A n)) : ℝ) ≤
        (Game.succProbability (wordEufCmaGame
          ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
          (P.blsNativeROMScheme n (description n))
          (wordKoskToSingleForger P description replyLimit A n)) : ℝ) + 2 / 2 ^ n :=
    succProbability_wordKoskGame_le_wordEufCmaGame P description replyLimit A machine c e keyC
      keyD n (P.G₀.length_encode_le_elemLenBound (description n)) (hkey n)
      (fun pk hpk => hreplay n pk hpk (P.G₀.Carrier (description n)) _)
  negligible using hle

/-! ### Part 2: Distinct-message word-level security (`bankedReduction`) -/

/-- Word-level candidate aggregate forgery `(pks, ms, sig)` without KOSK secret keys. -/
structure WordForgery where
  /-- Encoded public-key list (`G₁` words). -/
  pks : List (List Bool)
  /-- Message list. -/
  ms : List (List Bool)
  /-- Candidate aggregate signature (`G₀` word). -/
  sig : List Bool
  deriving DecidableEq

/-- Canonical framed encoding of `WordForgery` and its total decoder. -/
dec_structure encWordForgery decWordForgery : WordForgery where
  pks : Decoder.bits.list,
  ms : Decoder.bits.list,
  sig : Decoder.bits

/-- Native word-level distinct-message BGLS aggregate EUF-CMA game in the random-oracle model (no
KOSK): samples `(pk, sk)` via `P.G₁.toFamily.schnorrSigKeyGen n d`, runs `forger pk` with signing on
channel `false` and random oracle `H : List Bool → G₀` on channel `true`, and accepts iff
`forged.ms.Nodup`, `AggregateSignature.asigFresh pk forged.pks forged.ms signed`, every key in
`forged.pks` is a canonical `G₁` encoding (`P.isElem₁`), `forged.sig` is a canonical `G₀` encoding
(`P.isElem₀`), and the aggregate pairing equation holds. Because `wordAggregateVerify` additionally
forbids empty key lists and the identity key `P.G₁.encode d 0`, unforgeability for
`wordDistinctGame` is strictly stronger than for a game using `wordAggregateVerify`. No artificial
length cap `N` restricts the forger's output lists. -/
@[expose] noncomputable def wordDistinctGame (P : BiDecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (forger : List Bool → FunctionOracleComp Bool WordForgery) : Game := do
  let (pk, sk) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
  let ⟨forged, cache, signed⟩ ←
    ProbOracleComp.runWith
      (ROMSignature.handler (P.toDecodablePairingGroupFamily.blsNativeROMScheme n d) sk)
      (routeWordProgram digestEnc (forger pk)) ([], [])
  let hs ← (OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
    (hashAll P.toPairingGroupFamily d forged.ms)).run cache
  return decide forged.ms.Nodup &&
    AggregateSignature.asigFresh pk forged.pks forged.ms signed &&
    forged.pks.all (fun pk' => P.isElem₁ (d, pk')) &&
    (decide (forged.pks.length = hs.1.length) && P.isElem₀ (d, forged.sig) &&
      (P.pairEncoded (d, forged.sig, P.G₁.encode d (P.G₁.generator d)) ==
        (List.zipWith (fun h pk' => P.pairEncoded (d, P.G₀.encode d h, pk')) hs.1 forged.pks).foldl
          (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d 0)))

/-- **Asymptotic distinct-message unforgeability of word-level BGLS aggregate signatures** (no KOSK)
in the random-oracle model against uniform strict oracle-PPT forgers (`IsOraclePPT encWordForgery`),
over a deterministic per-parameter group schedule `description`. -/
@[expose] def WordDistinctEUFCMA (P : BiDecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))] : Prop :=
  Game.Indistinguishable
    (fun (forger : ℕ → List Bool → FunctionOracleComp Bool WordForgery) n =>
      wordDistinctGame P n (description n) (forger n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encWordForgery)

/-! #### Word-level distinct-message banked finish and certified co-CDH reduction -/

private structure BGLSFinishState where
  accWord : List Bool
  table : List BLSBankEntry
  remaining : List BLSBankSample

private enc_structure encBGLSFinishState : BGLSFinishState where
  accWord : encBits,
  table : (encList encBLSBankEntry),
  remaining : (encList encBLSBankSample)

private structure BGLSFinishItem where
  msg : List Bool
  pkWord : List Bool

private enc_structure encBGLSFinishItem : BGLSFinishItem where
  msg : encBits,
  pkWord : encBits

private structure BGLSFinishPar (P : PairingGroupFamily) where
  groupParameters : P.G₀.Desc
  leftZeroWord : List Bool

private enc_structure encBGLSFinishPar (P : PairingGroupFamily) : BGLSFinishPar P where
  groupParameters : (P.G₀.encDesc),
  leftZeroWord : encBits

private structure BGLSFinishInput (P : PairingGroupFamily) where
  caller : BLSBankCaller P
  out : WordForgery
  state : BLSBankState
  bound : ℕ

private enc_structure encBGLSFinishInput (P : PairingGroupFamily) : BGLSFinishInput P where
  caller : (encBLSBankCaller P),
  out : encWordForgery,
  state : encBLSBankState,
  bound : encUnary

private def bglsFinishBaseWord (P : BiDecodablePairingGroupFamily)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (par : BGLSFinishPar P.toPairingGroupFamily) (sample : BLSBankSample)
    (pkWord : List Bool) : List Bool :=
  let d := par.groupParameters
  let cleanPk := if P.isElem₁ (d, pkWord) then pkWord else P.G₁.encode d 0
  let rawBase := if sample.coin then par.leftZeroWord else ψEncoded (d, cleanPk)
  if P.isElem₀ (d, rawBase) then rawBase else P.G₀.encode d 0

private def bglsBankWordFinishStep (P : BiDecodablePairingGroupFamily)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (par : BGLSFinishPar P.toPairingGroupFamily)
    (st : BGLSFinishState) (item : BGLSFinishItem) : BGLSFinishState :=
  let d := par.groupParameters
  let found := blsBankLookupEntry st.table item.msg
  let sample : BLSBankSample :=
    (found.map fun e => ⟨e.coin, e.exponent⟩).getD (st.remaining.headD ⟨false, 0⟩)
  let table' :=
    if found.isSome then st.table else ⟨item.msg, sample.coin, sample.exponent⟩ :: st.table
  let term := P.G₀.smul (d, sample.exponent, bglsFinishBaseWord P ψEncoded par sample item.pkWord)
  ⟨P.G₀.add (d, st.accWord, term), table', st.remaining.tail⟩

private def bglsBankWordFinishFold (P : BiDecodablePairingGroupFamily)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (inp : BGLSFinishInput P.toPairingGroupFamily) : BGLSFinishState :=
  ((inp.out.ms.zip inp.out.pks).map fun p => BGLSFinishItem.mk p.1 p.2).foldl
    (bglsBankWordFinishStep P ψEncoded ⟨inp.caller.groupParameters, inp.caller.leftZeroWord⟩)
    ⟨P.G₀.encode inp.caller.groupParameters 0, inp.state.table, inp.state.remaining⟩

private def bglsBankWordFinish (P : BiDecodablePairingGroupFamily)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (inp : BGLSFinishInput P.toPairingGroupFamily) : List Bool :=
  let d := inp.caller.groupParameters
  if inp.state.aborted ||
      !(decide (inp.out.pks.length = inp.out.ms.length) &&
        decide (inp.out.ms.length ≤ inp.bound)) then
    P.G₀.encode d 0
  else
    let finalSt := bglsBankWordFinishFold P ψEncoded inp
    let sigWord := if P.isElem₀ (d, inp.out.sig) then inp.out.sig else P.G₀.encode d 0
    P.G₀.add (d, sigWord, P.G₀.smul (d, P.G₀.order d - 1, finalSt.accWord))

/-- Explicit uniform strict-PPT banked Coron co-CDH reduction for distinct-message BGLS aggregate
signatures (certifying `BGLS.bankedReduction`): samples the forger's coin tape `s`, `K = 3 * budget`
dyadic biased coins via `sampleDyadicCoin (budget + budget) 1` and approximate exponents via
`P.G₀.sampleExp n d`, replays `machine` against the shared word-level Coron oracle
(`blsBankReplayRaw`), decodes the output with `decWordForgery`, and extracts `(α * β) • g₀` via
`bglsBankWordFinish` using the encoded homomorphism `ψEncoded`. -/
noncomputable def bglsDistinctBankedCoCDHAdversary (P : BiDecodablePairingGroupFamily)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) : P.G₀.CoCDHAdversary P.G₁ :=
  fun n d u₀ u₁ v₀ => do
    let budget := savedCoinBudget c e keyC keyD n
    let s ← BitString.sampleList budget
    let cs ← OracleComp.replicate (budget + budget + budget)
      (ProbComp.sampleDyadicCoin (budget + budget) 1)
    let rhos ← OracleComp.replicate (budget + budget + budget) (P.G₀.sampleExp n d)
    let bank := (cs.zip rhos).map fun p => BLSBankSample.mk p.1 p.2
    let caller : BLSBankCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d u₀, P.G₁.encode d u₁, P.G₀.encode d v₀, s, bank⟩
    let res ← blsBankReplayRaw P.toPairingGroupFamily machine c e keyC keyD caller
    let outWord := bglsBankWordFinish P ψEncoded
      ⟨caller, decWordForgery.decode res.1, res.2, budget⟩
    return (P.decode₀ d outWord).getD 0

private theorem exists_encode_bglsFinishBaseWord (P : BiDecodablePairingGroupFamily)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (par : BGLSFinishPar P.toPairingGroupFamily) (sample : BLSBankSample) (pkWord : List Bool) :
    ∃ b : P.G₀.Carrier par.groupParameters,
      bglsFinishBaseWord P ψEncoded par sample pkWord = P.G₀.encode par.groupParameters b :=
  ⟨(P.decode₀ par.groupParameters _).getD 0,
    (P.toDecodableG₀.encode_decode_getD par.groupParameters _
      (0 : P.G₀.Carrier par.groupParameters)).symm⟩

private theorem computableInPolyTime_bglsBankWordFinish (P : BiDecodablePairingGroupFamily)
    {ψEncoded : P.G₀.Desc × List Bool → List Bool}
    (hψPoly : ComputableInPolyTime ψEncoded (encProd P.G₀.encDesc encBits) encBits) :
    ComputableInPolyTime (bglsBankWordFinish P ψEncoded)
      (encBGLSFinishInput P.toPairingGroupFamily) encBits := by
  let eMax (inp : BGLSFinishInput P.toPairingGroupFamily) : ℕ :=
    2 * (encList encBits inp.out.ms).length +
      (encList encBLSBankSample inp.state.remaining).length +
      (encBLSBankSample ⟨false, 0⟩).length + 8
  let sBound (inp : BGLSFinishInput P.toPairingGroupFamily) : ℕ :=
    2 * P.G₀.elemLenBound inp.caller.groupParameters +
      2 * ((encList encBLSBankEntry inp.state.table).length +
        inp.out.ms.length * (2 * eMax inp + 1)) +
      (encList encBLSBankSample inp.state.remaining).length + 16
  let inv (inp : BGLSFinishInput _) (pre : List BGLSFinishItem) (st : BGLSFinishState) : Prop :=
    (∃ x, st.accWord = P.G₀.encode inp.caller.groupParameters x) ∧
    (encList encBLSBankSample st.remaining).length ≤
      (encList encBLSBankSample inp.state.remaining).length ∧
    (encList encBLSBankEntry st.table).length ≤
      (encList encBLSBankEntry inp.state.table).length + pre.length * (2 * eMax inp + 1)
  have _ : ComputableInPolyTime (bglsBankWordFinishFold P ψEncoded)
      (encBGLSFinishInput P.toPairingGroupFamily) encBGLSFinishState := by
    refine (ComputableInPolyTime.foldlWith_spec
      (par := fun i => BGLSFinishPar.mk i.caller.groupParameters i.caller.leftZeroWord)
      (list := fun i => (i.out.ms.zip i.out.pks).map fun p => BGLSFinishItem.mk p.1 p.2)
      (init := fun i => ⟨P.G₀.encode i.caller.groupParameters 0, i.state.table, i.state.remaining⟩)
      (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (by realize_ppt [bglsBankWordFinishStep, bglsFinishBaseWord, blsBankLookupEntry])
      inv (fun _ => ⟨⟨0, rfl⟩, le_rfl, by simp⟩) ?_
      (by simpa only [encUnary_apply, List.length_replicate] using
        (show ComputableInPolyTime sBound _ encUnary by
          realize_ppt [sBound, eMax]).polyBounded_length)
      fun inp pre st hpre ⟨⟨x, hx⟩, hremL, htabL⟩ => by
        have _ := hx ▸ P.G₀.length_encode_le_elemLenBound inp.caller.groupParameters x
        have _ := htabL.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (hpre.length_le.trans
          (by simpa only [List.length_map, List.length_zip] using
            Nat.min_le_left inp.out.ms.length inp.out.pks.length))) _)
        enc_len [sBound, encBGLSFinishState_apply]).1
    intro inp pre st item hpre ⟨⟨x, hx⟩, hremL, htabL⟩
    dsimp only [bglsBankWordFinishStep]
    set found := blsBankLookupEntry st.table item.msg
    set sample := (found.map fun e => BLSBankSample.mk e.coin e.exponent).getD
      (st.remaining.headD ⟨false, 0⟩)
    obtain ⟨b, hb⟩ := exists_encode_bglsFinishBaseWord P ψEncoded
      ⟨inp.caller.groupParameters, inp.caller.leftZeroWord⟩ sample item.pkWord
    refine ⟨⟨x + (sample.exponent : ZMod (P.G₀.order inp.caller.groupParameters)) • b, by
        rw [hx, hb, P.G₀.smul_encode, P.G₀.add_encode]⟩,
      (length_encList_sublist encBLSBankSample st.remaining.tail_sublist).trans hremL, ?_⟩
    rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
    cases hf : found with
    | some _ =>
      simpa only [Option.isSome_some, ↓reduceIte] using
        htabL.trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
    | none =>
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (hpre.subset (by simp : item ∈ pre ++ [item]))
      have _ : p.1.length ≤ (encList encBits inp.out.ms).length :=
        length_le_encList_of_mem encBits (List.of_mem_zip hp).1
      have hsLen :=
        (length_encBLSBankSample_headD_le st.remaining).trans (Nat.add_le_add_right hremL _)
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, sample, hf,
        Option.map_none, Option.getD_none]
      enc_len [eMax, encBLSBankSample_apply, encBLSBankEntry_apply, encBLSBankEntryFields]
        at hsLen htabL ⊢
  realize_ppt [bglsBankWordFinish]

attribute [local fun_prop] PrimeOrderGroupFamily.encCoCDHInput_secParam_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_groupParameters_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_leftZero_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_leftOne_polyTime
  PrimeOrderGroupFamily.encCoCDHInput_rightZero_polyTime

/-- **`bglsDistinctBankedCoCDHAdversary` is uniform strict PPT** whenever `ψEncoded` is computable
in polynomial time. -/
theorem isPPT_bglsDistinctBankedCoCDHAdversary (P : BiDecodablePairingGroupFamily)
    {ψEncoded : P.G₀.Desc × List Bool → List Bool}
    (hψPoly : ComputableInPolyTime ψEncoded (encProd P.G₀.encDesc encBits) encBits)
    {k : ℕ} {Control : Type} [Finite Control]
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    (bglsDistinctBankedCoCDHAdversary P ψEncoded machine c e keyC keyD).IsPPT := by
  have _ := isPPTOn_blsBankReplayRaw P.toPairingGroupFamily machine c e keyC keyD
  have _ := computableInPolyTime_bglsBankWordFinish P hψPoly
  have _ := decWordForgery.computableInPolyTime
  refine (by realize_ppt : IsPPTOn (P.G₀.encCoCDHInput P.G₁) encBits fun x => do
    let budget := savedCoinBudget c e keyC keyD x.secParam
    let s ← BitString.sampleList budget
    let cs ← OracleComp.replicate (budget + budget + budget)
      (ProbComp.sampleDyadicCoin (budget + budget) 1)
    let rhos ← OracleComp.replicate (budget + budget + budget)
      (P.G₀.sampleExp x.secParam x.groupParameters)
    let caller : BLSBankCaller P.toPairingGroupFamily :=
      ⟨x.secParam, x.groupParameters, P.G₀.encode x.groupParameters x.leftZero,
        P.G₁.encode x.groupParameters x.leftOne, P.G₀.encode x.groupParameters x.rightZero,
        s, (cs.zip rhos).map fun p => BLSBankSample.mk p.1 p.2⟩
    let res ← blsBankReplayRaw P.toPairingGroupFamily machine c e keyC keyD caller
    let outWord := bglsBankWordFinish P ψEncoded
      ⟨caller, decWordForgery.decode res.1, res.2, budget⟩
    return if P.isElem₀ (x.groupParameters, outWord) then outWord
      else P.G₀.encode x.groupParameters 0).congr fun x => ?_
  dsimp only [bglsDistinctBankedCoCDHAdversary]
  simp only [pmf_norm]
  iterate 4 refine PMF.bind_congr_on_support _ _ _ fun _ _ => ?_
  exact congrArg PMF.pure (clean_encode₀ P.toDecodablePairingGroupFamily x.groupParameters _)

/-! #### Bridging word-level distinct-message BGLS to `BGLS.bankedReduction` -/

private def decodeWordForgery (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (forged : WordForgery) : Forgery P.toPairingGroupFamily d where
  pks := forged.pks.map fun w => (P.decode₁ d w).getD 0
  ms := forged.ms
  sig := (P.decode₀ d forged.sig).getD 0

private noncomputable def savedCoinDistinctForger (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ) :
    Forger P.toPairingGroupFamily d where
  Coins := List Bool
  coins := BitString.uniformList (savedCoinBudget c e keyC keyD n)
  forge u s :=
    (decodeWordForgery P d ∘ decWordForgery.decode) <$>
      OracleComp.interpret (blsEncodeSignRoute P.toPairingGroupFamily d)
        (OracleComp.interpret
          (fun req => wordQuery ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ req.1 req.2)
          (savedRawWordReplay machine
            (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
            c e keyC keyD (n, P.G₁.encode d u, s)))

private theorem callBounded_savedCoinDistinctForger (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) {k : ℕ} {Control : Type}
    (machine : MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ) :
    (savedCoinDistinctForger P d machine c e keyC keyD n).CallBounded
      (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n) := by
  intro u s
  have hraw := isQueryBounded_savedRawWordReplay machine
    (fun req_op req_w => wordQuery ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ req_op req_w)
    (isQueryBounded_wordQuery ⟨P.G₀.encode d, P.G₀.encode_injective d⟩) c e keyC keyD n
    (P.G₁.encode d u) s
  rw [savedRawWordReplay_eq_interpret] at hraw
  have ⟨hs, hh⟩ := callBounded_blsEncodeSignRoute P.toPairingGroupFamily d
    (hraw.of_le fun q => by cases q <;> simp [signingCost])
    (hraw.of_le fun q => by cases q <;> simp [hashCost])
  exact ⟨(OracleComp.isCostBounded_map_iff _ _ _).mpr hs,
    (OracleComp.isCostBounded_map_iff _ _ _).mpr hh⟩

private theorem decWordForgery_pks_length_le (w : List Bool) :
    (decWordForgery.decode w).pks.length ≤ w.length := by
  change ((frames (undelimit w)).map Decoder.bits.decode).length ≤ w.length
  rw [List.length_map]
  exact (frames_length_le _).trans (length_undelimit_le w)

private theorem bglsBankWordFinish_foldl_eq (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ u : P.G₁.Carrier d, ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ u))
    (u₀ : P.G₀.Carrier d) (samples : List BLSBankSample) :
    ∀ (ms pksW : List (List Bool)) (acc : P.G₀.Carrier d)
      (tabW : List BLSBankEntry)
      (tabT : List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ))) (count : ℕ),
      tabW.map (fun e => (e.query, (e.coin, (e.exponent : ZMod (P.G₀.order d))))) =
        tabT.map (Prod.map id Prod.fst) →
      let samplesT := samples.map fun s => (s.coin, (s.exponent : ZMod (P.G₀.order d)))
      let items := (ms.zip pksW).map fun p => BGLSFinishItem.mk p.1 p.2
      let finalSt := items.foldl
        (bglsBankWordFinishStep P ψEncoded ⟨d, P.G₀.encode d u₀⟩)
        ⟨P.G₀.encode d acc, tabW, samples.drop count⟩
      let entries := bankedLookupList (false, 0) samplesT ms (tabT, count)
      finalSt.accWord = P.G₀.encode d (acc +
        (List.zipWith (fun e pk => if e.1 then e.2 • u₀ else e.2 • ψ pk) entries
          (pksW.map fun w => (P.decode₁ d w).getD 0)).sum)
  | m :: ms, pkW :: pksW, acc, tabW, tabT, count, htab => by
    let samplesT := samples.map fun s => (s.coin, (s.exponent : ZMod (P.G₀.order d)))
    have hlook := blsBankLookupEntry_map_eq (P.G₀.order d) m tabW tabT htab
    have hsel := blsBankSelectSample_eq (P.G₀.order d) m samples
      ⟨tabW, false, samples.drop count⟩ tabT count rfl htab
    have hisSome : (blsBankLookupEntry tabW m).isSome = (tabT.lookup m).isSome := by
      simpa only [Option.isSome_map] using congrArg Option.isSome hlook
    set sW : BLSBankSample :=
      ((blsBankLookupEntry tabW m).map fun e => ⟨e.coin, e.exponent⟩).getD
        ((samples.drop count).headD ⟨false, 0⟩)
    set sT := ((tabT.lookup m).map Prod.fst).getD (samplesT.getD count (false, 0))
    have hc : sW.coin = sT.1 := congrArg Prod.fst hsel
    have hre : (sW.exponent : ZMod (P.G₀.order d)) = sT.2 := congrArg Prod.snd hsel
    have hterm :
        P.G₀.smul (d, sW.exponent,
          bglsFinishBaseWord P ψEncoded ⟨d, P.G₀.encode d u₀⟩ sW pkW) =
        P.G₀.encode d (if sT.1 then sT.2 • u₀ else sT.2 • ψ ((P.decode₁ d pkW).getD 0)) := by
      dsimp only [bglsFinishBaseWord]
      rw [clean_encode₁, hψEncoded, hc]
      cases sT.1 <;>
        simp only [Bool.false_eq_true, ↓reduceIte, isElem₀_encode, P.G₀.smul_encode, hre]
    simp only [List.zip_cons_cons, List.map_cons, List.foldl_cons, bglsBankWordFinishStep,
      List.tail_drop, bankedLookupList]
    change (List.foldl _
      (⟨P.G₀.add (d, P.G₀.encode d acc,
          P.G₀.smul (d, sW.exponent, bglsFinishBaseWord P ψEncoded ⟨d, P.G₀.encode d u₀⟩ sW pkW)),
        if (blsBankLookupEntry tabW m).isSome then tabW else ⟨m, sW.coin, sW.exponent⟩ :: tabW,
        samples.drop (count + 1)⟩ : BGLSFinishState) _).accWord = _
    rw [hterm, P.G₀.add_encode]
    rcases hfl : tabT.lookup m with _ | ⟨⟨b, r⟩, _⟩
    · have hsT' : sT = samplesT.getD count (false, 0) := by simp [sT, hfl]
      have htab' :
          ((⟨m, sW.coin, sW.exponent⟩ :: tabW).map
            fun e => (e.query, (e.coin, (e.exponent : ZMod (P.G₀.order d))))) =
          ((m, (samplesT.getD count (false, 0), count)) :: tabT).map (Prod.map id Prod.fst) := by
        simp only [List.map_cons, Prod.map, id_eq, htab, hsT' ▸ hsel]
      simpa only [hisSome, hfl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hsT',
        List.zipWith_cons_cons, List.sum_cons, add_assoc] using
        bglsBankWordFinish_foldl_eq P d ψ ψEncoded hψEncoded u₀ samples ms pksW
          (acc + if (samplesT.getD count (false, 0)).1 then
            (samplesT.getD count (false, 0)).2 • u₀
          else (samplesT.getD count (false, 0)).2 • ψ ((P.decode₁ d pkW).getD 0))
          (⟨m, sW.coin, sW.exponent⟩ :: tabW)
          ((m, (samplesT.getD count (false, 0), count)) :: tabT) (count + 1) htab'
    · simpa only [hisSome, hfl, Option.isSome_some, ↓reduceIte, sT, Option.map_some,
        Option.getD_some, List.zipWith_cons_cons, List.sum_cons, add_assoc] using
        bglsBankWordFinish_foldl_eq P d ψ ψEncoded hψEncoded u₀ samples ms pksW
          (acc + if b then r • u₀ else r • ψ ((P.decode₁ d pkW).getD 0)) tabW tabT (count + 1)
          htab
  | [], _, acc, _, _, _, _ | _ :: _, [], acc, _, _, _, _ => by simp [bankedLookupList]

private theorem bglsBankWordFinish_eq (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (ψ : P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ u : P.G₁.Carrier d, ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ u))
    (u₀ : P.G₀.Carrier d) (u₁ : P.G₁.Carrier d) (v₀ : P.G₀.Carrier d)
    (forgerCoins : List Bool) (n N : ℕ) (samples : List BLSBankSample)
    (out : WordForgery) (stW : BLSBankState)
    (tabT : List (List Bool × ((Bool × ZMod (P.G₀.order d)) × ℕ))) (abortedT : Bool) (countT : ℕ)
    (hab : stW.aborted = abortedT)
    (hrem : stW.remaining = samples.drop countT)
    (htab : stW.table.map (fun e => (e.query, (e.coin, (e.exponent : ZMod (P.G₀.order d))))) =
      tabT.map (Prod.map id Prod.fst)) :
    let caller : BLSBankCaller P.toPairingGroupFamily :=
      ⟨n, d, P.G₀.encode d u₀, P.G₁.encode d u₁, P.G₀.encode d v₀, forgerCoins, samples⟩
    let samplesT := samples.map fun s => (s.coin, (s.exponent : ZMod (P.G₀.order d)))
    (P.decode₀ d (bglsBankWordFinish P ψEncoded ⟨caller, out, stW, N⟩)).getD 0 =
      bankedReductionFinish P.toPairingGroupFamily d ψ N u₀ samplesT
        (decodeWordForgery P d out) (tabT, abortedT, countT) := by
  dsimp only [bglsBankWordFinish, bglsBankWordFinishFold, bankedReductionFinish, decodeWordForgery]
  rw [hab, hrem]
  cases abortedT with
  | true => simp [P.decode₀_encode]
  | false =>
    simp only [Bool.false_eq_true, Bool.false_or, ↓reduceIte, List.length_map]
    by_cases hcond : out.pks.length = out.ms.length ∧ out.ms.length ≤ N
    · have hfold := bglsBankWordFinish_foldl_eq P d ψ ψEncoded hψEncoded u₀ samples
        out.ms out.pks 0 stW.table tabT countT htab
      simp only [zero_add] at hfold
      simp only [hcond.1, hcond.2, decide_true, Bool.and_self, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, and_self, hfold, add_cleanSig_neg_encode P.toDecodablePairingGroupFamily,
        P.decode₀_encode, Option.getD_some]
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        ← not_and_or, hcond, not_false_eq_true, ↓reduceIte, P.decode₀_encode, Option.getD_some]

/-- Exact `PMF` law equality linking `P.G₀.coCdhGame` of `bglsDistinctBankedCoCDHAdversary` to
`BGLS.bankedReduction` on `savedCoinDistinctForger` with `sampleDyadicCoin` and `sampleExp`. -/
private theorem coCdhGame_bglsDistinctBankedCoCDHAdversary_eq
    (P : BiDecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d), ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ) :
    P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m))
        (bglsDistinctBankedCoCDHAdversary P ψEncoded machine c e keyC keyD) n =
      (do
        let α ← PMF.uniformOfFintype (ZMod (P.G₀.order (description n)))
        let β ← PMF.uniformOfFintype (ZMod (P.G₀.order (description n)))
        let z ← bankedReduction P.toPairingGroupFamily (description n) (ψ (description n))
          (savedCoinBudget c e keyC keyD n)
          (savedCoinDistinctForger P (description n) machine c e keyC keyD n)
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n +
            savedCoinBudget c e keyC keyD n)
          (ProbComp.eval (ProbComp.sampleDyadicCoin
            (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) 1))
          (α • P.G₀.generator (description n)) (α • P.G₁.generator (description n))
          (β • P.G₀.generator (description n))
          ((ProbComp.eval (P.G₀.sampleExp n (description n))).map
            (Nat.cast : ℕ → ZMod (P.G₀.order (description n))))
        return decide (z = (α * β) • P.G₀.generator (description n))) := by
  let d := description n
  let budget := savedCoinBudget c e keyC keyD n
  let K := budget + budget + budget
  dsimp only [PrimeOrderGroupFamily.coCdhGame, Game.withSetup, coCdhExperiment,
    bglsDistinctBankedCoCDHAdversary, blsBankReplayRaw, bankedReduction, savedCoinDistinctForger]
  simp only [PMF.pure_bind, pmf_norm, ProbComp.eval_uniform, BitString.eval_sampleList,
    ProbComp.eval_replicate_iid, PMF.iid_map]
  refine PMF.bind_congr_on_support _ _ _ fun α _ =>
    PMF.bind_congr_on_support _ _ _ fun β _ =>
      PMF.bind_congr_on_support _ _ _ fun s _ =>
        PMF.bind_congr_on_support _ _ _ fun cs _ =>
          PMF.bind_congr_on_support _ _ _ fun rhosN _ => ?_
  let samplesW := List.ofFn fun i : Fin K => BLSBankSample.mk (cs i) (rhosN i)
  let samplesT := List.ofFn fun i : Fin K => (cs i, (rhosN i : ZMod (P.G₀.order d)))
  have hzip : ((List.ofFn cs).zip (List.ofFn rhosN)).map (fun p => BLSBankSample.mk p.1 p.2) =
      samplesW := List.ext_getElem (by simp [samplesW, K, budget]) fun i _ _ => by simp [samplesW]
  have hsamplesT :
      samplesW.map (fun s : BLSBankSample => (s.coin, (s.exponent : ZMod (P.G₀.order d)))) =
        samplesT := by simp [samplesW, samplesT, List.map_ofFn, Function.comp_def]
  rw [hzip, ProbOracleComp.runState, interpret_sumHandler_savedRawWordReplay,
    ← OracleComp.map_run_interpret (m := Id) (n := ProbComp)
      (IsMonadHom.mk' (fun _ => rfl) (fun _ _ => (pure_bind _ _).symm)),
    ProbComp.eval_pure, PMF.pure_bind]
  let caller : BLSBankCaller P.toPairingGroupFamily :=
    ⟨n, d, P.G₀.encode d (α • P.G₀.generator d), P.G₁.encode d (α • P.G₁.generator d),
      P.G₀.encode d (β • P.G₀.generator d), s, samplesW⟩
  let prog := savedRawWordReplay machine
    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
    c e keyC keyD (n, P.G₁.encode d (α • P.G₁.generator d), s)
  have hstep := P.toDecodablePairingGroupFamily.blsWordBankStep_eq_blsBankedReductionStep d
    (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) s n samplesW
    prog [] [] false 0 rfl
  simp only [List.drop_zero, hsamplesT] at hstep
  obtain ⟨wVal, wState, tTab, tAborted, tCount, hw, htRaw, h2, h3, h4⟩ := hstep
  have hfin := bglsBankWordFinish_eq P d (ψ d) ψEncoded (hψEncoded d)
    (α • P.G₀.generator d) (α • P.G₁.generator d) (β • P.G₀.generator d) s n budget samplesW
    (decWordForgery.decode wVal) wState tTab tAborted tCount h2 h3 h4
  simp only [hsamplesT] at hfin
  refine congrArg (fun z => PMF.pure (decide (z = (α * β) • P.G₀.generator d))) ?_
  rw [OracleComp.interpret_map, StateT.run_map]
  dsimp only [Functor.map, Id.run, Function.comp_def]
  rw [show (OracleComp.interpret (m := StateT BLSBankState Id)
      (blsBankWordStep P.toPairingGroupFamily caller) prog).run ⟨[], false, samplesW⟩ =
      (wVal, wState) from hw, htRaw]
  exact hfin

private theorem succProbability_wordDistinctGame_le_distinctGame
    (P : BiDecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (A : ℕ → List Bool → FunctionOracleComp Bool WordForgery)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ)
    (hkey : ∀ u : P.G₁.Carrier d, (P.G₁.encode d u).length ≤ keyC * (n + 1) ^ keyD)
    (hreplay : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type)
        (handler : (q : List Bool ⊕ List Bool) →
          StateT Store PMF (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier d) q)) s,
        ProbOracleComp.runWith handler
            (routeWordProgram ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ (A n pk)) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            (OracleComp.interpret handler
              (decWordForgery.decode <$>
                OracleComp.interpret
                  (fun req => wordQuery ⟨P.G₀.encode d, P.G₀.encode_injective d⟩ req.1 req.2)
                  (savedRawWordReplay machine
                    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                    c e keyC keyD (n, pk, coins)))).run s) :
    (Game.succProbability (wordDistinctGame P n d (A n)) : ℝ) ≤
      (Game.succProbability (distinctGame P.toPairingGroupFamily d
        (savedCoinBudget c e keyC keyD n)
        (savedCoinDistinctForger P d machine c e keyC keyD n)) : ℝ) + 1 / 2 ^ n := by
  simpa only [wordDistinctGame, distinctGame_eq, savedCoinDistinctForger, Function.comp_def,
    OracleComp.interpret_map, StateT.run_map, PMF.monad_bind_eq_bind, PMF.bind_map] using
    succProbability_wordAggGame_le_typed decWordForgery P.toDecodablePairingGroupFamily n d A
      machine c e keyC keyD hkey hreplay (fun _ f => decodeWordForgery P d f) WordForgery.ms
      Forgery.ms (fun _ _ => rfl)
      (fun pk f hs signed =>
        decide f.ms.Nodup && AggregateSignature.asigFresh pk f.pks f.ms signed &&
          f.pks.all (fun pk' => P.isElem₁ (d, pk')) &&
          (decide (f.pks.length = hs.length) && P.isElem₀ (d, f.sig) &&
            (P.pairEncoded (d, f.sig, P.G₁.encode d (P.G₁.generator d)) ==
              (List.zipWith (fun h pk' => P.pairEncoded (d, P.G₀.encode d h, pk')) hs f.pks).foldl
                (fun acc x => P.GT.add (d, acc, x)) (P.GT.encode d 0))))
      (fun pk f hs signed =>
        decide (f.pks.length ≤ savedCoinBudget c e keyC keyD n) && decide f.ms.Nodup &&
          AggregateSignature.asigFresh pk f.pks f.ms signed &&
          decide (verify (P.pair d) (P.G₁.generator d) f.pks hs f.sig))
      fun pk w hs signed hwLen hwin => by
        set forged := decWordForgery.decode w
        have ⟨hpre, hver⟩ := Bool.and_eq_true _ _ |>.mp hwin
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpre ⊢
        obtain ⟨⟨hnd, hfresh⟩, hall⟩ := hpre
        have hmapEnc : (decodeWordForgery P d forged).pks.map (P.G₁.encode d) = forged.pks := by
          simp only [decodeWordForgery, List.map_map]
          exact (List.map_congr_left fun pk' hmem => by
            simpa only [Function.comp_def, id_eq, List.all_eq_true.mp hall pk' hmem,
              ↓reduceIte] using (clean_encode₁ P d pk').symm).trans (List.map_id forged.pks)
        have hfreshT : AggregateSignature.asigFresh pk (decodeWordForgery P d forged).pks
            forged.ms signed = true := by
          rw [AggregateSignature.asigFresh_eq_true_iff] at hfresh ⊢
          obtain ⟨hlen, i, hi1, hi2, hpk_i, hm_i⟩ := hfresh
          refine ⟨by simpa [decodeWordForgery] using hlen, i,
            by simpa [decodeWordForgery] using hi1, hi2, P.G₁.encode_injective d ?_, hm_i⟩
          rw [← List.getElem_map (f := P.G₁.encode d), ← hpk_i]
          · simp only [hmapEnc]
          · simpa only [hmapEnc] using hi1
        rw [← hmapEnc, pairingEq_encode_iff] at hver
        exact ⟨⟨⟨by simpa [decodeWordForgery] using (decWordForgery_pks_length_le w).trans hwLen,
          hnd⟩, hfreshT⟩, hver.2⟩

/-- Fixed-machine concrete distinct-message BGLS bound for a saved-coin replay machine
`(machine, c, e, keyC, keyD)` at parameter `n`, in terms of the co-CDH success probability of
`bglsDistinctBankedCoCDHAdversary`. -/
theorem succProbability_wordDistinctGame_le_coCdh_raw
    (P : BiDecodablePairingGroupFamily) (description : ℕ → P.G₀.Desc)
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d), ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    (A : ℕ → List Bool → FunctionOracleComp Bool WordForgery)
    {k : ℕ} {Control : Type} (machine : MultiTapePTM k Bool Control Bool)
    (c e keyC keyD n : ℕ)
    (hkey : ∀ u : P.G₁.Carrier (description n),
      (P.G₁.encode (description n) u).length ≤ keyC * (n + 1) ^ keyD)
    (hreplay : ∀ pk, pk.length ≤ keyC * (n + 1) ^ keyD →
      ∀ (Store : Type)
        (handler : (q : List Bool ⊕ List Bool) →
          StateT Store PMF
            (ForgerSpec (List Bool) (List Bool) (List Bool) (P.G₀.Carrier (description n)) q)) s,
        ProbOracleComp.runWith handler
            (routeWordProgram
              ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩ (A n pk)) s =
          (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun coins =>
            (OracleComp.interpret handler
              (decWordForgery.decode <$>
                OracleComp.interpret
                  (fun req => wordQuery
                    ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩
                    req.1 req.2)
                  (savedRawWordReplay machine
                    (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
                    c e keyC keyD (n, pk, coins)))).run s) :
    let budget := savedCoinBudget c e keyC keyD n
    let adv := bglsDistinctBankedCoCDHAdversary P ψEncoded machine c e keyC keyD
    (Game.succProbability (wordDistinctGame P n (description n) (A n)) : ℝ) ≤
      3 * ((2 * (budget + budget + 1) : ℕ) : ℝ) *
        ((Game.succProbability
          (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
          ((budget + budget + budget : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n := by
  intro budget adv
  let d := description n
  let coin := ProbComp.eval (ProbComp.sampleDyadicCoin (budget + budget) 1)
  have hcoron := succProbability_distinctGame_le_of_expLaw P.toPairingGroupFamily d (ψ d)
    (hψ d) (N := budget) (savedCoinDistinctForger P d machine c e keyC keyD n)
    (callBounded_savedCoinDistinctForger P d machine c e keyC keyD n) coin
    (a := (dyadicSize (budget + budget) : ℝ))
    (by simp [coin, ProbComp.eval_sampleDyadicCoin_true_toReal,
      Nat.min_eq_right (dyadicSize_pos (budget + budget)), one_div])
    (by exact_mod_cast (lt_dyadicSize (budget + budget)).le)
    ((ProbComp.eval (P.G₀.sampleExp n d)).map (Nat.cast : ℕ → ZMod (P.G₀.order d)))
    (P.G₀.closeTo_uniform_sampleExp n d)
  rw [← coCdhGame_bglsDistinctBankedCoCDHAdversary_eq P description ψ ψEncoded hψEncoded
    machine c e keyC keyD n, NNReal.coe_div, NNReal.coe_one, NNReal.coe_pow, NNReal.coe_ofNat,
    mul_one_div] at hcoron
  have hdy : (dyadicSize (budget + budget) : ℝ) ≤ (2 * (budget + budget + 1) : ℕ) := by
    exact_mod_cast dyadicSize_le (budget + budget)
  calc (Game.succProbability (wordDistinctGame P n d (A n)) : ℝ)
      ≤ (Game.succProbability (distinctGame P.toPairingGroupFamily d budget
          (savedCoinDistinctForger P d machine c e keyC keyD n)) : ℝ) + 1 / 2 ^ n :=
        succProbability_wordDistinctGame_le_distinctGame P n d A machine c e keyC keyD
          hkey hreplay
    _ ≤ 2.72 * (dyadicSize (budget + budget) : ℝ) *
          ((Game.succProbability
            (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
            ((budget + budget + budget : ℕ) : ℝ) / 2 ^ n) + 1 / 2 ^ n :=
        add_le_add hcoron le_rfl
    _ ≤ _ := by
        gcongr
        norm_num

/-- Intermediate asymptotic step toward distinct-message BGLS aggregate unforgeability from co-CDH
without KOSK (unregistered step after [BonehGentryLynnShacham2003], Section 3.2, and
[BonehShoup2023], Section 15.5.2; **not** a registered cited endpoint theorem, tracking `#5293`
and `#5739`): over any `BiDecodablePairingGroupFamily` equipped with an efficiently computable
`ZMod q`-linear pairing homomorphism `ψ : G₁ →ₗ[ZMod q] G₀` satisfying `ψ g₁ = g₀`, if
`P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n))` holds for a deterministic group schedule
with polynomially bounded encoding lengths, then `WordDistinctEUFCMA P description` holds against
every uniform strict oracle-PPT word forger. Proved via the certified banked Coron co-CDH reduction
`bglsDistinctBankedCoCDHAdversary` (`isPPT_bglsDistinctBankedCoCDHAdversary`), exact `PMF` law
equality with `BGLS.bankedReduction`, and `BGLS.succProbability_distinctGame_le_of_expLaw`.

Scope relative to full cited BGLS distinct-message aggregate security:
1. **Deterministic description schedule:** fixes `PMF.pure (description n)` rather than a
   randomized group-generation setup.
2. **Explicit computable homomorphism `ψ`:** requires an efficiently computable word realization
   `ψEncoded` of `ψ : G₁ →ₗ[ZMod q] G₀` with `ψ g₁ = g₀` (specializing to `LinearMap.id` on
   symmetric Type-1 pairings). -/
theorem CoCDH.wordDistinctEufCma_bgls (P : BiDecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (ψ : (d : P.G₀.Desc) → P.G₁.Carrier d →ₗ[ZMod (P.G₀.order d)] P.G₀.Carrier d)
    (hψ : ∀ d, ψ d (P.G₁.generator d) = P.G₀.generator d)
    (ψEncoded : P.G₀.Desc × List Bool → List Bool)
    (hψEncoded : ∀ d (u : P.G₁.Carrier d),
      ψEncoded (d, P.G₁.encode d u) = P.G₀.encode d (ψ d u))
    (hψPoly : ComputableInPolyTime ψEncoded (encProd P.G₀.encDesc encBits) encBits)
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length) :
    WordDistinctEUFCMA P description := by
  obtain ⟨keyC, keyD, hkey⟩ := exists_keyLenBound_G₁ P.toPairingGroupFamily description hdescription
  refine Game.Indistinguishable.of_negligible_succProbability fun A hA => ?_
  obtain ⟨k, Control, _, machine, c, e, _, hreplay⟩ :=
    exists_savedRawWordReplay decWordForgery keyC keyD hA
  let adv := bglsDistinctBankedCoCDHAdversary P ψEncoded machine c e keyC keyD
  have hbreak : Negligible fun n =>
      Game.succProbability (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) :=
    hCoCDH adv (isPPT_bglsDistinctBankedCoCDHAdversary P hψPoly machine c e keyC keyD)
  let budget := savedCoinBudget c e keyC keyD
  let K (n : ℕ) := budget n + budget n + budget n
  have hbudget : PolynomiallyBounded budget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hle (n : ℕ) :
      (Game.succProbability (wordDistinctGame P n (description n) (A n)) : ℝ) ≤
        3 * ((2 * (budget n + budget n + 1) : ℕ) : ℝ) *
          ((Game.succProbability
            (P.G₀.coCdhGame P.G₁ (fun m => PMF.pure (description m)) adv n) : ℝ) +
            (K n : ℝ) / 2 ^ n) + 1 / 2 ^ n := by
    simpa only [K, budget] using
      succProbability_wordDistinctGame_le_coCdh_raw P description ψ hψ ψEncoded hψEncoded A
        machine c e keyC keyD n (hkey n) (fun pk hpk => hreplay n pk hpk _ _)
  negligible using hle

end Cslib.Crypto.BGLS
