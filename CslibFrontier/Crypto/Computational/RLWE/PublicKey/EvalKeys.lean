/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV
public import CslibFrontier.Crypto.Computational.RLWE.BGV
public import CslibFrontier.Crypto.Computational.RLWE.PublicKey
public import CslibFrontier.Init

import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Crypto.Computational.StatisticalIndistinguishability
import CslibFrontier.Foundations.Data.List.OfFnPositions
import CslibFrontier.Languages.Probabilistic.UniformNat.Residue
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Word-Level BFV/BGV Evaluation-Key Generation and Conditional IND-CPA

Extends `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` with uniform strict PPT
evaluation-key generation and conditional `Encryption.INDCPAOf` security steps with public
evaluation keys (background: [LyubashevskyPeikertRegev2010], [FanVercauteren2012],
[BrakerskiGentryVaikuntanathan2014]):

1. **Extended-key encryption** (`encryptWithEvalKey`, `encryptWithEvalKey_encProd`,
   `isPPTOn_encryptWithEvalKey`): extracts the public key `pk` from a framed `(evk, pk)` word and
   delegates to `Family.encrypt`, paired internally with a private conditional step deriving
   `Encryption.INDCPAOf` from key-generator indistinguishability and
   `Family.uniformPK_advantage_negligible`.
2. **BFV and BGV evaluation-key generation and conditional IND-CPA** (`bfvKeyGenWithRelin`,
   `isPPTOn_bfvKeyGenWithRelin`, `bfv_indCPAOf_withRelin_of_circularSecure`,
   `bgvKeyGenWithEvalKeys`, `isPPTOn_bgvKeyGenWithEvalKeys`,
   `bgv_indCPAOf_withEvalKeys_of_circularSecure`): samples relinearization keys (`s^2 → s`) and,
   for BGV, substitution keys (`τ_k(s) → s`, reusing `galoisAutomorphResidues`; Galois when
   `Nat.Coprime k d`) alongside the shared conditional public-key draw `Family.samplePKWord`,
   proving conditional `Encryption.INDCPAOf` steps directly from `RLWE.BFV.CircularSecure` /
   `RLWE.BGV.CircularSecure` and rank-1 two-sample `DecisionModuleLWEWith`.

## Scope

This module complements `CslibFrontier/Crypto/Computational/RLWE/PublicKey.lean` (single-key PKE
without evaluation keys), `CslibFrontier/Crypto/Computational/RLWE/BFV.lean` (fixed-message
secret-key one-time `relinEncodedEnsemble`), and `CslibFrontier/Crypto/Computational/RLWE/BGV.lean`
(fixed-message secret-key `evalKey_fixedMessage_of_circularSecure`). This module defines no
word-level decryptor or fresh-encryption decryption-failure bound; `bfvKeyGenWithRelin_map_pk_sk`
and `bgvKeyGenWithEvalKeys_map_pk_sk` identify the `(pk, sk)` marginals with `Family.keyGen`. BFV
and BGV circular security (`Cslib.Crypto.RLWE.BFV.CircularSecure`,
`Cslib.Crypto.RLWE.BGV.CircularSecure`) are kept strictly separate from rank-1 two-sample
`DecisionModuleLWEWith`; no new hardness assumption is introduced. Key-generation errors for `rlk`
and `autk` share the raw marginal law `F.pkErrorLaw` of the public key (scaled by `η = F.η κ` in
BGV), matching the existing `CircularSecure` definitions. Multi-level key chains and `IND-CPA^D`
security are outside scope.
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.PublicKey.encryptWithEvalKey` (interface lemma `encryptWithEvalKey_encProd`):
  encryption under a framed `(evk, pk)` word.
* `Cslib.Crypto.RLWE.PublicKey.bfvKeyGenWithRelin` (interface lemmas `eval_bfvKeyGenWithRelin`,
  `bfvKeyGenWithRelin_map_pk_sk`), `Cslib.Crypto.RLWE.PublicKey.bgvKeyGenWithEvalKeys` (interface
  lemmas `eval_bgvKeyGenWithEvalKeys`, `bgvKeyGenWithEvalKeys_map_pk_sk`): word-level BFV key
  generation with `rlk` and BGV key generation with `(rlk, autk)`.

## Main results

* `Cslib.Crypto.RLWE.PublicKey.isPPTOn_encryptWithEvalKey`: uniform strict PPT realizability of
  `encryptWithEvalKey`.
* `Cslib.Crypto.RLWE.PublicKey.isPPTOn_bfvKeyGenWithRelin`,
  `Cslib.Crypto.RLWE.PublicKey.bfv_indCPAOf_withRelin_of_circularSecure`: PPT realizability and
  conditional `IND-CPA` step for BFV with a public relinearization key.
* `Cslib.Crypto.RLWE.PublicKey.isPPTOn_bgvKeyGenWithEvalKeys`,
  `Cslib.Crypto.RLWE.PublicKey.bgv_indCPAOf_withEvalKeys_of_circularSecure`: PPT realizability and
  conditional `IND-CPA` step for BGV with public relinearization and substitution keys.

## References

Background references only.

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ACM Trans. Comput. Theory 6(3), 2014 (ITCS
  2012; IACR ePrint 2011/277).
-/

public section

namespace Cslib.Crypto.RLWE.PublicKey

open Cslib Cslib.Crypto Cslib.Negacyclic Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Generic `IND-CPA` with Auxiliary Public Evaluation Key -/

/-- Encrypt `msg` under a framed extended public key `epk = encProd encBits encBits (evk, pk)` by
extracting `pk` and running `F.encrypt`. -/
noncomputable def encryptWithEvalKey (F : Family) (κ : ℕ) (epk msg : List Bool) :
    ProbComp (List Bool) :=
  F.encrypt κ ((Decoder.pair Decoder.bits Decoder.bits).decode epk).2 msg

/-- Encrypting under a framed extended public key `encProd encBits encBits (evk, pk)` runs
`F.encrypt κ pk msg` directly. -/
theorem encryptWithEvalKey_encProd (F : Family) (κ : ℕ) (evk pk msg : List Bool) :
    encryptWithEvalKey F κ (encProd encBits encBits (evk, pk)) msg = F.encrypt κ pk msg := by
  simp only [encryptWithEvalKey, Decoder.decode_enc]

/-- `encryptWithEvalKey` is uniform strict PPT whenever `F.encrypt` is. -/
theorem isPPTOn_encryptWithEvalKey {F : Family} (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨κ, epk, msg⟩ => encryptWithEvalKey F κ epk msg) := by
  have hprep : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (p.1, ((Decoder.pair Decoder.bits Decoder.bits).decode p.2.1).2, p.2.2))
      (encKeyedInput encBits) (encKeyedInput encBits) := by
    realize_ppt
  exact (Family.isPPTOn_encrypt hd hq hη hU hE0 hE1).preprocess hprep

/-- Step deriving `Encryption.INDCPAOf` with public evaluation keys assuming key-generator
indistinguishability: if the extended public key `(evk, pk)` of `extKeyGen` is computationally
indistinguishable from an independent ideal evaluation key paired with a uniform one-sample public
key, and the ideal evaluation key is statistically indistinguishable from a uniform strict PPT
sampler `sampleIdealEvk`, then `(extKeyGen, encryptWithEvalKey F)` satisfies `Encryption.INDCPAOf`
under rank-1 two-sample `DecisionModuleLWEWith`. -/
private theorem indCPAOf_withEvalKey_of_keyIndistinguishable {F : Family}
    (extKeyGen : ℕ → ProbComp (List Bool × List Bool))
    (idealEvk : ℕ → PMF (List Bool)) (sampleIdealEvk : ℕ → ProbComp (List Bool))
    (hsample_ppt : IsPPTOn encUnary encBits sampleIdealEvk)
    (hsample_stat : StatisticallyIndistinguishable (fun κ => ProbComp.eval (sampleIdealEvk κ))
      idealEvk)
    (hkey_ind : ComputationallyIndistinguishable
      (fun κ => (ProbComp.eval (extKeyGen κ)).map Prod.fst)
      (fun κ => (idealEvk κ).bind fun evk =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
          encProd encBits encBits (evk, pk)))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat) (hη : ComputableInPolyTime F.η encUnary encNat)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encBits extKeyGen (encryptWithEvalKey F) := by
  let samplePair (κ : ℕ) : PMF (List Bool) :=
    (ProbComp.eval (sampleIdealEvk κ)).bind fun evk =>
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
        encProd encBits encBits (evk, pk)
  have hstat_pair : StatisticallyIndistinguishable samplePair (fun κ => (idealEvk κ).bind fun evk =>
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
        encProd encBits encBits (evk, pk)) := by
    obtain ⟨ε, hε, hclose⟩ := hsample_stat
    exact ⟨ε, hε, fun κ => (hclose κ).bind_left _⟩
  have hcomb := hkey_ind.trans hstat_pair.computationallyIndistinguishable.symm
  intro adversary hadversary
  let folded : Encryption.AdversaryOf (List Bool) :=
    { choose := fun κ pk => do
        let evk ← sampleIdealEvk κ
        adversary.choose κ (encProd encBits encBits (evk, pk))
      guess := adversary.guess }
  have hfolded : folded.IsPPT encBits := by
    refine ⟨?_, hadversary.guess⟩
    have hc : IsPPTOn (encProd encUnary encBits) (Encryption.encChoiceOut encBits)
        (fun p => folded.choose p.1 p.2) := by
      have hsub := hadversary.choose.on
      realize_ppt [folded]
    exact hc
  have hgame (bit : Bool) (κ : ℕ) :
      Encryption.publicKeyGame (samplePair κ) (encryptWithEvalKey F) adversary bit κ =
        Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt folded bit κ := by
    simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, samplePair, folded,
      encryptWithEvalKey, pmf_norm, Decoder.decode_enc, ↓reduceIte]
    pmf_swap
  have h₁ := hcomb _ (Encryption.isPPT_keyDistinguisher
    (isPPTOn_encryptWithEvalKey hd hq hη hU hE0 hE1) hadversary)
  have h₂ := F.uniformPK_advantage_negligible hd hq hη hcop henc folded hfolded
  have hle : ∀ κ, Game.advantage
        (ProbComp.eval (Encryption.game extKeyGen (encryptWithEvalKey F) adversary false κ))
        (ProbComp.eval (Encryption.game extKeyGen (encryptWithEvalKey F) adversary true κ)) ≤
      2 * Game.advantage
        (distinguishingGame ((ProbComp.eval (extKeyGen κ)).map Prod.fst)
          (Encryption.keyDistinguisher (encryptWithEvalKey F) adversary κ))
        (distinguishingGame (samplePair κ)
          (Encryption.keyDistinguisher (encryptWithEvalKey F) adversary κ)) +
      Game.advantage
        (Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt folded false κ)
        (Encryption.publicKeyGame (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ)
          F.encrypt folded true κ) := fun κ => by
    rw [Encryption.eval_game_eq_publicKeyGame, Encryption.eval_game_eq_publicKeyGame,
      ← hgame false κ, ← hgame true κ]
    exact Encryption.advantage_publicKeyGame_le _ _ _ _ κ
  negligible using hle

/-! ### 2. Shared Key-Switching Key Samplers and BFV/BGV `IND-CPA` -/

private def formatUniformKSK (d q ℓ : ℕ) (raw : List ℕ) : List Bool :=
  encList encBits ((List.range ℓ).map fun j =>
    ctWord d q ((raw.drop (2 * j * d)).take d) ((raw.drop ((2 * j + 1) * d)).take d))

private def formatKSK (d q η b ℓ : ℕ) (sRes payloadRes rawA : List ℕ)
    (eList : List (List ℕ)) : List Bool :=
  encList encBits ((List.range ℓ).map fun j =>
    let a := padResidues d q ((rawA.drop (j * d)).take d)
    let body := addResidues q (mulAddRes d q η a sRes (eList.getD j []))
      (scaleResidues q (powMod q 2 (j * b)) (padResidues d q payloadRes))
    ctWord d q a body)

private noncomputable def sampleUniformKSK (κ d q ℓ : ℕ) : ProbComp (List Bool) := do
  let raw ← OracleComp.replicate (2 * ℓ * d) (ProbComp.sampleModNat (κ + 2 * ℓ * d + q.size) q)
  return formatUniformKSK d q ℓ raw

private noncomputable def sampleKSK (κ d q η b ℓ : ℕ) (sampleE : ProbComp (List ℕ))
    (sRes payloadRes : List ℕ) : ProbComp (List Bool) := do
  let rawA ← OracleComp.replicate (ℓ * d) (ProbComp.sampleModNat (κ + ℓ * d + q.size) q)
  let eList ← OracleComp.replicate ℓ sampleE
  return formatKSK d q η b ℓ sRes payloadRes rawA eList

private def flatToPolysEquiv (ℓ d q : ℕ) :
    (Fin (ℓ * d) → ZMod q) ≃ (Fin ℓ → Negacyclic (ZMod q) d) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
    ((Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl _) Negacyclic.coeffsEquiv.symm))

private def flatToPairsEquiv (ℓ d q : ℕ) :
    (Fin (2 * ℓ * d) → ZMod q) ≃ (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d) :=
  (Equiv.arrowCongr (Fin.castOrderIso (by ring)).toEquiv (Equiv.refl _)).trans
    ((flatToPolysEquiv (ℓ * 2) d q).trans
      ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl _)).trans
        ((Equiv.curry _ _ _).trans
          (Equiv.arrowCongr (Equiv.refl _) (piFinTwoEquiv fun _ => Negacyclic (ZMod q) d)))))

private theorem closeTo_sampleUniformKSK (κ d q ℓ : ℕ) [NeZero q] :
    CloseTo (ProbComp.eval (sampleUniformKSK κ d q ℓ))
      ((uniformKSK d q ℓ).map encodeKSK) (1 / 2 ^ κ) := by
  have h1 := ((ProbComp.closeTo_replicate_sampleModNat_add_size (2 * ℓ * d) κ q).symm).map
    (formatUniformKSK d q ℓ)
  convert h1 using 1
  · simp [sampleUniformKSK, pmf_norm]
  · unfold uniformKSK
    simp only [PMF.map_comp, Function.comp_def]
    symm
    relabel_uniform (flatToPairsEquiv ℓ d q)
    unfold formatUniformKSK encodeKSK
    congr 1
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hjℓ : j < ℓ := by simpa using hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [Cslib.ForMathlib.List.drop_take_ofFn _ (by nlinarith [Nat.succ_le_of_lt hjℓ]),
      Cslib.ForMathlib.List.drop_take_ofFn _ (by nlinarith [Nat.succ_le_of_lt hjℓ]), ← ctWord_eq]
    congr 1
    · refine congrArg List.ofFn (funext fun i => congrArg ZMod.val (congrArg _ (Fin.ext ?_)))
      simp [Nat.add_comm, Nat.mul_comm]
    · refine congrArg List.ofFn (funext fun i => congrArg ZMod.val (congrArg _ (Fin.ext ?_)))
      simp only [show (2 * j + 1) * d + i.val = i.val + d * (1 + 2 * j) by ring]
      simp

private theorem formatKSK_eq_encodeKSK_list {d q : ℕ} [NeZero q] (η b ℓ : ℕ)
    (s payload rawA : List ℕ) (eList : List (List ℕ)) :
    formatKSK d q η b ℓ s payload rawA eList =
      encodeKSK (d := d) (q := q) (ℓ := ℓ) ⟨fun j =>
        let a := decodePolyResidues d q ((rawA.drop (j.val * d)).take d)
        ⟨a, a * decodePolyResidues d q s + (2 ^ (j.val * b) : ZMod q) •
          decodePolyResidues d q payload +
          (η : ZMod q) • decodePolyResidues d q (eList.getD j.val [])⟩⟩ := by
  unfold formatKSK encodeKSK
  congr 1
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, padResidues_eq_polyResidues,
    mulAddRes_eq, scaleResidues_polyResidues, powMod_of_ne_zero (NeZero.ne q), ZMod.natCast_mod,
    addResidues_polyResidues, ← ctWord_eq]
  refine congrArg (ctWord d q _) (congrArg polyResidues (funext fun i => ?_))
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coeffs_add, coeffs_smul, Nat.cast_pow,
    Nat.cast_ofNat]
  ring

private theorem formatKSK_eq_encodeKSK {d q : ℕ} [NeZero q] (η b ℓ : ℕ) (s payload : List ℕ)
    (v : Fin (ℓ * d) → ZMod q) (eList : List (List ℕ)) :
    formatKSK d q η b ℓ s payload (List.ofFn fun i => (v i).val) eList =
      encodeKSK (d := d) (q := q) (ℓ := ℓ) ⟨fun j =>
        let a := flatToPolysEquiv ℓ d q v j
        ⟨a, a * decodePolyResidues d q s + (2 ^ (j.val * b) : ZMod q) •
          decodePolyResidues d q payload +
          (eList.map fun x => (η : ZMod q) • decodePolyResidues d q x).getD j.val 0⟩⟩ := by
  rw [formatKSK_eq_encodeKSK_list]
  refine congrArg encodeKSK (congrArg KeySwitchKey.mk (funext fun j => ?_))
  have hsl : decodePolyResidues d q
      (((List.ofFn fun i => (v i).val).drop (j.val * d)).take d) =
      flatToPolysEquiv ℓ d q v j := by
    rw [Cslib.ForMathlib.List.drop_take_ofFn _ (by nlinarith [j.isLt])]
    ext i
    simp only [decodePolyResidues, coeffs_ofCoeffs, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.getD_some, ZMod.natCast_zmod_val,
      flatToPolysEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, Equiv.curry_apply]
    exact congrArg v (Fin.ext (by simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]))
  have he : (η : ZMod q) • decodePolyResidues d q (eList.getD j.val []) =
      (eList.map fun x => (η : ZMod q) • decodePolyResidues d q x).getD j.val 0 := by
    cases h : eList[j.val]? <;> simp [List.getD_eq_getElem?_getD, h, decodePolyResidues_nil]
  dsimp only
  rw [hsl, he]

private theorem closeTo_sampleKSK (κ d q η b ℓ : ℕ) [NeZero q] (sampleE : ProbComp (List ℕ))
    (s payload : List ℕ) :
    CloseTo (ProbComp.eval (sampleKSK κ d q η b ℓ sampleE s payload))
      ((kskLaw ℓ b (((ProbComp.eval sampleE).map (decodePolyResidues d q)).map
          ((η : ZMod q) • ·))
        (decodePolyResidues d q s) (decodePolyResidues d q payload)).map encodeKSK)
      (1 / 2 ^ κ) := by
  let sc : List ℕ → Negacyclic (ZMod q) d := fun x => (η : ZMod q) • decodePolyResidues d q x
  let eLaw := ((ProbComp.eval sampleE).map (decodePolyResidues d q)).map ((η : ZMod q) • ·)
  let sP := decodePolyResidues d q s
  let pP := decodePolyResidues d q payload
  let body (j : Fin ℓ) (a e : Negacyclic (ZMod q) d) := a * sP + (2 ^ (j.val * b) : ZMod q) • pP + e
  let mk (aP eP : Fin ℓ → Negacyclic (ZMod q) d) :=
    encodeKSK (d := d) (q := q) (ℓ := ℓ) ⟨fun j => ⟨aP j, body j (aP j) (eP j)⟩⟩
  have hrep : (ProbComp.eval (OracleComp.replicate ℓ sampleE)).map (List.map sc) =
      (PMF.pi fun _ : Fin ℓ => eLaw).map List.ofFn := by
    rw [← ProbComp.eval_map, ← OracleComp.replicate_map, ProbComp.eval_replicate, ProbComp.eval_map]
    simp only [eLaw, sc, PMF.map_comp, Function.comp_def]
  convert ((ProbComp.closeTo_replicate_sampleModNat_add_size (ℓ * d) κ q).symm).bind_left
    (fun rawA => (ProbComp.eval (OracleComp.replicate ℓ sampleE)).map
      (formatKSK d q η b ℓ s payload rawA)) using 1
  · simp [sampleKSK, pmf_norm]
  · simp only [PMF.bind_map, Function.comp_def]
    have hinner (v : Fin (ℓ * d) → ZMod q) :
        (ProbComp.eval (OracleComp.replicate ℓ sampleE)).map
          (formatKSK d q η b ℓ s payload (List.ofFn fun i => (v i).val)) =
          (PMF.pi fun _ : Fin ℓ => eLaw).map (mk (flatToPolysEquiv ℓ d q v)) := by
      rw [show formatKSK d q η b ℓ s payload (List.ofFn fun i => (v i).val) =
          (fun l : List (Negacyclic (ZMod q) d) =>
            mk (flatToPolysEquiv ℓ d q v) fun j => l.getD j.val 0) ∘ List.map sc from
          funext (formatKSK_eq_encodeKSK η b ℓ s payload v), ← PMF.map_comp, hrep, PMF.map_comp]
      simp [Function.comp_def, List.getD_eq_getElem?_getD]
    simp_rw [hinner]
    trans (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d)).bind fun aP =>
      (PMF.pi fun _ : Fin ℓ => eLaw).map (mk aP)
    · rw [kskLaw, PMF.map_comp, ← Cslib.Probability.PMF.pi_uniformOfFintype]
      have hpi := Cslib.Probability.PMF.pi_bind (fun _ : Fin ℓ =>
        PMF.uniformOfFintype (Negacyclic (ZMod q) d)) (fun j a => eLaw.map fun e => (a, body j a e))
      exact (congrArg (PMF.map _) hpi).trans (by
        simp only [Cslib.Probability.PMF.pi_map, PMF.map_bind, PMF.map_comp, Function.comp_def, mk])
    · rw [← Cslib.Probability.PMF.uniformOfFintype_map_equiv (flatToPolysEquiv ℓ d q), PMF.bind_map]
      rfl

private theorem negacyclicMulResidues_sq {d q : ℕ} [NeZero q] (s : List ℕ) :
    decodePolyResidues d q (negacyclicMulResidues d q (padResidues d q s) (padResidues d q s)) =
      (decodePolyResidues d q s) ^ 2 := by
  rw [padResidues_eq_polyResidues]
  change decodePolyResidues d q (negacyclicMulResidues d q
    (List.ofFn fun i => ((decodePolyResidues d q s).coeffs i).val)
    (List.ofFn fun i => ((decodePolyResidues d q s).coeffs i).val)) = _
  rw [negacyclicMulResidues_ofFn (NeZero.pos q)]
  exact Negacyclic.ext (funext fun i => by simp [decodePolyResidues, sq, coeffs_mul])

private theorem isPPTOn_sampleUniformKSK {d q ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime d encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) :
    IsPPTOn encUnary encBits (fun κ => sampleUniformKSK κ (d κ) (q κ) (ℓ κ)) := by
  have hs : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + 2 * ℓ κ * d κ + (q κ).size) (q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  realize_ppt [sampleUniformKSK, formatUniformKSK, ctWord]

/-- BFV key generation returning `(encProd encBits encBits (rlk, pk), sk)` with unscaled
relinearization key `rlk` (`s^2 → s`) and public key `pk` (`η = 1`). -/
noncomputable def bfvKeyGenWithRelin (F : Family) (b ℓ : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let s ← F.sampleS κ
  let sPad := padResidues (F.d κ) (F.q κ) s
  let sSq := negacyclicMulResidues (F.d κ) (F.q κ) sPad sPad
  let rlk ← sampleKSK κ (F.d κ) (F.q κ) 1 (b κ) (ℓ κ) (F.sampleEPk κ) s sSq
  let pk ← Family.samplePKWord { F with η := fun _ => 1 } κ s
  return (encProd encBits encBits (rlk, pk), encList encNat s)

private theorem computableInPolyTime_formatKSK {α : Type} {enc : α ↪ List Bool}
    {d q η b ℓ : α → ℕ} {s payload rawA : α → List ℕ} {eList : α → List (List ℕ)}
    (hd : ComputableInPolyTime d enc encUnary) (hq : ComputableInPolyTime q enc encNat)
    (hη : ComputableInPolyTime η enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hs : ComputableInPolyTime s enc (encList encNat))
    (hp : ComputableInPolyTime payload enc (encList encNat))
    (hr : ComputableInPolyTime rawA enc (encList encNat))
    (he : ComputableInPolyTime eList enc (encList (encList encNat))) :
    ComputableInPolyTime
      (fun x => formatKSK (d x) (q x) (η x) (b x) (ℓ x) (s x) (payload x) (rawA x) (eList x))
      enc encBits := by
  have hpow : ∀ {β : Type} {eβ : β ↪ List Bool} {M e : β → ℕ},
      ComputableInPolyTime M eβ encNat → ComputableInPolyTime e eβ encNat →
      ComputableInPolyTime (fun x => powMod (M x) 2 (e x)) eβ encNat :=
    fun hM he => computableInPolyTime_powMod hM (ComputableInPolyTime.const 2) he
  realize_ppt [formatKSK, ctWord, mulAddRes]

private theorem isPPTOn_sampleKSK {F : Family} {b ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk)
    {s payload : ℕ × List ℕ → List ℕ}
    (hs : ComputableInPolyTime s (encProd encUnary (encList encNat)) (encList encNat))
    (hp : ComputableInPolyTime payload (encProd encUnary (encList encNat)) (encList encNat)) :
    IsPPTOn (encProd encUnary (encList encNat)) encBits (fun p =>
      sampleKSK p.1 (F.d p.1) (F.q p.1) (F.η p.1) (b p.1) (ℓ p.1) (F.sampleEPk p.1)
        (s p) (payload p)) := by
  have hs1 : IsPPTOn encUnary encNat
      (fun κ => ProbComp.sampleModNat (κ + ℓ κ * F.d κ + (F.q κ).size) (F.q κ)) :=
    isPPTOn_sampleModNat (by realize_ppt) hq
  have hfk := @computableInPolyTime_formatKSK
  realize_ppt [sampleKSK]

/-- Joint `(epk, sk)` semantics of `bfvKeyGenWithRelin`: samples `s`, an unscaled relinearization
key `rlk` for `s * s` under `s` (encoded via `encodeKSK`), and a fresh `η = 1` public key
`encodeCiphertext (keyGenDet 1 sP aP eP)`, returning the framed pair `(rlk, pk)` together with
`encList encNat s`. -/
theorem eval_bfvKeyGenWithRelin (F : Family) (b ℓ : ℕ → ℕ) (κ : ℕ) :
    let d := F.d κ
    let q := F.q κ
    ProbComp.eval (bfvKeyGenWithRelin F b ℓ κ) = do
      let s ← ProbComp.eval (F.sampleS κ)
      let sP := decodePolyResidues d q s
      let rawA ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eRlk ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let rlk := encodeKSK (d := d) (q := q) (ℓ := ℓ κ) ⟨fun j =>
        let aj := decodePolyResidues d q ((rawA.drop (j.val * d)).take d)
        let ej := decodePolyResidues d q (eRlk.getD j.val [])
        ⟨aj, aj * sP + (2 ^ (j.val * b κ) : ZMod q) • (sP * sP) + ej⟩⟩
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let e ← ProbComp.eval (F.sampleEPk κ)
      let pk := encodeCiphertext (keyGenDet 1 sP (decodePolyResidues d q aL)
        (decodePolyResidues d q e))
      return (encProd encBits encBits (rlk, pk), encList encNat s) := by
  unfold bfvKeyGenWithRelin sampleKSK
  simp only [pmf_norm, Family.eval_samplePKWord]
  refine congrArg _ (funext fun s => congrArg _ (funext fun rawA =>
    congrArg _ (funext fun eRlk => congrArg _ (funext fun aL => congrArg _ (funext fun e => ?_)))))
  rw [formatKSK_eq_encodeKSK_list, negacyclicMulResidues_sq]
  simp only [Nat.cast_one, one_smul, sq]

/-- Extracting `(pk, sk)` from `bfvKeyGenWithRelin` yields the exact joint law of `F.keyGen κ`
whenever `F.η κ = 1`. -/
theorem bfvKeyGenWithRelin_map_pk_sk (F : Family) (b ℓ : ℕ → ℕ) (κ : ℕ) (hη1 : F.η κ = 1) :
    (ProbComp.eval (bfvKeyGenWithRelin F b ℓ κ)).map
      (fun p => (((Decoder.pair Decoder.bits Decoder.bits).decode p.1).2, p.2)) =
      ProbComp.eval (F.keyGen κ) := by
  unfold bfvKeyGenWithRelin
  rw [F.eval_keyGen κ, hη1]
  simp only [pmf_norm, PMF.map, Decoder.decode_enc, PMF.bind_const, Family.eval_samplePKWord]
  pmf_swap

/-- `bfvKeyGenWithRelin` is uniform strict PPT for unary `d, ℓ`, binary `q, b`, and PPT
`sampleS`, `sampleEPk`. -/
theorem isPPTOn_bfvKeyGenWithRelin {F : Family} {b ℓ : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (bfvKeyGenWithRelin F b ℓ) := by
  have hrlk := isPPTOn_sampleKSK (F := { F with η := fun _ => 1 }) hd hq
    (ComputableInPolyTime.const 1) hb hℓ hEPk (s := Prod.snd)
    (payload := fun p => negacyclicMulResidues (F.d p.1) (F.q p.1)
      (padResidues (F.d p.1) (F.q p.1) p.2) (padResidues (F.d p.1) (F.q p.1) p.2))
    (by realize_ppt) (by realize_ppt)
  have hpk := Family.isPPTOn_samplePKWord (F := { F with η := fun _ => 1 }) hd hq
    (ComputableInPolyTime.const 1) hEPk
  realize_ppt [bfvKeyGenWithRelin]

/-- Conditional step deriving BFV `IND-CPA` with a public relinearization key (`F.η κ = 1`):
follows from `RLWE.BFV.CircularSecure` and rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem bfv_indCPAOf_withRelin_of_circularSecure {F : Family} {b ℓ : ℕ → ℕ}
    (hη1 : ∀ κ, F.η κ = 1)
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcirc : BFV.CircularSecure F.d F.q b ℓ F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encBits (bfvKeyGenWithRelin F b ℓ) (encryptWithEvalKey F) := by
  have hη : ComputableInPolyTime F.η encUnary encNat :=
    (ComputableInPolyTime.const 1).of_enc_eq fun κ => congrArg encNat (hη1 κ)
  have hstat_evk : StatisticallyIndistinguishable
      (fun κ => ProbComp.eval (sampleUniformKSK κ (F.d κ) (F.q κ) (ℓ κ)))
      (fun κ => (uniformKSK (F.d κ) (F.q κ) (ℓ κ)).map encodeKSK) :=
    ⟨fun κ => 1 / 2 ^ κ, negligible_one_div_two_pow, fun κ => by
      simpa using closeTo_sampleUniformKSK κ (F.d κ) (F.q κ) (ℓ κ)⟩
  have hstat_real : StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (bfvKeyGenWithRelin F b ℓ κ)).map Prod.fst)
      (BFV.circularRealEnsemble F.d F.q b ℓ F.secretLaw F.pkErrorLaw) := by
    refine ⟨fun κ => 1 / 2 ^ κ + 1 / 2 ^ κ, by
      have := negligible_one_div_two_pow
      negligible, fun κ => ?_⟩
    unfold bfvKeyGenWithRelin BFV.circularRealEnsemble Family.secretLaw Family.pkErrorLaw
      Family.rankOneLaw
    simp only [pmf_norm, Function.comp_def]
    refine (CloseTo.bind_right (ε := 1 / 2 ^ κ + 1 / 2 ^ κ) _ fun s _ => ?_).mono
      (by push_cast; simp)
    have hrlk := closeTo_sampleKSK κ (F.d κ) (F.q κ) 1 (b κ) (ℓ κ) (F.sampleEPk κ) s
      (negacyclicMulResidues (F.d κ) (F.q κ) (padResidues (F.d κ) (F.q κ) s)
        (padResidues (F.d κ) (F.q κ) s))
    rw [negacyclicMulResidues_sq, Nat.cast_one, show ((1 : ZMod (F.q κ)) • ·) = id from
      funext (one_smul _), PMF.map_id] at hrlk
    have hmid := hrlk.bind fun rlk _ =>
      (Family.closeTo_samplePKWord (F := { F with η := fun _ => 1 }) κ s).map
        fun pk => encProd encBits encBits (rlk, pk)
    convert hmid using 1
    · simp [pmf_norm, PMF.map]
    · simp only [Family.idealPKWord, keyGenDet, PMF.bind_map, PMF.map_bind, PMF.map_comp,
        Function.comp_def]
      refine congrArg _ (funext fun rlk => ?_)
      relabel_uniform (matPolyEquiv (F.d κ) (F.q κ)).symm
      refine congrArg _ (funext fun e => congrArg PMF.pure ?_)
      rw [BFV.encodeRelinAndSample]
      refine congrArg (encProd encBits encBits) (Prod.ext rfl ?_)
      rw [encodeCiphertext]
      refine congrArg ModuleLWE.encodeSample (Prod.ext rfl (funext fun i => ?_))
      rw [Fin.eq_zero i]
      dsimp only
      rw [show ∀ A, ModuleLWE.sample A
          (fun _ => (decodePolyResidues (F.d κ) (F.q κ) s).coeffs)
          (fun _ => (decodePolyResidues (F.d κ) (F.q κ) e).coeffs) 0 =
        (ofCoeffs (ModuleLWE.sample A _ _ 0)).coeffs from fun _ => rfl, ofCoeffs_sample_one]
      simp only [Nat.cast_one, one_smul]
      rfl
  have hideal : BFV.circularIdealEnsemble F.d F.q ℓ =
      (fun κ => ((uniformKSK (F.d κ) (F.q κ) (ℓ κ)).map encodeKSK).bind fun evk =>
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) F.d F.q κ).map fun pk =>
          encProd encBits encBits (evk, pk)) := funext fun κ => by
    simp [BFV.circularIdealEnsemble, BFV.encodeRelinAndSample, ModuleLWE.uniformEnsemble,
      PMF.map, pmf_norm]
  exact indCPAOf_withEvalKey_of_keyIndistinguishable (bfvKeyGenWithRelin F b ℓ) _ _
    (isPPTOn_sampleUniformKSK hd hq hℓ) hstat_evk
    (hstat_real.computationallyIndistinguishable.trans (hideal ▸ hcirc))
    hd hq hη hU hE0 hE1 (fun κ => (hη1 κ).symm ▸ Nat.coprime_one_left _) henc

/-- BGV key generation returning `(encProd (encProd encBits encBits) encBits ((rlk, autk), pk), sk)`
with `η`-scaled relinearization key `rlk` (`s^2 → s`), substitution key `autk` (`τ_k(s) → s`), and
public key `pk`. The algorithm is total in `k`; its ring-substitution equation
(`eval_bgvKeyGenWithEvalKeys`) requires `Odd (k κ)`, and `τ_k` is invertible when
`Nat.Coprime (k κ) (F.d κ)`. -/
noncomputable def bgvKeyGenWithEvalKeys (F : Family) (b ℓ k : ℕ → ℕ) (κ : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let s ← F.sampleS κ
  let sPad := padResidues (F.d κ) (F.q κ) s
  let sSq := negacyclicMulResidues (F.d κ) (F.q κ) sPad sPad
  let sAut := galoisAutomorphResidues (F.d κ) (F.q κ) (k κ) sPad
  let rlk ← sampleKSK κ (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (F.sampleEPk κ) s sSq
  let autk ← sampleKSK κ (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (F.sampleEPk κ) s sAut
  let pk ← F.samplePKWord κ s
  return (encProd (encProd encBits encBits) encBits ((rlk, autk), pk), encList encNat s)

/-- Joint `(epk, sk)` semantics of `bgvKeyGenWithEvalKeys`: samples `s`, an `η`-scaled
relinearization key `rlk` for `s * s`, an `η`-scaled substitution key `autk` for
`galoisAutomorph (k κ) hk_odd s`, and a fresh public key `encodeCiphertext (keyGenDet η sP aP eP)`,
returning the framed pair `((rlk, autk), pk)` together with `encList encNat s`. -/
theorem eval_bgvKeyGenWithEvalKeys (F : Family) (b ℓ k : ℕ → ℕ) (κ : ℕ) (hk_odd : Odd (k κ)) :
    let d := F.d κ
    let q := F.q κ
    let η := F.η κ
    ProbComp.eval (bgvKeyGenWithEvalKeys F b ℓ k κ) = do
      let s ← ProbComp.eval (F.sampleS κ)
      let sP := decodePolyResidues d q s
      let rawA1 ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eRlk ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let rlk := encodeKSK (d := d) (q := q) (ℓ := ℓ κ) ⟨fun j =>
        let aj := decodePolyResidues d q ((rawA1.drop (j.val * d)).take d)
        let ej := decodePolyResidues d q (eRlk.getD j.val [])
        ⟨aj, aj * sP + (2 ^ (j.val * b κ) : ZMod q) • (sP * sP) + (η : ZMod q) • ej⟩⟩
      let rawA2 ← ProbComp.eval (OracleComp.replicate (ℓ κ * d)
        (ProbComp.sampleModNat (κ + ℓ κ * d + q.size) q))
      let eAut ← ProbComp.eval (OracleComp.replicate (ℓ κ) (F.sampleEPk κ))
      let autk := encodeKSK (d := d) (q := q) (ℓ := ℓ κ) ⟨fun j =>
        let aj := decodePolyResidues d q ((rawA2.drop (j.val * d)).take d)
        let ej := decodePolyResidues d q (eAut.getD j.val [])
        ⟨aj, aj * sP + (2 ^ (j.val * b κ) : ZMod q) • galoisAutomorph (k κ) hk_odd sP +
          (η : ZMod q) • ej⟩⟩
      let aL ← ProbComp.eval (OracleComp.replicate d
        (ProbComp.sampleModNat (κ + d + q.size) q))
      let e ← ProbComp.eval (F.sampleEPk κ)
      let pk := encodeCiphertext (keyGenDet η sP (decodePolyResidues d q aL)
        (decodePolyResidues d q e))
      return (encProd (encProd encBits encBits) encBits ((rlk, autk), pk), encList encNat s) := by
  unfold bgvKeyGenWithEvalKeys sampleKSK
  simp only [pmf_norm, Family.eval_samplePKWord]
  refine congrArg _ (funext fun s => congrArg _ (funext fun rawA1 =>
    congrArg _ (funext fun eRlk => congrArg _ (funext fun rawA2 =>
      congrArg _ (funext fun eAut => congrArg _ (funext fun aL =>
        congrArg _ (funext fun e => ?_)))))))
  rw [formatKSK_eq_encodeKSK_list, formatKSK_eq_encodeKSK_list, negacyclicMulResidues_sq]
  simp only [padResidues_eq_polyResidues, galoisAutomorphResidues_polyResidues (k κ) hk_odd,
    decodePolyResidues_polyResidues, sq]

/-- Extracting `(pk, sk)` from `bgvKeyGenWithEvalKeys` yields the exact joint law of
`F.keyGen κ`. -/
theorem bgvKeyGenWithEvalKeys_map_pk_sk (F : Family) (b ℓ k : ℕ → ℕ) (κ : ℕ) :
    (ProbComp.eval (bgvKeyGenWithEvalKeys F b ℓ k κ)).map
      (fun p => (((Decoder.pair Decoder.bits Decoder.bits).decode p.1).2, p.2)) =
      ProbComp.eval (F.keyGen κ) := by
  have hdec (u v w : List Bool) :
      ((Decoder.pair Decoder.bits Decoder.bits).decode
        (encProd (encProd encBits encBits) encBits ((u, v), w))).2 = w := by
    change ((Decoder.pair Decoder.bits Decoder.bits).decode
      (encProd encBits encBits (encProd encBits encBits (u, v), w))).2 = w
    simp only [Decoder.decode_enc]
  unfold bgvKeyGenWithEvalKeys
  rw [F.eval_keyGen κ]
  simp only [pmf_norm, PMF.map, hdec, PMF.bind_const, Family.eval_samplePKWord]
  pmf_swap

/-- `bgvKeyGenWithEvalKeys` is uniform strict PPT for unary `d, ℓ, k`, binary `q, η, b`, and PPT
`sampleS`, `sampleEPk`. -/
theorem isPPTOn_bgvKeyGenWithEvalKeys {F : Family} {b ℓ k : ℕ → ℕ}
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hb : ComputableInPolyTime b encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hS : IsPPTOn encUnary (encList encNat) F.sampleS)
    (hEPk : IsPPTOn encUnary (encList encNat) F.sampleEPk) :
    IsPPTOn encUnary (encProd encBits encBits) (bgvKeyGenWithEvalKeys F b ℓ k) := by
  have hrlk := isPPTOn_sampleKSK (F := F) hd hq hη hb hℓ hEPk (s := Prod.snd)
    (payload := fun p => negacyclicMulResidues (F.d p.1) (F.q p.1)
      (padResidues (F.d p.1) (F.q p.1) p.2) (padResidues (F.d p.1) (F.q p.1) p.2))
    (by realize_ppt) (by realize_ppt)
  have haut := isPPTOn_sampleKSK (F := F) hd hq hη hb hℓ hEPk (s := Prod.snd)
    (payload := fun p => galoisAutomorphResidues (F.d p.1) (F.q p.1) (k p.1)
      (padResidues (F.d p.1) (F.q p.1) p.2))
    (by realize_ppt) (by realize_ppt)
  have hpk := Family.isPPTOn_samplePKWord hd hq hη hEPk
  realize_ppt [bgvKeyGenWithEvalKeys]

private theorem statInd_bgvIdealPair (d q ℓ : ℕ → ℕ) [∀ κ, NeZero (q κ)] :
    StatisticallyIndistinguishable
      (fun κ => ProbComp.eval do
        let rlk ← sampleUniformKSK κ (d κ) (q κ) (ℓ κ)
        let autk ← sampleUniformKSK κ (d κ) (q κ) (ℓ κ)
        return encProd encBits encBits (rlk, autk))
      (fun κ => (PMF.uniformOfFintype (BGV.EvalKeyPair (d κ) (q κ) (ℓ κ))).map fun evk =>
        encProd encBits encBits (encodeKSK evk.rlk, encodeKSK evk.autk)) := by
  refine ⟨fun κ => 1 / 2 ^ κ + 1 / 2 ^ κ, by
    have := negligible_one_div_two_pow
    negligible, fun κ => ?_⟩
  have hc := (closeTo_sampleUniformKSK κ (d κ) (q κ) (ℓ κ)).bind fun rlk _ =>
    (closeTo_sampleUniformKSK κ (d κ) (q κ) (ℓ κ)).map (fun a => encProd encBits encBits (rlk, a))
  convert hc.mono (δ := ↑((1 / 2 ^ κ + 1 / 2 ^ κ : ℝ≥0))) (by push_cast; simp) using 1
  · simp [pmf_norm]
  · symm
    let e := (BGV.EvalKeyPair.equivTuple (d κ) (q κ) (ℓ κ)).symm
    trans (PMF.uniformOfFintype _).map fun p =>
      encProd encBits encBits (encodeKSK (e p).rlk, encodeKSK (e p).autk)
    · rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
      simp [uniformKSK, e, BGV.EvalKeyPair.equivTuple, pmf_norm]
    · relabel_uniform e

private theorem statInd_bgvReal (F : Family) (b ℓ k : ℕ → ℕ) (hk_odd : ∀ κ, Odd (k κ)) :
    StatisticallyIndistinguishable
      (fun κ => (ProbComp.eval (bgvKeyGenWithEvalKeys F b ℓ k κ)).map Prod.fst)
      (BGV.evalKeyEncodedEnsemble F.d F.q F.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw
        (fun _ => 0)) := by
  refine ⟨fun κ => 1 / 2 ^ κ + (1 / 2 ^ κ + 1 / 2 ^ κ), by
    have := negligible_one_div_two_pow
    negligible, fun κ => ?_⟩
  unfold bgvKeyGenWithEvalKeys BGV.evalKeyEncodedEnsemble BGV.withEvalKeysLaw BGV.encryptLaw
    Family.secretLaw Family.pkErrorLaw Family.rankOneLaw
  simp only [pmf_norm, Function.comp_def]
  refine (CloseTo.bind_right (ε := 1 / 2 ^ κ + (1 / 2 ^ κ + 1 / 2 ^ κ)) _ fun s _ => ?_).mono
    (by push_cast; simp)
  have hrlk := closeTo_sampleKSK κ (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (F.sampleEPk κ) s
    (negacyclicMulResidues (F.d κ) (F.q κ) (padResidues (F.d κ) (F.q κ) s)
      (padResidues (F.d κ) (F.q κ) s))
  rw [negacyclicMulResidues_sq] at hrlk
  have haut := closeTo_sampleKSK κ (F.d κ) (F.q κ) (F.η κ) (b κ) (ℓ κ) (F.sampleEPk κ) s
    (galoisAutomorphResidues (F.d κ) (F.q κ) (k κ) (padResidues (F.d κ) (F.q κ) s))
  rw [padResidues_eq_polyResidues, galoisAutomorphResidues_polyResidues (k κ) (hk_odd κ),
    decodePolyResidues_polyResidues] at haut
  convert hrlk.bind (fun rlk _ => haut.bind fun autk _ =>
    (F.closeTo_samplePKWord κ s).map fun pk =>
      encProd (encProd encBits encBits) encBits ((rlk, autk), pk)) using 1
  · simp only [pmf_norm, PMF.map, padResidues_eq_polyResidues,
      galoisAutomorphResidues_polyResidues (k κ) (hk_odd κ)]
  · simp only [Family.idealPKWord, keyGenDet, PMF.bind_map, PMF.map_bind, PMF.map_comp,
      Function.comp_def, BGV.encodeEvalAndSample, BGV.encryptMod,
      show centerLiftPoly (0 : Negacyclic (ZMod (F.η κ)) (F.d κ)) = 0 by
        ext; simp [centerLiftPoly], map_zero, add_zero]
    rfl

/-- Conditional step deriving BGV `IND-CPA` with public relinearization and substitution keys:
follows from `RLWE.BGV.CircularSecure` (post-processed via `BGV.evalKeyScaleShiftWord` at `m = 0`),
`Nat.Coprime (F.η κ) (F.q κ)`, and rank-1 two-sample `DecisionModuleLWEWith`. -/
theorem bgv_indCPAOf_withEvalKeys_of_circularSecure {F : Family} {b ℓ k : ℕ → ℕ}
    (hk_odd : ∀ κ, Odd (k κ))
    (hd : ComputableInPolyTime F.d encUnary encUnary)
    (hq : ComputableInPolyTime F.q encUnary encNat)
    (hη : ComputableInPolyTime F.η encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hU : IsPPTOn encUnary (encList encNat) F.sampleU)
    (hE0 : IsPPTOn encUnary (encList encNat) F.sampleE0)
    (hE1 : IsPPTOn encUnary (encList encNat) F.sampleE1)
    (hcop : ∀ κ, Nat.Coprime (F.η κ) (F.q κ))
    (hcirc : BGV.CircularSecure F.d F.q F.η b ℓ k hk_odd F.secretLaw F.pkErrorLaw)
    (henc : DecisionModuleLWEWith (fun _ => 2) (fun _ => 1) F.d F.q F.ephemLaw F.encErrorLaw) :
    Encryption.INDCPAOf encBits (bgvKeyGenWithEvalKeys F b ℓ k) (encryptWithEvalKey F) := by
  let samplePair (κ : ℕ) : ProbComp (List Bool) := do
    let rlk ← sampleUniformKSK κ (F.d κ) (F.q κ) (ℓ κ)
    let autk ← sampleUniformKSK κ (F.d κ) (F.q κ) (ℓ κ)
    return encProd encBits encBits (rlk, autk)
  let idealPair (κ : ℕ) : PMF (List Bool) :=
    (PMF.uniformOfFintype (BGV.EvalKeyPair (F.d κ) (F.q κ) (ℓ κ))).map fun evk =>
      encProd encBits encBits (encodeKSK evk.rlk, encodeKSK evk.autk)
  have hsample_ppt : IsPPTOn encUnary encBits samplePair := by
    have hu := isPPTOn_sampleUniformKSK hd hq hℓ
    realize_ppt [samplePair]
  let mc0 (κ : ℕ) := coeffResidues (castPoly (q := F.q κ)
    (centerLiftPoly (0 : Negacyclic (ZMod (F.η κ)) (F.d κ))))
  have hmc0_ppt : ComputableInPolyTime mc0 encUnary (encList encNat) :=
    (by realize_ppt : ComputableInPolyTime (fun κ => List.replicate (F.d κ) 0) encUnary
      (encList encNat)).of_enc_eq fun κ => congrArg (encList encNat) (List.ext_getElem
        (by simp [mc0, coeffResidues]) fun _ _ _ => by
          simp [mc0, coeffResidues, centerLiftPoly, flattenPolyVec, Fin.modNat])
  refine indCPAOf_withEvalKey_of_keyIndistinguishable (bgvKeyGenWithEvalKeys F b ℓ k)
    idealPair samplePair
    hsample_ppt (statInd_bgvIdealPair F.d F.q ℓ)
    ((statInd_bgvReal F b ℓ k hk_odd).computationallyIndistinguishable.trans ?_)
    hd hq hη hU hE0 hE1 hcop henc
  convert hcirc.map (f := fun κ w => BGV.evalKeyScaleShiftWord (F.q κ) (F.η κ) (mc0 κ) w)
    (BGV.computableInPolyTime_evalKeyScaleShiftWord hq hη hmc0_ppt) using 1
  · exact funext fun κ => (BGV.circularRealEnsemble_map_evalKeyScaleShiftWord F.d F.q F.η b ℓ k
      hk_odd F.secretLaw F.pkErrorLaw (fun _ => 0) κ (hcop κ)).symm
  · exact funext fun κ => by
      rw [BGV.circularIdealEnsemble_map_evalKeyScaleShiftWord F.d F.q F.η ℓ (fun _ => 0) κ
        (hcop κ)]
      simp [BGV.circularIdealEnsemble, BGV.encodeEvalAndSample, idealPair,
        ModuleLWE.uniformEnsemble, PMF.map, pmf_norm, Cslib.Encoding.encProd]

/-! ### 3. Inline Witnesses -/

private noncomputable def witParamFamily (ηVal : ℕ) : Family where
  d κ := κ + 1
  q κ := 6 * κ + 5
  η _ := ηVal
  sampleS κ := OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)
  sampleEPk κ := OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)
  sampleU κ := OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)
  sampleE0 κ := OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)
  sampleE1 κ := OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)

-- Witness (closed instantiation of all PPT entrypoints): concrete `PublicKey.Family` instances at
-- `d κ = κ + 1`, `q κ = 6 * κ + 5`, `b κ = 1`, `ℓ κ = κ + 2`, `k κ = 3` (an odd substitution,
-- invertible/Galois when `3 ∤ d κ`) for both BFV (`η = 1`) and BGV (`η = 3`), directly
-- discharging `isPPTOn_encryptWithEvalKey`, `isPPTOn_bfvKeyGenWithRelin`, and
-- `isPPTOn_bgvKeyGenWithEvalKeys`.
private example :
    let Fbfv := witParamFamily 1
    let Fbgv := witParamFamily 3
    let b : ℕ → ℕ := fun _ => 1
    let ℓ : ℕ → ℕ := fun κ => κ + 2
    let k : ℕ → ℕ := fun _ => 3
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨κ, epk, msg⟩ =>
      encryptWithEvalKey Fbgv κ epk msg) ∧
    IsPPTOn encUnary (encProd encBits encBits) (bfvKeyGenWithRelin Fbfv b ℓ) ∧
    IsPPTOn encUnary (encProd encBits encBits) (bgvKeyGenWithEvalKeys Fbgv b ℓ k) ∧
    (∀ κ, Odd (k κ)) ∧ (∀ κ, Nat.Coprime (Fbgv.η κ) (Fbgv.q κ)) := by
  intro Fbfv Fbgv b ℓ k
  have hd : ComputableInPolyTime (fun κ => κ + 1) encUnary encUnary := by realize_ppt
  have hq : ComputableInPolyTime (fun κ => 6 * κ + 5) encUnary encNat := by realize_ppt
  have h1 : ComputableInPolyTime b encUnary encNat := ComputableInPolyTime.const 1
  have h3 : ComputableInPolyTime (fun _ => 3) encUnary encNat := ComputableInPolyTime.const 3
  have hℓ : ComputableInPolyTime ℓ encUnary encUnary := by realize_ppt
  have hk : ComputableInPolyTime k encUnary encUnary := by realize_ppt
  have hbit : IsPPTOn encUnary encNat (fun _ : ℕ => ProbComp.sampleModNat 1 2) :=
    isPPTOn_sampleModNat (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
  have hs : IsPPTOn encUnary (encList encNat)
      (fun κ => OracleComp.replicate (κ + 1) (ProbComp.sampleModNat 1 2)) := by realize_ppt
  refine ⟨isPPTOn_encryptWithEvalKey hd hq h3 hs hs hs,
    isPPTOn_bfvKeyGenWithRelin hd hq h1 hℓ hs hs,
    isPPTOn_bgvKeyGenWithEvalKeys hd hq h3 h1 hℓ hk hs hs,
    fun _ => ⟨1, rfl⟩, fun κ => ?_⟩
  dsimp only [Fbgv, witParamFamily]
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one,
    show 6 * κ + 5 = 3 * (2 * κ + 1) + 2 by omega, Nat.gcd_mul_left_add_left]
  decide

end Cslib.Crypto.RLWE.PublicKey
