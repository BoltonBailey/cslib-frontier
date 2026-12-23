/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.Module
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

/-!
# Rank-One Module-LWE Samples as RLWE Ciphertexts

Shared bridge between rank-one Module-LWE samples and RLWE ciphertexts over
`Negacyclic (ZMod q) d`, used by the BFV, BGV and CKKS confidentiality reductions and by Ring-LWE
public-key encryption. Single-sample `(1 × 1)` pairs are identified with ciphertexts; the
`t`-scaling and body shift `scaleShiftWord` acts on encoded `(m × k)` samples:

1. **Sample and ciphertext identifications** (`ctEquivProd`, `pairToCtEquiv`, `matPolyEquiv`):
   the coefficient equivalences between `Ciphertext d q`, polynomial pairs, and rank-one
   Module-LWE matrix/vector pairs.
2. **Laws and encodings** (`polyLaw`, `uniformCiphertext`, `encodeCiphertext`, `kskLaw`,
   `uniformKSK`, `encodeKSK`): the polynomial lift of a rank-one vector law, the uniform
   ciphertext law, the canonical ciphertext word given by `ModuleLWE.encodeSample`, and the
   error-law-parametric key-switching key sampler, its uniform counterpart, and its word codec.
3. **Sample identities** (`uniform_map_ofCoeffs_mat`, `ofCoeffs_sample_one`): the uniform
   matrix law maps to the uniform polynomial law, and a rank-one Module-LWE sample body is
   `a * s + e` in `Negacyclic (ZMod q) d`.
4. **Body shift and ciphertext laws** (`shiftCt`, `shiftSample`, `uniform_map_shiftSample`,
   `uniform_map_shiftCt`, `shiftCtLaw`, `shiftCtLaw_eq_moduleLWE_map`,
   `shiftCt_oneTime_advantage_le`, `coeffResidues`, `shiftWord`, `shiftWord_encodeSample`,
   `computableInPolyTime_shiftWord`, `shiftCt_indistinguishable_uniform_of_moduleLWEWith`,
   `shiftCtLaw_indistinguishable_of_moduleLWEWith`): adding a fixed modular polynomial to the body
   is a uniform-preserving bijection with a polynomial-time word realization, sharing both the
   concrete game-hop bound and asymptotic indistinguishability for body-shifted rank-one laws
   under `DecisionModuleLWEWith`.

## Scope

This module provides deterministic identifications, distribution transport, and modular-plaintext
ciphertext-law reductions; scheme-specific plaintext embeddings and circular-security assumptions
stay in the scheme modules. No primary-source theorem/section locators or `register_result`
entries are claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ctEquivProd`, `Cslib.Crypto.RLWE.pairToCtEquiv`,
  `Cslib.Crypto.RLWE.matPolyEquiv`: ciphertext, polynomial-pair, and rank-one sample
  identifications.
* `Cslib.Crypto.RLWE.polyLaw`, `Cslib.Crypto.RLWE.uniformCiphertext`,
  `Cslib.Crypto.RLWE.encodeCiphertext`, `Cslib.Crypto.RLWE.kskLaw`,
  `Cslib.Crypto.RLWE.uniformKSK`, `Cslib.Crypto.RLWE.encodeKSK`: lifted vector law, uniform
  ciphertext law, canonical ciphertext word, and key-switching key sampler/codec.
* `Cslib.Crypto.RLWE.shiftCt`, `Cslib.Crypto.RLWE.shiftSample`, `Cslib.Crypto.RLWE.shiftCtLaw`,
  `Cslib.Crypto.RLWE.coeffResidues`, `Cslib.Crypto.RLWE.shiftWord`: body shift on ciphertexts
  and samples, modular ciphertext law, residue list, and its word realization.
* `Cslib.Crypto.RLWE.scaleShiftCt`, `Cslib.Crypto.RLWE.scaleShiftCtEquiv`,
  `Cslib.Crypto.RLWE.scaleShiftSample`, `Cslib.Crypto.RLWE.scaleShiftWord`: `t`-scaling and
  body-shift map on ciphertexts, samples, and encoded Module-LWE words.

## Main results

* `Cslib.Crypto.RLWE.uniform_map_ofCoeffs_mat`: the uniform `1 × 1` matrix law pushes forward to
  the uniform polynomial law.
* `Cslib.Crypto.RLWE.ofCoeffs_sample`, `Cslib.Crypto.RLWE.ofCoeffs_sample_one`: rank-one
  Module-LWE sample body entries as `a_r * s + e_r`.
* `Cslib.Crypto.RLWE.uniform_map_shiftCt`, `Cslib.Crypto.RLWE.shiftCtLaw_eq_moduleLWE_map`,
  `Cslib.Crypto.RLWE.shiftCt_oneTime_advantage_le`, `Cslib.Crypto.RLWE.shiftWord_encodeSample`,
  `Cslib.Crypto.RLWE.shiftCt_indistinguishable_uniform_of_moduleLWEWith`,
  `Cslib.Crypto.RLWE.shiftCtLaw_indistinguishable_of_moduleLWEWith`: uniform invariance,
  Module-LWE ciphertext-law transport, concrete advantage bound, word realization, and asymptotic
  pseudorandomness of body-shifted samples.

## References

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM

/-- Equivalence between `Ciphertext d q` and pairs of negacyclic polynomials. -/
@[expose] def ctEquivProd (d q : ℕ) :
    Ciphertext d q ≃ Negacyclic (ZMod q) d × Negacyclic (ZMod q) d where
  toFun ct := (ct.mask, ct.body)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence between `1 × 1` Module-LWE matrices and `Negacyclic (ZMod q) d`. -/
@[expose] def matPolyEquiv (d q : ℕ) :
    Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) ≃ Negacyclic (ZMod q) d :=
  (Matrix.of.symm.trans
    ((Equiv.funUnique (Fin 1) _).trans (Equiv.funUnique (Fin 1) _))).trans
    Negacyclic.coeffsEquiv.symm

/-- Identification of rank-1, single-sample `(1 × 1)` Module-LWE pairs with `Ciphertext d q`. -/
@[expose] def pairToCtEquiv (d q : ℕ) :
    (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) ≃ Ciphertext d q :=
  let e := (matPolyEquiv d q).prodCongr
    ((Equiv.funUnique (Fin 1) _).trans Negacyclic.coeffsEquiv.symm)
  { toFun p := ⟨(e p).1, (e p).2⟩
    invFun ct := e.symm (ct.mask, ct.body)
    left_inv := e.left_inv
    right_inv _ := rfl }

@[simp] theorem pairToCtEquiv_apply (d q : ℕ)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    pairToCtEquiv d q p = ⟨Negacyclic.ofCoeffs (p.1 0 0), Negacyclic.ofCoeffs (p.2 0)⟩ := rfl

/-- The uniform `1 × 1` Module-LWE matrix law pushes forward to the uniform polynomial law. -/
theorem uniform_map_ofCoeffs_mat {d q : ℕ} [NeZero q] :
    (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))).map
        (fun A => Negacyclic.ofCoeffs (A 0 0)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) :=
  PMF.uniformOfFintype_map_equiv (matPolyEquiv d q)

/-- Lift a rank-1 `ModuleLWE` vector law to `Negacyclic (ZMod q) d`. -/
noncomputable abbrev polyLaw {d q : ℕ} (L : PMF (Fin 1 → Fin d → ZMod q)) :
    PMF (Negacyclic (ZMod q) d) :=
  L.map fun v => Negacyclic.ofCoeffs (v 0)

/-- Entry `r` of a rank-1, `m`-sample Module-LWE body is `a_r * s + e_r` in
`Negacyclic (ZMod q) d`. -/
theorem ofCoeffs_sample {m d q : ℕ} (A : Matrix (Fin m) (Fin 1) (Fin d → ZMod q))
    (s : Fin 1 → Fin d → ZMod q) (e : Fin m → Fin d → ZMod q) (r : Fin m) :
    Negacyclic.ofCoeffs (ModuleLWE.sample A s e r) =
      Negacyclic.ofCoeffs (A r 0) * Negacyclic.ofCoeffs (s 0) + Negacyclic.ofCoeffs (e r) := by
  simpa [Matrix.mulVec, dotProduct] using congrFun (ModuleLWE.ofCoeffs_comp_sample A s e) r

/-- The body of a rank-1 Module-LWE sample is `a * s + e` in `Negacyclic (ZMod q) d`. -/
theorem ofCoeffs_sample_one {d q : ℕ}
    (A : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q)) (s e : Fin 1 → Fin d → ZMod q) :
    Negacyclic.ofCoeffs (ModuleLWE.sample A s e 0) =
      Negacyclic.ofCoeffs (A 0 0) * Negacyclic.ofCoeffs (s 0) + Negacyclic.ofCoeffs (e 0) :=
  ofCoeffs_sample A s e 0

/-- Uniform distribution over `Ciphertext d q`, induced from uniform polynomial pairs. -/
@[expose] noncomputable def uniformCiphertext (d q : ℕ) [NeZero q] : PMF (Ciphertext d q) :=
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).map fun p => ⟨p.1, p.2⟩

/-- Canonical word-level encoding of an RLWE ciphertext via `ModuleLWE.encodeSample`. -/
@[expose] def encodeCiphertext {d q : ℕ} (ct : Ciphertext d q) : List Bool :=
  ModuleLWE.encodeSample ((pairToCtEquiv d q).symm ct)

/-! ### Body Shift of Rank-One Samples -/

/-- Shift an RLWE ciphertext body by a modular polynomial `m_q`:
`(mask, body) ↦ (mask, body + m_q)`. -/
@[expose] def shiftCt {d q : ℕ} (m_q : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    Ciphertext d q :=
  ⟨ct.mask, ct.body + m_q⟩

private def shiftCtEquiv {d q : ℕ} (m_q : Negacyclic (ZMod q) d) :
    Ciphertext d q ≃ Ciphertext d q where
  toFun := shiftCt m_q
  invFun ct := ⟨ct.mask, ct.body - m_q⟩
  left_inv ct := by simp [shiftCt]
  right_inv ct := by simp [shiftCt]

/-- `shiftCt m_q` transported to rank-one `(1 × 1)` Module-LWE pairs. -/
@[expose] def shiftSample {d q : ℕ} (m_q : Negacyclic (ZMod q) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q) :=
  (pairToCtEquiv d q).symm (shiftCt m_q (pairToCtEquiv d q p))

/-- `shiftSample m_q` preserves the uniform rank-one pair law. -/
theorem uniform_map_shiftSample {d q : ℕ} [NeZero q] (m_q : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (shiftSample m_q) =
      PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :=
  PMF.uniformOfFintype_map_equiv
    (((pairToCtEquiv d q).trans (shiftCtEquiv m_q)).trans (pairToCtEquiv d q).symm)

/-- Pushing forward a uniform rank-1 pair under `shiftCt m_q` yields `uniformCiphertext`. -/
theorem uniform_map_shiftCt {d q : ℕ} [NeZero q] (m_q : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (fun p => shiftCt m_q (pairToCtEquiv d q p)) =
      uniformCiphertext d q := by
  rw [uniformCiphertext, ← PMF.uniformOfFintype_map_equiv
    ((pairToCtEquiv d q).trans ((shiftCtEquiv m_q).trans (ctEquivProd d q))), PMF.map_comp]
  rfl

/-- Canonical residue list of the coefficients of `p` in rank-1 `flattenPolyVec` order. -/
@[expose] def coeffResidues {d q : ℕ} (p : Negacyclic (ZMod q) d) : List ℕ :=
  List.ofFn fun c : Fin (1 * d) => (flattenPolyVec (fun _ : Fin 1 => p.coeffs) c).val

/-- Word-level realization of `shiftSample` on `ModuleLWE.encodeSample` words, adding the residue
list `mCoeffs` to the encoded body modulo `q`. -/
@[expose] def shiftWord (q : ℕ) (mCoeffs : List ℕ) (word : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let shiftedB := (List.range p.2.length).map fun idx =>
    (p.2.getD idx 0 + mCoeffs.getD idx 0) % q
  encProd encBits (encList encNat) (p.1, shiftedB)

/-- `shiftWord` with the residues of `m_q` realizes `shiftSample m_q` on encoded samples. -/
theorem shiftWord_encodeSample {d q : ℕ} [NeZero q] (m_q : Negacyclic (ZMod q) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    shiftWord q (coeffResidues m_q) (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample (shiftSample m_q p) := by
  rcases p with ⟨A, b⟩
  unfold shiftWord ModuleLWE.encodeSample
  rw [Decoder.decode_enc]
  refine congrArg (encProd encBits (encList encNat)) (Prod.ext ?_ ?_)
  · exact congrArg ModuleSIS.encodeMatrix ((matPolyEquiv d q).symm_apply_apply A).symm
  · refine List.ext_getElem (by simp) fun c hc _ => ?_
    have hc' : c < 1 * d := by simpa using hc
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, coeffResidues,
      List.getD_eq_getElem?_getD, List.getElem?_ofFn, dite_eq_left hc', Option.getD_some]
    have hb : flattenPolyVec (shiftSample m_q (A, b)).2 ⟨c, hc'⟩ =
        flattenPolyVec b ⟨c, hc'⟩ + flattenPolyVec (fun _ : Fin 1 => m_q.coeffs) ⟨c, hc'⟩ := by
      simp only [flattenPolyVec, Function.comp_apply, Function.uncurry, shiftSample,
        shiftCt, pairToCtEquiv]
      rw [Fin.eq_zero (finProdFinEquiv.symm ⟨c, hc'⟩).1]
      rfl
    rw [hb, ZMod.val_add]

/-- `shiftWord` is computable in polynomial time for input-dependent modulus, shift residues, and
encoded sample word. -/
@[fun_prop]
theorem computableInPolyTime_shiftWord_on {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {mCoeffs : α → List ℕ} {word : α → List Bool}
    (hq : ComputableInPolyTime q enc encNat)
    (hm : ComputableInPolyTime mCoeffs enc (encList encNat))
    (hw : ComputableInPolyTime word enc encBits) :
    ComputableInPolyTime (fun x => shiftWord (q x) (mCoeffs x) (word x)) enc encBits := by
  have hdec := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime.comp hw
  have hfst := ComputableInPolyTime.fst enc encUnary
  have hidx := ComputableInPolyTime.snd enc encUnary
  have hstep := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.listGetDWithInput (hdec.snd'.comp hfst) hidx 0)
      (ComputableInPolyTime.listGetDWithInput (hm.comp hfst) hidx 0))
    (hq.comp hfst)
  have hshiftedB := ComputableInPolyTime.mapWith hstep (ComputableInPolyTime.id' (encIn := enc))
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list' hdec.snd'))
  have h := (hdec.fst'.prod hshiftedB).encoding_comp
  exact h.of_enc_eq fun _ => congrArg (encProd encBits (encList encNat)) rfl

/-- `shiftWord` preserves the encoded uniform rank-1 `(1 × 1)` Module-LWE ensemble. -/
theorem uniformEnsemble_map_shiftWord (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (κ : ℕ)
    (m_q : Negacyclic (ZMod (q κ)) (d κ)) :
    (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ).map
        (shiftWord (q κ) (coeffResidues m_q)) =
      ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q κ := by
  rw [ModuleLWE.uniformEnsemble, PMF.map_comp,
    show (shiftWord (q κ) (coeffResidues m_q) ∘ ModuleLWE.encodeSample) =
      (ModuleLWE.encodeSample ∘ shiftSample m_q) from funext (shiftWord_encodeSample _),
    ← PMF.map_comp, uniform_map_shiftSample m_q]

/-- `shiftWord` is computable in polynomial time in the security parameter and the word. -/
theorem computableInPolyTime_shiftWord {q : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => shiftWord (q p.1) (mCoeffs p.1) p.2)
      (encProd encUnary encBits) encBits :=
  computableInPolyTime_shiftWord_on
    (hq.comp (ComputableInPolyTime.fst encUnary encBits))
    (hm.comp (ComputableInPolyTime.fst encUnary encBits))
    (ComputableInPolyTime.snd encUnary encBits)

/-! ### Scale-and-Shift of Module-LWE Samples -/

/-- Scale an RLWE ciphertext by `t` with the ciphertext scalar action, then shift its body by
`m_q` with `shiftCt`. -/
@[expose] def scaleShiftCt {d q : ℕ} (t : ℕ) (m_q : Negacyclic (ZMod q) d)
    (ct : Ciphertext d q) : Ciphertext d q :=
  shiftCt m_q ((t : ZMod q) • ct)

/-- `scaleShiftCt t m_q` is a bijection on `Ciphertext d q` whenever `Nat.Coprime t q`. -/
@[expose] def scaleShiftCtEquiv {d q : ℕ} (t : ℕ) (hcop : Nat.Coprime t q)
    (m_q : Negacyclic (ZMod q) d) : Ciphertext d q ≃ Ciphertext d q :=
  ((ctEquivProd d q).trans
    ((MulAction.toPerm (ZMod.unitOfCoprime t hcop)).prodCongr
      ((MulAction.toPerm (ZMod.unitOfCoprime t hcop)).trans (Equiv.addRight m_q)))).trans
    (ctEquivProd d q).symm

/-- Scale-and-shift on rank-1 `(1 × 1)` Module-LWE pairs. -/
@[expose] def scaleShiftSample {d q : ℕ} (t : ℕ) (m_q : Negacyclic (ZMod q) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q) :=
  (pairToCtEquiv d q).symm (scaleShiftCt t m_q (pairToCtEquiv d q p))

/-- Scaling a uniform `1 × 1` Module-LWE matrix by a coprime `t` yields a uniform polynomial. -/
theorem uniform_map_smul_mat {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q) :
    (PMF.uniformOfFintype (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q))).map
        (fun A => (t : ZMod q) • Negacyclic.ofCoeffs (A 0 0)) =
      PMF.uniformOfFintype (Negacyclic (ZMod q) d) :=
  PMF.uniformOfFintype_map_equiv
    ((matPolyEquiv d q).trans (MulAction.toPerm (ZMod.unitOfCoprime t hcop)))

/-- `scaleShiftSample t m_q` preserves the uniform rank-1 `(1 × 1)` pair law when `t ⟂ q`. -/
theorem uniform_map_scaleShiftSample {d q t : ℕ} [NeZero q] (hcop : Nat.Coprime t q)
    (m_q : Negacyclic (ZMod q) d) :
    (PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q))).map
        (scaleShiftSample t m_q) =
      PMF.uniformOfFintype
        (Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :=
  PMF.uniformOfFintype_map_equiv
    (((pairToCtEquiv d q).trans (scaleShiftCtEquiv t hcop m_q)).trans (pairToCtEquiv d q).symm)

/-- Word-level scale-and-shift on `ModuleLWE.encodeSample (A, b)`: scales every encoded matrix and
body entry by `t` modulo `q` and adds `mCoeffs` (zero-padded) to the body. -/
def scaleShiftWord (q t : ℕ) (mCoeffs : List ℕ) (word : List Bool) : List Bool :=
  let p := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).decode word
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode p.1
  let scaledRows := rows.map fun row => row.map fun x => (t * x) % q
  let shiftedB := (List.range p.2.length).map fun idx =>
    (t * p.2.getD idx 0 + mCoeffs.getD idx 0) % q
  encProd encBits (encList encNat) (encList (encList encNat) scaledRows, shiftedB)

/-- `scaleShiftWord` scales both components of an encoded `(m × k)` Module-LWE sample by `t` modulo
`q` and adds `bShift` to the body when `mCoeffs` matches `flattenPolyVec bShift`. -/
theorem scaleShiftWord_encodeSample_of_shift {m k d q t : ℕ} [NeZero q]
    (bShift : Fin m → Fin d → ZMod q) (mCoeffs : List ℕ)
    (hm : ∀ c : Fin (m * d), mCoeffs.getD c.val 0 = (flattenPolyVec bShift c).val)
    (p : Matrix (Fin m) (Fin k) (Fin d → ZMod q) × (Fin m → Fin d → ZMod q)) :
    scaleShiftWord q t mCoeffs (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample ((t : ZMod q) • p.1, (t : ZMod q) • p.2 + bShift) := by
  rcases p with ⟨A, b⟩
  unfold scaleShiftWord ModuleLWE.encodeSample
  rw [Decoder.decode_enc]
  dsimp only
  rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix, Decoder.decode_enc]
  refine congrArg (encProd encBits (encList encNat)) (Prod.ext ?_ ?_)
  · rw [ModuleSIS.encodeMatrix, SIS.encodeMatrix]
    refine congrArg (encList (encList encNat)) (List.ext_getElem (by simp) fun i hi _ => ?_)
    have hi' : i < m * d := by simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn]
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    have hj' : j < k * d := by simpa using hj
    simp only [List.getElem_map, List.getElem_ofFn]
    have hA : expandModuleMatrix ((t : ZMod q) • A) ⟨i, hi'⟩ ⟨j, hj'⟩ =
        (t : ZMod q) * expandModuleMatrix A ⟨i, hi'⟩ ⟨j, hj'⟩ :=
      congrFun (congrFun (rotMatrix_smul (t : ZMod q) (A _ _)) _) _
    rw [hA, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  · refine List.ext_getElem (by simp) fun c hc _ => ?_
    have hc' : c < m * d := by simpa using hc
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, dite_eq_left hc', Option.getD_some]
    rw [← List.getD_eq_getElem?_getD, hm ⟨c, hc'⟩]
    have hb : flattenPolyVec ((t : ZMod q) • b + bShift) ⟨c, hc'⟩ =
        (t : ZMod q) * flattenPolyVec b ⟨c, hc'⟩ + flattenPolyVec bShift ⟨c, hc'⟩ := rfl
    rw [hb, ZMod.val_add, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, Nat.mod_add_mod]

/-- `scaleShiftWord q t []` scales both components of an encoded `(m × k)` Module-LWE sample by `t`
modulo `q`. -/
theorem scaleShiftWord_nil_encodeSample {m k d q t : ℕ} [NeZero q]
    (p : Matrix (Fin m) (Fin k) (Fin d → ZMod q) × (Fin m → Fin d → ZMod q)) :
    scaleShiftWord q t [] (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample ((t : ZMod q) • p.1, (t : ZMod q) • p.2) := by
  simpa only [add_zero] using scaleShiftWord_encodeSample_of_shift (t := t) 0 []
    (fun _ => by simp [flattenPolyVec]) p

/-- `scaleShiftWord` with `coeffResidues m_q` realizes `scaleShiftSample t m_q` on encoded rank-1
`(1 × 1)` Module-LWE samples. -/
theorem scaleShiftWord_encodeSample {d q t : ℕ} [NeZero q] (m_q : Negacyclic (ZMod q) d)
    (p : Matrix (Fin 1) (Fin 1) (Fin d → ZMod q) × (Fin 1 → Fin d → ZMod q)) :
    scaleShiftWord q t (coeffResidues m_q) (ModuleLWE.encodeSample p) =
      ModuleLWE.encodeSample (scaleShiftSample t m_q p) := by
  rw [scaleShiftWord_encodeSample_of_shift (fun _ => m_q.coeffs) (coeffResidues m_q)
    (fun c => by simp [coeffResidues, List.getD_eq_getElem?_getD, Nat.lt_of_lt_of_eq c.isLt
      (one_mul d)])]
  refine congrArg ModuleLWE.encodeSample (Prod.ext ?_ ?_)
  · ext i j r
    rw [Fin.eq_zero i, Fin.eq_zero j]
    rfl
  · ext i r
    rw [Fin.eq_zero i]
    rfl

/-- Scaling an encoded `(m × k)` uniform Module-LWE ensemble by a coprime `t` via
`scaleShiftWord q t []` preserves uniformity. -/
theorem uniformEnsemble_map_scaleShiftWord_nil (m k d q t : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (κ : ℕ) (hcop : Nat.Coprime (t κ) (q κ)) :
    (ModuleLWE.uniformEnsemble m k d q κ).map (scaleShiftWord (q κ) (t κ) []) =
      ModuleLWE.uniformEnsemble m k d q κ := by
  let u := ZMod.unitOfCoprime (t κ) hcop
  let e : Equiv.Perm
      (Matrix (Fin (m κ)) (Fin (k κ)) (Fin (d κ) → ZMod (q κ)) ×
        (Fin (m κ) → Fin (d κ) → ZMod (q κ))) :=
    (MulAction.toPerm u).prodCongr (MulAction.toPerm u)
  unfold ModuleLWE.uniformEnsemble
  rw [PMF.map_comp,
    show (scaleShiftWord (q κ) (t κ) [] ∘ ModuleLWE.encodeSample) =
      (ModuleLWE.encodeSample ∘ e) from funext fun p => scaleShiftWord_nil_encodeSample p,
    ← PMF.map_comp, PMF.uniformOfFintype_map_equiv e]

/-- `scaleShiftWord` is computable in polynomial time in `(κ, word)`. -/
theorem computableInPolyTime_scaleShiftWord
    {q t : ℕ → ℕ} {mCoeffs : ℕ → List ℕ}
    (hq : ComputableInPolyTime q encUnary encNat)
    (ht : ComputableInPolyTime t encUnary encNat)
    (hm : ComputableInPolyTime mCoeffs encUnary (encList encNat)) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool => scaleShiftWord (q p.1) (t p.1) (mCoeffs p.1) p.2)
      (encProd encUnary encBits) encBits := by
  let E := encProd encUnary encBits
  have hdec1 := (Decoder.pair Decoder.bits (Decoder.list Decoder.nat)).computableInPolyTime.comp
    (ComputableInPolyTime.snd encUnary encBits)
  have hrows := (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hdec1.fst'
  have hfstE := ComputableInPolyTime.fst E encUnary
  have hκ := (ComputableInPolyTime.fst encUnary encBits).comp hfstE
  have hidx := ComputableInPolyTime.snd E encUnary
  have htq := (ht.comp (ComputableInPolyTime.fst encUnary encBits)).prod
    (hq.comp (ComputableInPolyTime.fst encUnary encBits))
  have hmulMod := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_mul.comp
      (((ComputableInPolyTime.fst encNat encNat).comp
          (ComputableInPolyTime.fst (encProd encNat encNat) encNat)).prod
        (ComputableInPolyTime.snd (encProd encNat encNat) encNat)))
    ((ComputableInPolyTime.snd encNat encNat).comp
      (ComputableInPolyTime.fst (encProd encNat encNat) encNat))
  have hscaleRow := ComputableInPolyTime.mapWith hmulMod
    (ComputableInPolyTime.fst (encProd encNat encNat) (encList encNat))
    (ComputableInPolyTime.snd (encProd encNat encNat) (encList encNat))
  have hscaledRows := ComputableInPolyTime.mapWith hscaleRow htq hrows
  have hstepB := ComputableInPolyTime.binary_mod'
    (ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul.comp
        ((ht.comp hκ).prod
          (ComputableInPolyTime.listGetDWithInput (hdec1.snd'.comp hfstE) hidx 0)))
      (ComputableInPolyTime.listGetDWithInput (hm.comp hκ) hidx 0))
    (hq.comp hκ)
  have hshiftedB := ComputableInPolyTime.mapWith hstepB (ComputableInPolyTime.id' (encIn := E))
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.length_list' hdec1.snd'))
  have h := (hscaledRows.encoding_comp.prod hshiftedB).encoding_comp
  exact h.of_enc_eq fun _ => congrArg (encProd encBits (encList encNat)) rfl

/-- Distribution of a rank-one RLWE ciphertext `⟨a, a * s + e + m_q⟩` with embedded modular
plaintext `m_q : Negacyclic (ZMod q) d`. -/
@[expose] noncomputable def shiftCtLaw {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Negacyclic (ZMod q) d))
    (m_q : Negacyclic (ZMod q) d) : PMF (Ciphertext d q) := do
  let s ← secretLaw
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← errorLaw
  return ⟨a, a * s + e + m_q⟩

/-- Pushing forward rank-one `ModuleLWE.sampleLaw` through `shiftCt m_q ∘ pairToCtEquiv d q`
yields `shiftCtLaw (polyLaw secretLaw) (polyLaw errorLaw) m_q`. -/
theorem shiftCtLaw_eq_moduleLWE_map {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q)) (m_q : Negacyclic (ZMod q) d) :
    shiftCtLaw (polyLaw secretLaw) (polyLaw errorLaw) m_q =
      (ModuleLWE.sampleLaw secretLaw errorLaw).map
        (fun p => shiftCt m_q (pairToCtEquiv d q p)) := by
  unfold shiftCtLaw ModuleLWE.sampleLaw
  simp only [Bind.bind, Pure.pure, PMF.bind_map, PMF.map_bind, PMF.pure_map, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun s => ?_)
  rw [← uniform_map_ofCoeffs_mat, PMF.bind_map]
  dsimp only [Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun A =>
    congrArg (PMF.bind _) (funext fun e => congrArg PMF.pure ?_))
  simp only [shiftCt, pairToCtEquiv_apply, ofCoeffs_sample_one]

/-- Concrete single-ciphertext distinguishing advantage bound between two modular plaintexts
`m₀, m₁ : Negacyclic (ZMod q) d` from rank-one `ModuleLWE.advantage`. -/
theorem shiftCt_oneTime_advantage_le {d q : ℕ} [NeZero q]
    (secretLaw errorLaw : PMF (Fin 1 → Fin d → ZMod q))
    (m₀ m₁ : Negacyclic (ZMod q) d)
    (D : Ciphertext d q → ProbComp Bool) :
    Game.advantage
        ((shiftCtLaw (polyLaw secretLaw) (polyLaw errorLaw) m₀).bind fun ct =>
          ProbComp.eval (D ct))
        ((shiftCtLaw (polyLaw secretLaw) (polyLaw errorLaw) m₁).bind fun ct =>
          ProbComp.eval (D ct)) ≤
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt m₀ (pairToCtEquiv d q (A, b)))) +
      ModuleLWE.advantage secretLaw errorLaw (fun A b =>
        D (shiftCt m₁ (pairToCtEquiv d q (A, b)))) := by
  have hgame (m_q : Negacyclic (ZMod q) d) :
      (shiftCtLaw (polyLaw secretLaw) (polyLaw errorLaw) m_q).bind
          (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.realGame secretLaw errorLaw (fun A b =>
          D (shiftCt m_q (pairToCtEquiv d q (A, b)))) := by
    rw [shiftCtLaw_eq_moduleLWE_map]
    simp only [ModuleLWE.realGame, ModuleLWE.eval_realExperiment, ModuleLWE.sampleLaw,
      Bind.bind, Pure.pure, PMF.bind_map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    exact congrArg secretLaw.bind (funext fun s => PMF.bind_comm _ _ _)
  have hrand (m_q : Negacyclic (ZMod q) d) :
      (uniformCiphertext d q).bind (fun ct => ProbComp.eval (D ct)) =
        ModuleLWE.randomGame (fun A b =>
          D (shiftCt m_q (pairToCtEquiv d q (A, b)))) := by
    rw [← uniform_map_shiftCt m_q, PMF.bind_map, ModuleLWE.randomGame_eq]
    rfl
  rw [hgame m₀, hgame m₁]
  refine (Game.advantage_triangle _
    ((uniformCiphertext d q).bind fun ct => ProbComp.eval (D ct)) _).trans (add_le_add ?_ ?_)
  · rw [hrand m₀]; rfl
  · rw [Game.advantage_comm, hrand m₁]; rfl

/-- Rank-one `DecisionModuleLWEWith` makes body-shifted encoded samples pseudorandom: for any
polynomial-time residue family of shifts `m_q κ`, the encoded ensemble of
`shiftCt (m_q κ) (pairToCtEquiv _ _ p)` over real rank-one samples `p` is computationally
indistinguishable from the encoded uniform ensemble. -/
theorem shiftCt_indistinguishable_uniform_of_moduleLWEWith (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error)
    (m_q : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm : ComputableInPolyTime (fun κ => coeffResidues (m_q κ)) encUnary (encList encNat)) :
    ComputationallyIndistinguishable
      (fun κ => (ModuleLWE.sampleLaw (secret κ) (error κ)).map
        (fun p => encodeCiphertext (shiftCt (m_q κ) (pairToCtEquiv (d κ) (q κ) p))))
      (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q) := by
  have hreal : ∀ κ,
      (ModuleLWE.realEnsemble (fun _ => 1) (fun _ => 1) d q secret error κ).map
          (shiftWord (q κ) (coeffResidues (m_q κ))) =
        (ModuleLWE.sampleLaw (secret κ) (error κ)).map
          (fun p => encodeCiphertext (shiftCt (m_q κ) (pairToCtEquiv (d κ) (q κ) p))) := fun κ => by
    rw [ModuleLWE.realEnsemble, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext (shiftWord_encodeSample (m_q κ)))
  have hsw := computableInPolyTime_shiftWord hq hm
  have hmap := hlwe.encoded.map (f := fun κ => shiftWord (q κ) (coeffResidues (m_q κ))) hsw
  rwa [funext hreal, funext fun κ => uniformEnsemble_map_shiftWord d q κ (m_q κ)] at hmap

/-- Asymptotic single-ciphertext, fixed-two-message symmetric indistinguishability for two
polynomial-time computable modular plaintext families `m₀, m₁` from rank-one
`DecisionModuleLWEWith`. -/
theorem shiftCtLaw_indistinguishable_of_moduleLWEWith (d q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    {secret error : (κ : ℕ) → PMF (Fin 1 → Fin (d κ) → ZMod (q κ))}
    (hlwe : DecisionModuleLWEWith (fun _ => 1) (fun _ => 1) d q secret error)
    (m₀ m₁ : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
    (hq : ComputableInPolyTime q encUnary encNat)
    (hm₀ : ComputableInPolyTime (fun κ => coeffResidues (m₀ κ)) encUnary (encList encNat))
    (hm₁ : ComputableInPolyTime (fun κ => coeffResidues (m₁ κ)) encUnary (encList encNat)) :
    ComputationallyIndistinguishable
      (fun κ => (shiftCtLaw (polyLaw (secret κ)) (polyLaw (error κ)) (m₀ κ)).map
        encodeCiphertext)
      (fun κ => (shiftCtLaw (polyLaw (secret κ)) (polyLaw (error κ)) (m₁ κ)).map
        encodeCiphertext) := by
  have h_unif (m_q : (κ : ℕ) → Negacyclic (ZMod (q κ)) (d κ))
      (hm : ComputableInPolyTime (fun κ => coeffResidues (m_q κ)) encUnary (encList encNat)) :
      ComputationallyIndistinguishable
        (fun κ => (shiftCtLaw (polyLaw (secret κ)) (polyLaw (error κ)) (m_q κ)).map
          encodeCiphertext)
        (ModuleLWE.uniformEnsemble (fun _ => 1) (fun _ => 1) d q) := by
    convert shiftCt_indistinguishable_uniform_of_moduleLWEWith d q hlwe m_q hq hm using 1
    funext κ
    rw [shiftCtLaw_eq_moduleLWE_map, PMF.map_comp]
    rfl
  exact (h_unif m₀ hm₀).trans (h_unif m₁ hm₁).symm

/-- Distribution of a base-`2^b` key-switching key encrypting `2^(j * b) • s_in` under secret `s`,
with fresh uniform masks and errors drawn from `errorLaw` (a scaled error such as `t • e` is the
pushforward of the unscaled law). -/
@[expose] noncomputable def kskLaw {d q : ℕ} (ℓ : ℕ) [NeZero q] (b : ℕ)
    (errorLaw : PMF (Negacyclic (ZMod q) d))
    (s s_in : Negacyclic (ZMod q) d) : PMF (KeySwitchKey d q ℓ) :=
  (PMF.pi fun j : Fin ℓ => do
    let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
    let e ← errorLaw
    return (a, a * s + (2 ^ (j.val * b) : ZMod q) • s_in + e)).map fun f =>
    ⟨fun j => ⟨(f j).1, (f j).2⟩⟩

/-- Uniform distribution over `KeySwitchKey d q ℓ`. -/
@[expose] noncomputable def uniformKSK (d q ℓ : ℕ) [NeZero q] : PMF (KeySwitchKey d q ℓ) :=
  (PMF.uniformOfFintype (Fin ℓ → Negacyclic (ZMod q) d × Negacyclic (ZMod q) d)).map fun f =>
    ⟨fun j => ⟨(f j).1, (f j).2⟩⟩

/-- Canonical word encoding of a key-switching key: the list of its encoded ciphertexts. -/
@[expose] def encodeKSK {d q ℓ : ℕ} (ksk : KeySwitchKey d q ℓ) : List Bool :=
  encList encBits (List.ofFn fun j : Fin ℓ => encodeCiphertext (ksk.entries j))

end Cslib.Crypto.RLWE
