/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LinearHomomorphicSig
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Foundations.Data.List.ZipSum
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level linearly homomorphic signatures over decodable pairing groups

Formalizes the executable word-level algorithms, polynomial-time / uniform strict-PPT
certificates, and algebraic correctness bridges for the BFKW09 linearly homomorphic signature
scheme instantiated over a `DecodablePairingGroupFamily` `P`.

## Main definitions

* `Cslib.Crypto.LinearHomomorphicSig.LHSTaggedWord`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSWordPublicKey`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSWordKeyPair`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSWordBasisSig`,
  `Cslib.Crypto.LinearHomomorphicSig.LHSWordForgery`: word-level data structures and encoders.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWordKeyGen`: uniform strict-PPT key generation.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWordSignBasis`: uniform strict oracle-PPT basis signing
  algorithm querying a word-level random oracle on channel `true`.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWordCombine`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsWordVerify`: polynomial-time homomorphic signature
  combination and uniform strict oracle-PPT pairing verification.
* `Cslib.Crypto.LinearHomomorphicSig.lhsParams`: bridge from `DecodablePairingGroupFamily` to
  `LinearHomomorphicSig.Params`.

## Main results

* `Cslib.Crypto.LinearHomomorphicSig.isPPTOn_lhsWordKeyGen`,
  `Cslib.Crypto.LinearHomomorphicSig.isOraclePPTOn_lhsWordSignBasis`,
  `Cslib.Crypto.LinearHomomorphicSig.computableInPolyTime_lhsWordCombine`,
  `Cslib.Crypto.LinearHomomorphicSig.isOraclePPTOn_lhsWordVerify`: efficiency certificates.
* `Cslib.Crypto.LinearHomomorphicSig.leftNondegenerate_lhsParams`: left-nondegeneracy of the
  instantiated pairing on `P.G₀` and `P.G₁.generator`.
* `Cslib.Crypto.LinearHomomorphicSig.runWith_lhsWordSignBasis_det`,
  `Cslib.Crypto.LinearHomomorphicSig.runWith_lhsWordVerify_det`: exact joint realization against
  any stateful random oracle on `P.G₀.Carrier desc`.
* `Cslib.Crypto.LinearHomomorphicSig.lhsWordSignBasis_verifies`,
  `Cslib.Crypto.LinearHomomorphicSig.lhsWordCombine_verifies`: completeness and homomorphic
  verification correctness.

## References

* D. Boneh, D. Freeman, J. Katz, and B. Waters, *Signing a Linear Subspace: Signature Schemes for
  Network Coding*, PKC 2009, Sections 2 and 4.1 (`NCS_1`).
-/

public section

namespace Cslib.Crypto.LinearHomomorphicSig

open Probability OracleComp Turing.MultiTapeTM
open scoped BigOperators

/-! ### Word-level structures and algebraic conversions -/

/-- Word-level tagged vector carrying natural-number payload and basis-coefficient lists. -/
structure LHSTaggedWord where
  /-- Payload coordinate list (reduced modulo `q`). -/
  data : List ℕ
  /-- Basis-coefficient coordinate list (reduced modulo `q`). -/
  coeff : List ℕ
  deriving DecidableEq

/-- Framed binary encoding of `LHSTaggedWord`. -/
enc_structure encLHSTaggedWord : LHSTaggedWord where
  data : (encList encNat),
  coeff : (encList encNat)

/-- Interpret `LHSTaggedWord` as an algebraic `TaggedVec q d m` by casting entries modulo `q`. -/
@[expose] def LHSTaggedWord.toTaggedVec (q d m : ℕ) (tv : LHSTaggedWord) : TaggedVec q d m :=
  ⟨fun i => (tv.data.getD i.val 0 : ZMod q), fun j => (tv.coeff.getD j.val 0 : ZMod q)⟩

/-- Structural dimension check on `LHSTaggedWord`. -/
@[expose] def LHSTaggedWord.isValid (d m : ℕ) (tv : LHSTaggedWord) : Bool :=
  tv.data.length == d && tv.coeff.length == m

/-- Interpret an `m × d` natural-number basis matrix modulo `q`. -/
@[expose] def toBasis {q : ℕ} (d m : ℕ) (basis : List (List ℕ)) : Fin m → Fin d → ZMod q :=
  fun j i => ((basis.getD j.val []).getD i.val 0 : ZMod q)

/-- Structural dimension check on a basis matrix. -/
@[expose] def isValidBasis (d m : ℕ) (basis : List (List ℕ)) : Bool :=
  basis.length == m && basis.all (fun row => row.length == d)

/-- Word-level public key `(groupParameters, dataGenerators, pkElement)`. -/
structure LHSWordPublicKey (F : PrimeOrderGroupFamily) where
  /-- Group description `desc`. -/
  groupParameters : F.Desc
  /-- Encoded data-coordinate generators `g₀', ..., g_{d-1}' ∈ F.Carrier desc`. -/
  dataGenerators : List (List Bool)
  /-- Encoded public key element `sk • g₁ ∈ G₁`. -/
  pkElement : List Bool

/-- Framed binary encoding of `LHSWordPublicKey F`. -/
enc_structure encLHSWordPublicKey (F : PrimeOrderGroupFamily) : LHSWordPublicKey F where
  groupParameters : F.encDesc,
  dataGenerators : (encList encBits),
  pkElement : encBits

/-- Word-level key pair containing the public key and scalar secret key `sk`. -/
structure LHSWordKeyPair (F : PrimeOrderGroupFamily) where
  /-- Public key. -/
  publicKey : LHSWordPublicKey F
  /-- Natural-number representative of the secret key in `ZMod (F.order desc)`. -/
  secretKey : ℕ

/-- Framed binary encoding of `LHSWordKeyPair F`. -/
enc_structure encLHSWordKeyPair (F : PrimeOrderGroupFamily) : LHSWordKeyPair F where
  publicKey : (encLHSWordPublicKey F),
  secretKey : encNat

/-- Output of signing a basis: fresh file identifier `id` and list of basis signatures. -/
structure LHSWordBasisSig where
  /-- Fresh file identifier. -/
  id : List Bool
  /-- Basis signatures in `P.G₀`. -/
  sigs : List (List Bool)
  deriving DecidableEq

/-- Framed binary encoding of `LHSWordBasisSig`. -/
enc_structure encLHSWordBasisSig : LHSWordBasisSig where
  id : encBits,
  sigs : (encList encBits)

/-- Output of an unforgeability adversary: identifier `id`, tagged vector `vec`, and signature
word. -/
structure LHSWordForgery where
  /-- Target file identifier. -/
  id : List Bool
  /-- Target augmented vector. -/
  vec : LHSTaggedWord
  /-- Candidate signature in `P.G₀`. -/
  signature : List Bool
  deriving DecidableEq

/-- Framed binary encoding of `LHSWordForgery`. -/
enc_structure encLHSWordForgery : LHSWordForgery where
  id : encBits,
  vec : encLHSTaggedWord,
  signature : encBits

/-! ### Canonical element guards and word-level linear combinations -/

/-- Word-level `P.G₀` linear combination `∑ i, scalars[i] • elems[i]`, guarding malformed inputs
to `0`. -/
def wordLinearComb₀ (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (scalars : List ℕ) (elems : List (List Bool)) : List Bool :=
  (scalars.zip elems).foldl
    (fun acc p => P.G₀.add (desc, acc, P.G₀.smul (desc, p.1, P.elem₀OrZero desc p.2)))
    (P.G₀.encode desc 0)

theorem wordLinearComb₀_eq_fold (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (scalars : List ℕ) (elems : List (List Bool)) :
    wordLinearComb₀ P desc scalars elems =
      P.G₀.encode desc ((scalars.zip elems).foldl
        (fun acc p => acc + (p.1 : ZMod (P.G₀.order desc)) •
          (P.decode₀ desc p.2).getD (0 : P.G₀.Carrier desc)) (0 : P.G₀.Carrier desc)) := by
  let stepW (ac : List Bool) (p : ℕ × List Bool) :=
    P.G₀.add (desc, ac, P.G₀.smul (desc, p.1, P.elem₀OrZero desc p.2))
  let stepA (ac : P.G₀.Carrier desc) (p : ℕ × List Bool) :=
    ac + (p.1 : ZMod (P.G₀.order desc)) • (P.decode₀ desc p.2).getD (0 : P.G₀.Carrier desc)
  have hgen : ∀ (pairs : List (ℕ × List Bool)) (acc : P.G₀.Carrier desc),
      pairs.foldl stepW (P.G₀.encode desc acc) = P.G₀.encode desc (pairs.foldl stepA acc) := by
    intro pairs
    induction pairs with
    | nil =>
      intro acc
      rfl
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, stepW]
      rw [DecodablePairingGroupFamily.elem₀OrZero_eq_encode, P.G₀.smul_encode, P.G₀.add_encode]
      exact ih (stepA acc hd)
  exact hgen (scalars.zip elems) 0

private theorem foldl_add_zip_eq_sum {M : Type*} [AddCommMonoid M]
    {k : ℕ} (f : ℕ → List Bool → M) (scalars : List ℕ) (elems : List (List Bool))
    (hs : scalars.length = k) (he : elems.length = k) :
    (scalars.zip elems).foldl (fun (acc : M) (p : ℕ × List Bool) => acc + f p.1 p.2) 0 =
      ∑ i : Fin k, f (scalars.getD i.val 0) (elems.getD i.val []) := by
  have hfold : ∀ (l : List (ℕ × List Bool)) (a : M),
      l.foldl (fun acc p => acc + f p.1 p.2) a = a + (l.map fun p => f p.1 p.2).sum := by
    intro l
    induction l with
    | nil =>
      intro a
      simp
    | cons hd tl ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, add_assoc]
  rw [hfold (scalars.zip elems) 0, zero_add]
  exact List.sum_map_zip_eq_sum_fin 0 [] hs he _

theorem wordLinearComb₀_eq (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) {k : ℕ}
    {scalars : List ℕ} {elems : List (List Bool)} (hs : scalars.length = k)
    (he : elems.length = k) :
    wordLinearComb₀ P desc scalars elems =
      P.G₀.encode desc (∑ i : Fin k, (scalars.getD i.val 0 : ZMod (P.G₀.order desc)) •
        ((P.decode₀ desc (elems.getD i.val [])).getD (0 : P.G₀.Carrier desc))) := by
  rw [wordLinearComb₀_eq_fold]
  exact congrArg (P.G₀.encode desc)
    (foldl_add_zip_eq_sum
      (fun s e => (s : ZMod (P.G₀.order desc)) • (P.decode₀ desc e).getD (0 : P.G₀.Carrier desc))
      scalars elems hs he)

/-- Single fold step adding scaled row `p.1 * p.2` into `acc` modulo `q` (or `0` when `q = 0`). -/
private def wordVecStep (q : ℕ) (acc : List ℕ) (p : ℕ × List ℕ) : List ℕ :=
  (acc.zip (p.2.map fun x => p.1 * x)).map
    fun ab => if q = 0 then 0 else (ab.1 + ab.2) % q

/-- Word-level vector linear combination `∑ j, coeffs[j] * vecs[j]` modulo `q` (or `0` when
`q = 0`), padded/truncated to dimension `d`. -/
def wordVecLinComb (q d : ℕ) (coeffs : List ℕ) (vecs : List (List ℕ)) : List ℕ :=
  (coeffs.zip vecs).foldl (wordVecStep q) (List.replicate d 0)

theorem length_wordVecLinComb (q : ℕ) {d : ℕ} (coeffs : List ℕ) {vecs : List (List ℕ)}
    (hvecs : ∀ v ∈ vecs, v.length = d) :
    (wordVecLinComb q d coeffs vecs).length = d := by
  have hgen : ∀ (pairs : List (ℕ × List ℕ)) (acc : List ℕ),
      (∀ p ∈ pairs, p.2.length = d) → acc.length = d →
      (pairs.foldl (wordVecStep q) acc).length = d := by
    intro pairs
    induction pairs with
    | nil =>
      intro acc _ h
      exact h
    | cons hd tl ih =>
      intro acc hp ha
      refine ih _ (fun p mp => hp p (List.mem_cons_of_mem _ mp)) ?_
      simp [wordVecStep, ha, hp hd List.mem_cons_self]
  exact hgen (coeffs.zip vecs) (List.replicate d 0)
    (fun p hp => hvecs p.2 (List.of_mem_zip hp).2) (by simp)

theorem natCast_getD_wordVecLinComb {q d k : ℕ} (hq : q ≠ 0) {coeffs : List ℕ}
    (vecs : List (List ℕ)) (hc : coeffs.length = k) (hv : vecs.length = k)
    (hdim : ∀ v ∈ vecs, v.length = d) {i : ℕ} (hi : i < d) :
    ((wordVecLinComb q d coeffs vecs).getD i 0 : ZMod q) =
      ∑ j : Fin k, (coeffs.getD j.val 0 : ZMod q) *
        (((vecs.getD j.val []).getD i 0 : ℕ) : ZMod q) := by
  have hstep_get (acc : List ℕ) (hd : ℕ × List ℕ) (ha : acc.length = d)
      (hh : hd.2.length = d) :
      ((wordVecStep q acc hd).getD i 0 : ZMod q) =
        (acc.getD i 0 : ZMod q) + (hd.1 : ZMod q) * ((hd.2.getD i 0 : ℕ) : ZMod q) := by
    have hs : i < (wordVecStep q acc hd).length := by simp [wordVecStep, ha, hh, hi]
    have hia : i < acc.length := ha.symm ▸ hi
    have hih : i < hd.2.length := hh.symm ▸ hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hs, List.getElem?_eq_getElem hia, List.getElem?_eq_getElem hih]
    simp only [Option.getD_some, wordVecStep, List.getElem_map, List.getElem_zip, hq, ↓reduceIte,
      ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul]
  have hgen : ∀ (pairs : List (ℕ × List ℕ)) (acc : List ℕ),
      (∀ p ∈ pairs, p.2.length = d) → acc.length = d →
      ((pairs.foldl (wordVecStep q) acc).getD i 0 : ZMod q) =
        (acc.getD i 0 : ZMod q) +
          (pairs.map fun p => (p.1 : ZMod q) * ((p.2.getD i 0 : ℕ) : ZMod q)).sum := by
    intro pairs
    induction pairs with
    | nil =>
      intro acc _ _
      simp
    | cons hd tl ih =>
      intro acc hp ha
      have hdlen : hd.2.length = d := hp hd List.mem_cons_self
      have hstep_len : (wordVecStep q acc hd).length = d := by simp [wordVecStep, ha, hdlen]
      rw [List.foldl_cons, ih _ (fun p mp => hp p (List.mem_cons_of_mem _ mp)) hstep_len]
      rw [hstep_get acc hd ha hdlen]
      simp only [List.map_cons, List.sum_cons]
      ring
  have hsum := hgen (coeffs.zip vecs) (List.replicate d 0)
    (fun p hp => hdim p.2 (List.of_mem_zip hp).2) (by simp)
  rw [show (List.replicate d 0).getD i 0 = 0 by simp [List.getD_eq_getElem?_getD, hi]] at hsum
  simp only [Nat.cast_zero, zero_add] at hsum
  rw [wordVecLinComb, hsum]
  exact List.sum_map_zip_eq_sum_fin (0 : ℕ) ([] : List ℕ) hc hv _

/-! ### Polynomial-time certificates for word operations -/

@[fun_prop] theorem computableInPolyTime_wordLinearComb₀ (P : DecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {desc : α → P.G₀.Desc} {scalars : α → List ℕ}
    {elems : α → List (List Bool)}
    (hd : ComputableInPolyTime desc enc P.G₀.encDesc)
    (hs : ComputableInPolyTime scalars enc (encList encNat))
    (he : ComputableInPolyTime elems enc (encList encBits)) :
    ComputableInPolyTime (fun a => wordLinearComb₀ P (desc a) (scalars a) (elems a))
      enc encBits := by
  obtain ⟨c, k, hlen⟩ := P.G₀.exists_length_encode_le
  let inv (a : α) (acc : List Bool) : Prop := acc ∈ Set.range (P.G₀.encode (desc a))
  have hbase : ∀ a, inv a (P.G₀.encode (desc a) 0) := fun a => ⟨0, rfl⟩
  have hstep_inv : ∀ a acc (p : ℕ × List Bool), p ∈ (scalars a).zip (elems a) → inv a acc →
      inv a (P.G₀.add (desc a, acc, P.G₀.smul (desc a, p.1, P.elem₀OrZero (desc a) p.2))) := by
    rintro a acc p _ ⟨x, rfl⟩
    rw [DecodablePairingGroupFamily.elem₀OrZero_eq_encode, P.G₀.smul_encode, P.G₀.add_encode]
    exact ⟨_, rfl⟩
  have hstep : ComputableInPolyTime
      (fun q : (P.G₀.Desc × List Bool) × (ℕ × List Bool) =>
        P.G₀.add (q.1.1, q.1.2, P.G₀.smul (q.1.1, q.2.1, P.elem₀OrZero q.1.1 q.2.2)))
      (encProd (encProd P.G₀.encDesc encBits) (encProd encNat encBits)) encBits := by
    have := P.G₀.computableInPolyTime_add
    have := P.G₀.computableInPolyTime_smul
    realize_ppt
  refine ComputableInPolyTime.foldlWith_inv (par := desc)
    (list := fun a => (scalars a).zip (elems a)) (init := fun a => P.G₀.encode (desc a) 0)
    (step := fun d acc p => P.G₀.add (d, acc, P.G₀.smul (d, p.1, P.elem₀OrZero d p.2)))
    hd (by realize_ppt) (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd) hstep inv hbase
    hstep_inv (size := fun a => c * ((P.G₀.encDesc (desc a)).length + 1) ^ k) (by growth_poly) ?_
  rintro a acc ⟨x, rfl⟩
  simpa only [encBits_apply] using hlen (desc a) x

@[fun_prop] theorem computableInPolyTime_wordVecLinComb {α : Type} {enc : α ↪ List Bool}
    {q d : α → ℕ} {coeffs : α → List ℕ} {vecs : α → List (List ℕ)}
    (hq : ComputableInPolyTime q enc encNat)
    (hd : ComputableInPolyTime d enc encUnary)
    (hc : ComputableInPolyTime coeffs enc (encList encNat))
    (hv : ComputableInPolyTime vecs enc (encList (encList encNat))) :
    ComputableInPolyTime (fun a => wordVecLinComb (q a) (d a) (coeffs a) (vecs a))
      enc (encList encNat) := by
  let inv (a : α) (acc : List ℕ) : Prop :=
    acc.length ≤ d a ∧ ∀ y ∈ acc, y ≤ q a
  have hbase : ∀ a, inv a (List.replicate (d a) 0) := fun a =>
    ⟨by simp, fun y hy => by
      rw [List.mem_replicate] at hy
      obtain ⟨_, rfl⟩ := hy
      exact Nat.zero_le _⟩
  have hstep_inv : ∀ a acc p, p ∈ (coeffs a).zip (vecs a) → inv a acc →
      inv a (wordVecStep (q a) acc p) := by
    intro a acc p _ ⟨hlen, hle⟩
    refine ⟨?_, fun y hy => ?_⟩
    · simp only [wordVecStep, List.length_map, List.length_zip]
      exact (Nat.min_le_left _ _).trans hlen
    · simp only [wordVecStep, List.mem_map] at hy
      obtain ⟨ab, -, rfl⟩ := hy
      split_ifs with hq0
      · exact Nat.zero_le _
      · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hq0)).le
  exact ComputableInPolyTime.foldlWith_inv (encA := encProd encNat (encList encNat))
    (step := wordVecStep) hq (by realize_ppt) (ComputableInPolyTime.replicate hd (.const 0))
    (by realize_ppt [wordVecStep]) inv hbase hstep_inv
    (size := fun a => d a * (2 * (encNat (q a)).length + 1)) (by growth_poly)
    fun a acc ⟨hlen, hle⟩ =>
      length_encList_le_mul encNat hlen fun y hy => length_encNat_mono (hle y hy)

/-! ### Word-level algorithms: KeyGen, Sign, Combine, Verify -/

/-- Uniform strict-PPT word key generation: samples secret exponent `sk ← sampleExp n desc` and
`dataDim n` random data-coordinate generators `g_i ← r_i • g₀`, setting `pk := sk • g₁`. -/
@[expose] noncomputable def lhsWordKeyGen (P : DecodablePairingGroupFamily) (dataDim : ℕ → ℕ)
    (n : ℕ) (desc : P.G₀.Desc) : ProbComp (LHSWordKeyPair P.G₀) := do
  let sk ← P.G₀.sampleExp n desc
  let rs ← OracleComp.replicate (dataDim n) (P.G₀.sampleExp n desc)
  let g₀Enc := P.G₀.encode desc (P.G₀.generator desc)
  let gs := rs.map (fun r => P.G₀.smul (desc, r, g₀Enc))
  let pkElem := P.G₁.toFamily.smul (desc, sk, P.G₁.encode desc (P.G₁.generator desc))
  return ⟨⟨desc, gs, pkElem⟩, sk⟩

attribute [local fun_prop] PrimeOrderGroupFamily.computableInPolyTime_smul
  PrimeOrderGroupFamily.computableInPolyTime_add
  PrimeOrderGroupFamily.computableInPolyTime_order
  PairingGroupFamily.computableInPolyTime_pairEncoded
  DecodablePairingGroupFamily.computableInPolyTime_isElem₀

theorem isPPTOn_lhsWordKeyGen (P : DecodablePairingGroupFamily) {dataDim : ℕ → ℕ}
    (hd : ComputableInPolyTime dataDim encUnary encUnary) :
    IsPPTOn (encProd encUnary P.G₀.encDesc) (encLHSWordKeyPair P.G₀)
      (fun p => lhsWordKeyGen P dataDim p.1 p.2) := by
  have _ : IsPPTOn (encProd encUnary P.G₀.encDesc) encNat (fun p => P.G₀.sampleExp p.1 p.2) :=
    P.G₀.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt)
  have _ := P.G₀.computableInPolyTime_encode_generator
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  have _ := P.G₁.computableInPolyTime_encode_generator
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  realize_ppt [lhsWordKeyGen]

/-- Query the tag random oracle on `(fid, 0), ..., (fid, m - 1)` via channel `true` with word
requests `encProd encBits encUnary (fid, j)`, truncating each reply to `limit` bits. -/
private def lhsQueryTags (fid : List Bool) (m limit : ℕ) :
    FunctionOracleComp Bool (List (List Bool)) :=
  ((List.range m).map fun j => encProd encBits encUnary (fid, j)).mapM fun q =>
    List.take limit <$> ProbOracleComp.query (true, q)

private theorem isOraclePPTOn_lhsQueryTags :
    IsOraclePPTOn (encProd encBits (encProd encUnary encUnary)) (encList encBits)
      (fun p : List Bool × ℕ × ℕ => lhsQueryTags p.1 p.2.1 p.2.2) :=
  IsOraclePPTOn.mapM_query_take true (by realize_ppt) (by realize_ppt)

/-- Word-level basis signing: query `H(fid, 0), ..., H(fid, tagDim - 1)` and sign each augmented
basis vector `⟨basis[j], e_j⟩` with `sk`. -/
def lhsWordSignBasis (P : DecodablePairingGroupFamily) (tagDim limit sk : ℕ)
    (pk : LHSWordPublicKey P.G₀) (fid : List Bool) (basis : List (List ℕ)) :
    FunctionOracleComp Bool LHSWordBasisSig :=
  (fun hElems =>
    let desc := pk.groupParameters
    let sigs := basis.zipIdx.map fun rowIdx =>
      let hRow := wordLinearComb₀ P desc rowIdx.1 pk.dataGenerators
      let hTag := P.elem₀OrZero desc (hElems.getD rowIdx.2 [])
      P.G₀.smul (desc, sk, P.G₀.add (desc, hRow, hTag))
    ⟨fid, sigs⟩) <$> lhsQueryTags fid tagDim limit

theorem isOraclePPTOn_lhsWordSignBasis (P : DecodablePairingGroupFamily) :
    IsOraclePPTOn
      (encProd encUnary (encProd encUnary (encProd encNat
        (encProd (encLHSWordPublicKey P.G₀) (encProd encBits (encList (encList encNat)))))))
      encLHSWordBasisSig
      (fun p : ℕ × ℕ × ℕ × LHSWordPublicKey P.G₀ × List Bool × List (List ℕ) =>
        lhsWordSignBasis P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  have := isOraclePPTOn_lhsQueryTags
  have := ComputableInPolyTime.zipIdx (encList encNat)
  realize_ppt [lhsWordSignBasis]

/-- Pure polynomial-time homomorphic combination of tagged vectors and `P.G₀` signatures. -/
def lhsWordCombine (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) (d m : ℕ)
    (coeffs : List ℕ) (vecs : List LHSTaggedWord) (sigs : List (List Bool)) :
    LHSTaggedWord × List Bool :=
  let q := P.G₀.order desc
  let data := wordVecLinComb q d coeffs (vecs.map LHSTaggedWord.data)
  let coeff := wordVecLinComb q m coeffs (vecs.map LHSTaggedWord.coeff)
  (⟨data, coeff⟩, wordLinearComb₀ P desc coeffs sigs)

@[fun_prop] theorem computableInPolyTime_lhsWordCombine (P : DecodablePairingGroupFamily) :
    ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ × List ℕ × List LHSTaggedWord × List (List Bool) =>
        lhsWordCombine P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      (encProd P.G₀.encDesc (encProd encUnary (encProd encUnary
        (encProd (encList encNat) (encProd (encList encLHSTaggedWord) (encList encBits))))))
      (encProd encLHSTaggedWord encBits) := by
  realize_ppt [lhsWordCombine]

/-- Word-level verification algorithm: checks well-formedness of generators, vector dimensions, and
candidate signature word, queries `H(id, 0), ..., H(id, tagDim - 1)`, and checks the pairing
equation `e(σ, g₁) = e(hashVec id vec, pk)`. -/
def lhsWordVerify (P : DecodablePairingGroupFamily) (dataDim tagDim limit : ℕ)
    (pk : LHSWordPublicKey P.G₀) (forgery : LHSWordForgery) : FunctionOracleComp Bool Bool :=
  (fun hElems =>
    let desc := pk.groupParameters
    let wellFormed := (pk.dataGenerators.length == dataDim) &&
      pk.dataGenerators.all (fun w => P.isElem₀ (desc, w)) &&
      forgery.vec.isValid dataDim tagDim &&
      P.isElem₀ (desc, forgery.signature)
    let hData := wordLinearComb₀ P desc forgery.vec.data pk.dataGenerators
    let hCoeff := wordLinearComb₀ P desc forgery.vec.coeff hElems
    let hVec := P.G₀.add (desc, hData, hCoeff)
    let g₁Enc := P.G₁.encode desc (P.G₁.generator desc)
    wellFormed &&
      decide (P.pairEncoded (desc, forgery.signature, g₁Enc) =
        P.pairEncoded (desc, hVec, pk.pkElement))) <$> lhsQueryTags forgery.id tagDim limit

theorem isOraclePPTOn_lhsWordVerify (P : DecodablePairingGroupFamily) :
    IsOraclePPTOn
      (encProd encUnary (encProd encUnary (encProd encUnary
        (encProd (encLHSWordPublicKey P.G₀) encLHSWordForgery))))
      encBool
      (fun p : ℕ × ℕ × ℕ × LHSWordPublicKey P.G₀ × LHSWordForgery =>
        lhsWordVerify P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  have := isOraclePPTOn_lhsQueryTags
  have := P.G₁.computableInPolyTime_encode_generator
    (ComputableInPolyTime.id' (encIn := P.G₀.encDesc))
  realize_ppt [lhsWordVerify, LHSTaggedWord.isValid]

/-! ### Algebraic bridges and verification correctness -/

/-- Instantiate `LinearHomomorphicSig.Params` over a `DecodablePairingGroupFamily`. -/
@[expose] def lhsParams (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc) {d m : ℕ}
    (gs : Fin d → P.G₀.Carrier desc) (H : List Bool → Fin m → P.G₀.Carrier desc) :
    Params (P.G₀.Carrier desc) (P.G₁.Carrier desc) (P.GT.Carrier desc)
      (P.G₀.order desc) d m (List Bool) where
  g := gs
  g₂ := P.G₁.generator desc
  pair := P.pair desc
  H := H

/-- Every `DecodablePairingGroupFamily` pairing is left-nondegenerate on `P.G₁.generator desc`. -/
theorem leftNondegenerate_lhsParams (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (a : P.G₀.Carrier desc) (ha : P.pair desc a (P.G₁.generator desc) = 0) : a = 0 := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  obtain ⟨γ, rfl⟩ := P.G₀.smul_generator_surjective desc a
  have hgt : γ • P.GT.generator desc = 0 := by
    rw [← P.pair_generator desc, ← LinearMap.map_smul₂, ha]
  have hγ : γ = 0 := (smul_eq_zero.mp hgt).resolve_right (P.GT.generator_ne_zero desc)
  simp [hγ]

/-- Decode `elems : List (List Bool)` into `Fin n → P.G₀.Carrier desc` with fallback `0`. -/
@[expose] def decode₀Fin (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (elems : List (List Bool)) (n : ℕ) : Fin n → P.G₀.Carrier desc :=
  fun i => (P.decode₀ desc (elems.getD i.val [])).getD 0

/-- Deterministic verification predicate parameterized by an explicit tag table `H`. -/
@[expose] def lhsVerifyPred (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d m : ℕ) (pk : LHSWordPublicKey P.G₀) (H : List Bool → Fin m → P.G₀.Carrier desc)
    (forgery : LHSWordForgery) : Bool :=
  (pk.dataGenerators.length == d) &&
    pk.dataGenerators.all (fun w => P.isElem₀ (desc, w)) &&
    forgery.vec.isValid d m &&
    P.isElem₀ (desc, forgery.signature) &&
    decide (P.pairEncoded (desc, forgery.signature, P.G₁.encode desc (P.G₁.generator desc)) =
      P.pairEncoded (desc, P.G₀.encode desc
        (hashVec (lhsParams P desc (decode₀Fin P desc pk.dataGenerators d) H)
          forgery.id (forgery.vec.toTaggedVec (P.G₀.order desc) d m)),
        pk.pkElement))

theorem lhsVerifyPred_eq_true_iff (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {d m : ℕ} (gs : Fin d → P.G₀.Carrier desc) (pkElem : P.G₁.Carrier desc)
    (H : List Bool → Fin m → P.G₀.Carrier desc) (forgery : LHSWordForgery) :
    lhsVerifyPred P desc d m ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
        P.G₁.encode desc pkElem⟩ H forgery = true ↔
      forgery.vec.isValid d m = true ∧
      ∃ σ : P.G₀.Carrier desc, P.decode₀ desc forgery.signature = some σ ∧
        Verify (lhsParams P desc gs H) pkElem forgery.id
          (forgery.vec.toTaggedVec (P.G₀.order desc) d m) σ := by
  have hlen : (List.ofFn (fun i : Fin d => P.G₀.encode desc (gs i))).length = d := by simp
  have hall : (List.ofFn (fun i : Fin d => P.G₀.encode desc (gs i))).all
      (fun w => P.isElem₀ (desc, w)) = true := by
    simp only [List.all_eq_true, List.mem_ofFn, DecodablePairingGroupFamily.isElem₀,
      DecodablePrimeOrderGroupFamily.isElem]
    rintro _ ⟨i, rfl⟩
    change (P.decode₀ desc (P.G₀.encode desc (gs i))).isSome = true
    rw [P.decode₀_encode desc (gs i), Option.isSome_some]
  have hdec : decode₀Fin P desc (List.ofFn (fun i => P.G₀.encode desc (gs i))) d = gs := by
    ext i
    simp [decode₀Fin, List.getD_eq_getElem?_getD, P.decode₀_encode desc (gs i)]
  simp only [lhsVerifyPred, hlen, beq_self_eq_true, hall, Bool.true_and, hdec, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hval, hsig⟩, hpair⟩
    obtain ⟨σ, hdecσ, hencσ⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem hsig
    change P.G₀.encode desc σ = forgery.signature at hencσ
    have hpe₁ := P.pairEncoded_encode desc σ (P.G₁.generator desc)
    have hpe₂ := P.pairEncoded_encode desc
      (hashVec (lhsParams P desc gs H) forgery.id
        (forgery.vec.toTaggedVec (P.G₀.order desc) d m)) pkElem
    rw [← hencσ, hpe₁, hpe₂, (P.GT.encode_injective desc).eq_iff] at hpair
    exact ⟨hval, σ, hdecσ, hpair⟩
  · rintro ⟨hval, σ, hdecσ, hpair⟩
    have hencσ : P.G₀.encode desc σ = forgery.signature :=
      (P.encode_eq_of_decode₀_eq_some hdecσ).symm
    have hsig : P.isElem₀ (desc, forgery.signature) = true := by
      rw [← hencσ]
      change (P.decode₀ desc (P.G₀.encode desc σ)).isSome = true
      rw [P.decode₀_encode desc σ, Option.isSome_some]
    refine ⟨⟨hval, hsig⟩, ?_⟩
    rw [← hencσ, P.pairEncoded_encode, P.pairEncoded_encode]
    exact congrArg (P.GT.encode desc) hpair

/-- Word-level stateful handler wrapping a typed `(List Bool × ℕ)` tag random oracle `reply`. -/
@[expose] noncomputable def lhsTagOracleWordHandler {Store : Type}
    (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (reply : (List Bool × ℕ) → StateT Store PMF (P.G₀.Carrier desc)) :
    Bool × List Bool → StateT Store PMF (List Bool) :=
  fun q st =>
    if q.1 then
      match (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
          (PartialDecoder.ofDecoder Decoder.unary)).decode q.2 with
      | some p => (reply p st).map (Prod.map (P.G₀.encode desc) id)
      | none => pure ([], st)
    else pure ([], st)

private theorem runWith_lhsQueryTags {Store : Type} (P : DecodablePairingGroupFamily)
    (desc : P.G₀.Desc) (xs : List ℕ) (limit : ℕ)
    (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (reply : (List Bool × ℕ) → StateT Store PMF (P.G₀.Carrier desc))
    (fid : List Bool) (state : Store) :
    ProbOracleComp.runWith (lhsTagOracleWordHandler P desc reply)
        ((xs.map fun j => encProd encBits encUnary (fid, j)).mapM fun q =>
          List.take limit <$> ProbOracleComp.query (true, q)) state =
      (OracleComp.runWith reply (xs.mapM fun j => OracleComp.query (fid, j)) state).map
        (Prod.map (List.map (P.G₀.encode desc)) _root_.id) := by
  induction xs generalizing state with
  | nil => simp [runWith_norm]
  | cons j js ih =>
    have hdec : (PartialDecoder.pair (PartialDecoder.ofDecoder Decoder.bits)
        (PartialDecoder.ofDecoder Decoder.unary)).decode (encProd encBits encUnary (fid, j)) =
        some (fid, j) :=
      PartialDecoder.decode_enc _ (fid, j)
    simp only [List.map_cons, List.mapM_cons, runWith_norm, pmf_norm, lhsTagOracleWordHandler,
      ↓reduceIte, hdec]
    refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨h, st'⟩ _ => ?_
    rw [List.take_of_length_le (hlim h), ih]
    simp only [runWith_norm, pmf_norm]

private theorem runWith_lhsQueryTags_det (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (m limit : ℕ) (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (H : List Bool → ℕ → P.G₀.Carrier desc) (fid : List Bool) :
    ProbOracleComp.runWith
        (lhsTagOracleWordHandler P desc (fun p (_ : Unit) => pure (H p.1 p.2, ())))
        (lhsQueryTags fid m limit) () =
      PMF.pure ((List.range m).map fun j => P.G₀.encode desc (H fid j), ()) := by
  have hrun := runWith_lhsQueryTags P desc (List.range m) limit hlim
    (fun p (_ : Unit) => pure (H p.1 p.2, ())) fid ()
  have hdet : ∀ (xs : List ℕ),
      OracleComp.runWith (fun p (_ : Unit) => PMF.pure (H p.1 p.2, ()))
        (xs.mapM fun j => OracleComp.query (fid, j)) () =
      PMF.pure (xs.map (H fid), ()) := by
    intro xs
    induction xs with
    | nil => simp [runWith_norm]
    | cons a l ihl =>
      simp only [List.mapM_cons, runWith_norm, pmf_norm, ihl, List.map_cons]
  rw [lhsQueryTags, hrun]
  change (OracleComp.runWith (fun p (_ : Unit) => PMF.pure (H p.1 p.2, ()))
      ((List.range m).mapM fun j => OracleComp.query (fid, j)) ()).map
      (Prod.map (List.map (P.G₀.encode desc)) _root_.id) = _
  rw [hdet, PMF.pure_map]
  simp only [Prod.map_apply, List.map_map, Function.comp_def, _root_.id_eq]

/-- Exact evaluation of `lhsWordVerify` against a deterministic tag map `H` agrees with
`lhsVerifyPred`. -/
theorem runWith_lhsWordVerify_det (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    (d : ℕ) {m limit : ℕ} (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (H : List Bool → Fin m → P.G₀.Carrier desc) (pk : LHSWordPublicKey P.G₀)
    (hpk : pk.groupParameters = desc) (forgery : LHSWordForgery) :
    ProbOracleComp.runWith (lhsTagOracleWordHandler P desc
        (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
        (lhsWordVerify P d m limit pk forgery) () =
      PMF.pure (lhsVerifyPred P desc d m pk H forgery, ()) := by
  let H' : List Bool → ℕ → P.G₀.Carrier desc :=
    fun fid j => if hj : j < m then H fid ⟨j, hj⟩ else 0
  have hq := runWith_lhsQueryTags_det P desc m limit hlim H' forgery.id
  change ProbOracleComp.runWith (lhsTagOracleWordHandler P desc
      (fun p (_ : Unit) => pure (H' p.1 p.2, ()))) (lhsWordVerify P d m limit pk forgery) () = _
  rw [lhsWordVerify, hpk, ProbOracleComp.runWith_map, hq, PMF.pure_map]
  have hlen : ((List.range m).map fun j => P.G₀.encode desc (H' forgery.id j)).length = m := by
    simp
  by_cases hwf : ((pk.dataGenerators.length == d) &&
      pk.dataGenerators.all (fun w => P.isElem₀ (desc, w)) &&
      forgery.vec.isValid d m && P.isElem₀ (desc, forgery.signature)) = true
  · have hpkLen : pk.dataGenerators.length = d := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hwf
      exact hwf.1.1.1
    have hvd : forgery.vec.data.length = d := by
      simp only [Bool.and_eq_true, LHSTaggedWord.isValid, beq_iff_eq] at hwf
      exact hwf.1.2.1
    have hvc : forgery.vec.coeff.length = m := by
      simp only [Bool.and_eq_true, LHSTaggedWord.isValid, beq_iff_eq] at hwf
      exact hwf.1.2.2
    have hdComb : wordLinearComb₀ P desc forgery.vec.data pk.dataGenerators =
        P.G₀.encode desc (∑ i : Fin d,
          (forgery.vec.toTaggedVec (P.G₀.order desc) d m).data i •
            decode₀Fin P desc pk.dataGenerators d i) :=
      wordLinearComb₀_eq P desc hvd hpkLen
    have hcComb : wordLinearComb₀ P desc forgery.vec.coeff
          ((List.range m).map fun j => P.G₀.encode desc (H' forgery.id j)) =
        P.G₀.encode desc (∑ j : Fin m,
          (forgery.vec.toTaggedVec (P.G₀.order desc) d m).coeff j • H forgery.id j) := by
      rw [wordLinearComb₀_eq P desc hvc hlen]
      refine congrArg (P.G₀.encode desc) (Finset.sum_congr rfl fun j _ => ?_)
      simp [H', j.isLt, List.getD_eq_getElem?_getD, P.decode₀_encode,
        LHSTaggedWord.toTaggedVec]
    simp only [lhsVerifyPred, hwf, Prod.map_apply, _root_.id_eq]
    rw [hdComb]
    change PMF.pure (true &&
        decide (P.pairEncoded (desc, forgery.signature, P.G₁.encode desc (P.G₁.generator desc)) =
          P.pairEncoded (desc, P.G₀.add (desc, P.G₀.encode desc (∑ i : Fin d, _),
            wordLinearComb₀ P desc forgery.vec.coeff
              ((List.range m).map fun j => P.G₀.encode desc (H' forgery.id j))),
            pk.pkElement)), ()) = _
    rw [hcComb, P.G₀.add_encode]
    rfl
  · have hwfF : ((pk.dataGenerators.length == d) &&
        pk.dataGenerators.all (fun w => P.isElem₀ (desc, w)) &&
        forgery.vec.isValid d m && P.isElem₀ (desc, forgery.signature)) = false :=
      Bool.eq_false_iff.mpr hwf
    simp [lhsVerifyPred, hwfF]

/-- Exact evaluation of `lhsWordSignBasis` against a deterministic tag map `H` agrees with
`LinearHomomorphicSig.signBasis`. -/
theorem runWith_lhsWordSignBasis_det (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {d m limit : ℕ} (sk : ℕ)
    (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (gs : Fin d → P.G₀.Carrier desc) (pkElem : P.G₁.Carrier desc)
    (H : List Bool → Fin m → P.G₀.Carrier desc) (fid : List Bool) {basis : List (List ℕ)}
    (hbasis : isValidBasis d m basis = true) :
    ProbOracleComp.runWith (lhsTagOracleWordHandler P desc
        (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
        (lhsWordSignBasis P m limit sk
          ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)), P.G₁.encode desc pkElem⟩
          fid basis) () =
      PMF.pure (⟨fid, List.ofFn fun j : Fin m =>
        P.G₀.encode desc (signBasis (lhsParams P desc gs H) (sk : ZMod (P.G₀.order desc)) fid
          (toBasis d m basis) j)⟩, ()) := by
  let H' : List Bool → ℕ → P.G₀.Carrier desc :=
    fun id j => if hj : j < m then H id ⟨j, hj⟩ else 0
  have hq := runWith_lhsQueryTags_det P desc m limit hlim H' fid
  rw [lhsWordSignBasis, ProbOracleComp.runWith_map, hq, PMF.pure_map]
  have hblen : basis.length = m := by
    simp only [isValidBasis, Bool.and_eq_true, beq_iff_eq] at hbasis
    exact hbasis.1
  have hbrow : ∀ j (hj : j < basis.length), basis[j].length = d := by
    simp only [isValidBasis, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hbasis
    intro j hj
    exact hbasis.2 basis[j] (List.getElem_mem hj)
  refine congrArg (fun l => PMF.pure ((⟨fid, l⟩ : LHSWordBasisSig), ())) ?_
  apply List.ext_getElem (by simp [hblen])
  intro j hj1 _
  have hjm : j < m := by simpa [hblen] using hj1
  have hjb : j < basis.length := hblen ▸ hjm
  have hgsLen : (List.ofFn fun i : Fin d => P.G₀.encode desc (gs i)).length = d := by simp
  have hrowLen : basis[j].length = d := hbrow j hjb
  have hrow :
      wordLinearComb₀ P desc basis[j] (List.ofFn fun i : Fin d => P.G₀.encode desc (gs i)) =
      P.G₀.encode desc (∑ i : Fin d, (basis[j].getD i.val 0 : ZMod (P.G₀.order desc)) • gs i) := by
    rw [wordLinearComb₀_eq P desc hrowLen hgsLen]
    refine congrArg (P.G₀.encode desc) (Finset.sum_congr rfl fun i _ => ?_)
    simp [List.getD_eq_getElem?_getD, P.decode₀_encode]
  have htag : P.elem₀OrZero desc
        (((List.range m).map fun r => P.G₀.encode desc (H' fid r)).getD j []) =
      P.G₀.encode desc (H fid ⟨j, hjm⟩) := by
    simp [H', hjm, List.getD_eq_getElem?_getD, DecodablePairingGroupFamily.elem₀OrZero_encode]
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, List.getElem_ofFn]
  have hrow' : wordLinearComb₀ P desc basis[j]
      (List.ofFn fun i : Fin d => P.G₀.encode desc (gs i)) =
      P.G₀.encode desc (∑ i : Fin d,
        (((basis[j].getD i.val 0 : ℕ) : ZMod (P.G₀.order desc))) • gs i) := hrow
  change P.G₀.smul (desc, sk, P.G₀.add (desc,
      wordLinearComb₀ P desc basis[j] (List.ofFn fun i : Fin d => P.G₀.encode desc (gs i)),
      P.elem₀OrZero desc (((List.range m).map fun r => P.G₀.encode desc (H' fid r)).getD j []))) =
    P.G₀.encode desc (signBasis (lhsParams P desc gs H) (sk : ZMod (P.G₀.order desc)) fid
      (toBasis d m basis) ⟨j, hjm⟩)
  rw [hrow', htag, P.G₀.add_encode, P.G₀.smul_encode]
  simp only [signBasis, sign, hashVec, lhsParams, toBasis, Pi.single_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjb, Option.getD_some]

/-- **Completeness of `lhsWordSignBasis` under `lhsWordVerify`**: every signature produced by
`lhsWordSignBasis` for a valid basis verifies under `lhsWordVerify` against `⟨basis[j], e_j⟩`. -/
theorem lhsWordSignBasis_verifies (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {d m limit sk : ℕ} (hlim : ∀ h : P.G₀.Carrier desc, (P.G₀.encode desc h).length ≤ limit)
    (gs : Fin d → P.G₀.Carrier desc) (H : List Bool → Fin m → P.G₀.Carrier desc)
    {fid : List Bool} {basis : List (List ℕ)} (hbasis : isValidBasis d m basis = true)
    {res : LHSWordBasisSig}
    (hres : (res, ()) ∈ (ProbOracleComp.runWith (lhsTagOracleWordHandler P desc
        (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
        (lhsWordSignBasis P m limit sk
          ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
            P.G₁.encode desc ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc)⟩ fid basis)
        ()).support) :
    ∀ j : Fin m,
      let vec : LHSTaggedWord :=
        ⟨basis.getD j.val [], List.ofFn fun r : Fin m => if r = j then 1 else 0⟩
      (true, ()) ∈ (ProbOracleComp.runWith (lhsTagOracleWordHandler P desc
          (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
          (lhsWordVerify P d m limit
            ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
              P.G₁.encode desc ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc)⟩
            ⟨res.id, vec, res.sigs.getD j.val []⟩) ()).support := by
  have hsign := runWith_lhsWordSignBasis_det P desc sk hlim gs
    ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc) H fid hbasis
  simp only [hsign, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hres
  obtain ⟨rfl, -⟩ := hres
  intro j
  have hblen : basis.length = m := by
    simp only [isValidBasis, Bool.and_eq_true, beq_iff_eq] at hbasis
    exact hbasis.1
  have hbrow : (basis.getD j.val []).length = d := by
    simp only [isValidBasis, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hbasis
    have hj : j.val < basis.length := hblen ▸ j.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact hbasis.2 _ (List.getElem_mem hj)
  have hval : LHSTaggedWord.isValid d m
      ⟨basis.getD j.val [], List.ofFn fun r : Fin m => if r = j then 1 else 0⟩ = true := by
    simp only [LHSTaggedWord.isValid, Bool.and_eq_true, beq_iff_eq, List.length_ofFn, and_true]
    exact hbrow
  have hsigWord : (List.ofFn fun r : Fin m => P.G₀.encode desc (signBasis (lhsParams P desc gs H)
      (sk : ZMod (P.G₀.order desc)) fid (toBasis d m basis) r)).getD j.val [] =
      P.G₀.encode desc (signBasis (lhsParams P desc gs H) (sk : ZMod (P.G₀.order desc)) fid
        (toBasis d m basis) j) := by
    simp [List.getD_eq_getElem?_getD]
  let pk : LHSWordPublicKey P.G₀ :=
    ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)),
      P.G₁.encode desc ((sk : ZMod (P.G₀.order desc)) • P.G₁.generator desc)⟩
  let vec : LHSTaggedWord :=
    ⟨basis.getD j.val [], List.ofFn fun r : Fin m => if r = j then 1 else 0⟩
  let sigsList := List.ofFn fun r : Fin m => P.G₀.encode desc (signBasis (lhsParams P desc gs H)
    (sk : ZMod (P.G₀.order desc)) fid (toBasis d m basis) r)
  have hver := runWith_lhsWordVerify_det P desc d hlim H pk rfl
    ⟨fid, vec, sigsList.getD j.val []⟩
  change (true, ()) ∈ (ProbOracleComp.runWith (lhsTagOracleWordHandler P desc
    (fun p (_ : Unit) => pure (if hj : p.2 < m then H p.1 ⟨p.2, hj⟩ else 0, ())))
    (lhsWordVerify P d m limit pk ⟨fid, vec, sigsList.getD j.val []⟩) ()).support
  rw [hver, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨Eq.symm ?_, rfl⟩
  rw [lhsVerifyPred_eq_true_iff]
  refine ⟨hval, _, by rw [hsigWord, P.decode₀_encode], ?_⟩
  have htv : (⟨basis.getD j.val [], List.ofFn fun r : Fin m => if r = j then 1 else 0⟩ :
      LHSTaggedWord).toTaggedVec (P.G₀.order desc) d m = ⟨toBasis d m basis j, Pi.single j 1⟩ := by
    ext r
    · simp [LHSTaggedWord.toTaggedVec, toBasis]
    · simp only [LHSTaggedWord.toTaggedVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        r.isLt, ↓reduceDIte, Option.getD_some, Pi.single_apply]
      by_cases hr : r = j <;> simp [hr]
  rw [htv]
  exact verify_sign (lhsParams P desc gs H) (sk : ZMod (P.G₀.order desc)) fid
    ⟨toBasis d m basis j, Pi.single j 1⟩

/-- **Homomorphic verification correctness of `lhsWordCombine`**: combining any list of
verifying `(vec, sig)` pairs with arbitrary natural-number weights produces a pair that passes
`lhsVerifyPred` (and hence `lhsWordVerify`). -/
theorem lhsWordCombine_verifies (P : DecodablePairingGroupFamily) (desc : P.G₀.Desc)
    {d m k : ℕ} (gs : Fin d → P.G₀.Carrier desc) (pkElem : P.G₁.Carrier desc)
    {H : List Bool → Fin m → P.G₀.Carrier desc} {fid : List Bool} (coeffs : List ℕ)
    (vecs : List LHSTaggedWord) (sigs : List (List Bool))
    (hc : coeffs.length = k) (hv : vecs.length = k) (hs : sigs.length = k)
    (hver : ∀ j : Fin k,
      lhsVerifyPred P desc d m
        ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)), P.G₁.encode desc pkElem⟩ H
        ⟨fid, vecs.getD j.val ⟨[], []⟩, sigs.getD j.val []⟩ = true) :
    let comb := lhsWordCombine P desc d m coeffs vecs sigs
    lhsVerifyPred P desc d m
      ⟨desc, List.ofFn (fun i => P.G₀.encode desc (gs i)), P.G₁.encode desc pkElem⟩ H
      ⟨fid, comb.1, comb.2⟩ = true := by
  have hord : P.G₀.order desc ≠ 0 := (P.G₀.prime_order desc).ne_zero
  have hvalid : ∀ j : Fin k, (vecs.getD j.val ⟨[], []⟩).data.length = d ∧
      (vecs.getD j.val ⟨[], []⟩).coeff.length = m := fun j => by
    have hvj := (lhsVerifyPred_eq_true_iff P desc gs pkElem H _).mp (hver j) |>.1
    simpa only [LHSTaggedWord.isValid, Bool.and_eq_true, beq_iff_eq] using hvj
  have hfieldLen {dim : ℕ} (f : LHSTaggedWord → List ℕ)
      (hf : ∀ j : Fin k, (f (vecs.getD j.val ⟨[], []⟩)).length = dim) :
      ∀ v ∈ vecs.map f, v.length = dim := fun _ hmv => by
    obtain ⟨_, hw, rfl⟩ := List.mem_map.mp hmv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
    simpa [List.getD_eq_getElem?_getD, hj] using hf ⟨j, hv ▸ hj⟩
  have hvd := hfieldLen LHSTaggedWord.data fun j => (hvalid j).1
  have hvc := hfieldLen LHSTaggedWord.coeff fun j => (hvalid j).2
  rw [lhsVerifyPred_eq_true_iff]
  let αFin : Fin k → ZMod (P.G₀.order desc) := fun j => (coeffs.getD j.val 0 : ZMod _)
  let vecsFin : Fin k → TaggedVec (P.G₀.order desc) d m :=
    fun j => (vecs.getD j.val ⟨[], []⟩).toTaggedVec (P.G₀.order desc) d m
  let sigsFin : Fin k → P.G₀.Carrier desc :=
    fun j => (P.decode₀ desc (sigs.getD j.val [])).getD 0
  refine ⟨?_, combine αFin sigsFin, ?_, ?_⟩
  · simp [lhsWordCombine, LHSTaggedWord.isValid,
      length_wordVecLinComb _ coeffs hvd,
      length_wordVecLinComb _ coeffs hvc]
  · simp only [lhsWordCombine, wordLinearComb₀_eq P desc hc hs, P.decode₀_encode]
    rfl
  · have htvComb : ((lhsWordCombine P desc d m coeffs vecs sigs).1.toTaggedVec
        (P.G₀.order desc) d m) = combineVec αFin vecsFin := by
      have hcoord (dim : ℕ) (f : LHSTaggedWord → List ℕ)
          (hf : ∀ v ∈ vecs.map f, v.length = dim) (r : Fin dim) :
          ((wordVecLinComb (P.G₀.order desc) dim coeffs (vecs.map f)).getD r.val 0 :
            ZMod (P.G₀.order desc)) =
          ∑ j : Fin k, αFin j * (f (vecs.getD j.val ⟨[], []⟩) |>.getD r.val 0 :
            ZMod (P.G₀.order desc)) := by
        rw [natCast_getD_wordVecLinComb hord (vecs.map f) hc (by simp [hv]) hf r.isLt]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hm : (vecs.map f).getD j.val [] = f (vecs.getD j.val ⟨[], []⟩) := by
          simp [List.getD_eq_getElem?_getD, show j.val < vecs.length from hv ▸ j.isLt]
        rw [hm]
      ext r
      · simpa only [lhsWordCombine, LHSTaggedWord.toTaggedVec, combineVec, vecsFin] using
          hcoord d LHSTaggedWord.data hvd r
      · simpa only [lhsWordCombine, LHSTaggedWord.toTaggedVec, combineVec, vecsFin] using
          hcoord m LHSTaggedWord.coeff hvc r
    rw [htvComb]
    refine verify_combine αFin vecsFin sigsFin fun j => ?_
    obtain ⟨_, σj, hdecj, hverj⟩ := (lhsVerifyPred_eq_true_iff P desc gs pkElem H _).mp (hver j)
    dsimp only [sigsFin, vecsFin]
    rw [hdecj]
    exact hverj

end Cslib.Crypto.LinearHomomorphicSig
