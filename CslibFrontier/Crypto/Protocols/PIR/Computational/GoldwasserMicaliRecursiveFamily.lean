/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Family
public import CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicali.Asymptotics

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Growing Recursive Goldwasser–Micali cPIR Families (Step Toward Kushilevitz–Ostrovsky 1997)

Growing-database `d`-dimensional recursive single-server computational Private Information Retrieval
(cPIR) family over Goldwasser–Micali encryption, as a step toward [KushilevitzOstrovsky1997]
Section 3.2 (tracked under #12909; see also [KatzLindell2020], Section 15.4.4; not a
verified/registered `CslibFrontierResults/` endpoint). At security parameter `n`, the database is a
flat bit string of `N n = s n ^ d` bits, viewed as a `d`-dimensional hypercube of side `s n`
through the little-endian digit equivalence `finFunctionFinEquiv`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveFamily`: the growing recursive family over
  flat indices `Fin (s n ^ d)`.
* `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveEncodeWord`: the polynomial-time plaintext
  encoder (concatenated one-hot vectors of the base-`s n` digits of a binary index).
* `Cslib.Crypto.Protocols.PIR.Computational.gmRecAnswerWord`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecReconstructWord`: word-level server answer and
  client reconstruction.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmRecursiveFamily_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrect_gmRecursiveFamily_textbook`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmRecursiveFamily_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmRecursiveFamily_textbook`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmRecursiveFamily_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmRecursiveFamily_textbook`: correctness,
  adaptive chosen-index privacy from `QuadraticResiduosityHard`, and explicit communication.
* `Cslib.Crypto.Protocols.PIR.Computational.isPPTOn_query_gmRecursiveFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_answer_gmRecursiveFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_reconstruct_gmRecursiveFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.isEfficient_gmRecursiveFamily`: honest-party
  efficiency for every fixed dimension `d`.
* `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveFamily_blum_sublinear`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveFamily_textbook_sublinear`: with fixed
  dimension `2 * m` and side `recursiveSide m a n`, simultaneous correctness, chosen-index privacy,
  efficiency, `O(N ^ (1 / m))` communication, and eventual strict sublinearity `B n < N n`.

## Scope and modeling boundaries

* **Fixed dimension (`O(N ^ (1 / m))` vs. growing `d`)**: The dimension `d` is fixed independently
  of `n`; efficiency proofs proceed by induction on `d` and polynomial bounds depend on `d`. At
  `d = 2 * m`, `gmRecursiveFamily_blum_sublinear` and `gmRecursiveFamily_textbook_sublinear` yield
  `O(N ^ (1 / m))` communication (strictly sublinear Big-O exponent `1 / m ≤ 1 / 2` for `m ≥ 2`,
  and linear `O(N)` with a separate eventual `B n < N n` conjunct at `m = 1`), rather than
  [KushilevitzOstrovsky1997] Section 3.2's growing-`d` `2 ^ O(√(log N · log log N))` bound.
* **Modulus generator & QR assumption (#5293 §3, #5578)**: Theorems are parameterized by a
  caller-supplied modulus generator `gen : ℕ → ProbComp ModulusDesc` (native prime-pair generation
  remains open under #5293 §3) under `QuadraticResiduosityHard` (whose `[KatzLindell2020]` locator
  remains unverified under #5578).
* **Uniform privacy model**: `SingleServerCPIRFamily.IsChosenIndexPrivate` quantifies over uniform
  strict-PPT two-stage adversaries against `encFinNat`, rather than [KushilevitzOstrovsky1997]'s
  non-uniform circuit privacy model.
* **Source locators**: Full proceedings text of [KushilevitzOstrovsky1997] was not locally
  inspected (`manual/sources.md#kushilevitzostrovsky1997`); exact internal theorem numbers are not
  claimed verbatim.

## References

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373, Section 3.2 (exact internal theorem numbering not verified against proceedings PDF).
* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 15.4.4.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

private theorem listRange_eq_map_finRange (n : ℕ) :
    List.range n = (List.finRange n).map Fin.val :=
  List.ext_getElem (by simp) (by simp)

/-- The growing recursive Goldwasser–Micali family over flat indices `Fin (s n ^ d)`. -/
@[expose] noncomputable def gmRecursiveFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (d : ℕ) (s : ℕ → ℕ) : SingleServerCPIRFamily (fun n => Fin (s n ^ d)) :=
  SingleServerCPIRFamily.ofSeq fun n => (gmRecursiveCPIR keyGen d (s n)).comap
    (fun i => finFunctionFinEquiv.symm i) (fun x idx => x (finFunctionFinEquiv idx)) id

/-- Plaintext encoder: the concatenated one-hot vectors of the base-`s n` digits. -/
@[expose] def gmRecursiveEncodeWord (d : ℕ) (s : ℕ → ℕ) (n : ℕ) (w : List Bool) : List Bool :=
  (List.range d).flatMap fun k => oneHotNat (s n) (ofBits w / s n ^ k % s n)

private theorem multiOneHotBits_finFunctionFinEquiv_symm (d : ℕ) (s : ℕ → ℕ) (n : ℕ)
    (i : Fin (s n ^ d)) :
    multiOneHotBits (finFunctionFinEquiv.symm i) =
      gmRecursiveEncodeWord d s n (encFinNat (s n ^ d) i) := by
  simp only [multiOneHotBits, gmRecursiveEncodeWord, encFinNat_apply, ofBits_encNat,
    oneHotBits_eq_oneHotNat, finFunctionFinEquiv_symm_apply_val, listRange_eq_map_finRange,
    List.flatMap_map]

private theorem length_gmRecursiveEncodeWord (d : ℕ) (s : ℕ → ℕ) (n : ℕ) (w : List Bool) :
    (gmRecursiveEncodeWord d s n w).length = d * s n := by
  simp [gmRecursiveEncodeWord, List.length_flatMap]

private theorem computableInPolyTime_gmRecursiveEncodeWord (d : ℕ) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => gmRecursiveEncodeWord d s p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have hsU : ComputableInPolyTime (fun p : ℕ × List Bool => s p.1)
      (encProd encUnary encBits) encUnary := by
    realize_ppt
  have hsNat : ComputableInPolyTime (fun p : ℕ × List Bool => s p.1)
      (encProd encUnary encBits) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hsU
  have hk : ∀ k ∈ List.range d, ComputableInPolyTime
      (fun p : ℕ × List Bool => oneHotNat (s p.1) (ofBits p.2 / s p.1 ^ k % s p.1))
      (encProd encUnary encBits) (encList encBool) := fun k _ => by
    have hpow : ComputableInPolyTime (fun p : ℕ × List Bool => s p.1 ^ k)
        (encProd encUnary encBits) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by realize_ppt)
    have hidx : ComputableInPolyTime (fun p : ℕ × List Bool => ofBits p.2 / s p.1 ^ k % s p.1)
        (encProd encUnary encBits) encNat := by
      realize_ppt
    exact (bits_encList_polyTime encBool).1.comp
      (computableInPolyTime_oneHotNat hsU hidx)
  exact (bits_encList_polyTime encBool).2.comp (ComputableInPolyTime.flatMapConst _ hk)

/-! ### Correctness, Privacy and Communication -/

section Guarantees

variable {gen : ℕ → ProbComp ModulusDesc}

/-- The server query of `gmRecursiveFamily` is the public-key ciphertext query on the encoded
flat index. -/
theorem eval_serverQuery_gmRecursiveFamily (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (d : ℕ) (s : ℕ → ℕ) (n : ℕ) (i : Fin (s n ^ d)) :
    ProbComp.eval ((gmRecursiveFamily keyGen d s).serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord n
        (gmRecursiveEncodeWord d s n (encFinNat (s n ^ d) i))) := by
  rw [gmRecursiveFamily, SingleServerCPIRFamily.serverQuery_ofSeq,
    SingleServerCPIR.serverQuery_comap, ← multiOneHotBits_finFunctionFinEquiv_symm]
  exact eval_serverQuery_gmRecursiveCPIR keyGen d (s n) n _

private theorem proj_embed (d : ℕ) (s : ℕ) (x : Fin (s ^ d) → Bool) (i : Fin (s ^ d)) :
    id ((fun x idx => x (finFunctionFinEquiv idx)) x ((fun i => finFunctionFinEquiv.symm i) i)) =
      x i := by
  simp

/-- **Perfect correctness of `gmRecursiveFamily` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmRecursiveFamily_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc)
    (d : ℕ) (s : ℕ → ℕ) : (gmRecursiveFamily (GoldwasserMicali.keyGen gen) d s).IsCorrect :=
  SingleServerCPIRFamily.isCorrect_ofSeq fun n =>
    (isCorrect_gmRecursiveCPIR_keyGen gen d (s n)).comap (proj_embed d (s n))

/-- **Perfect correctness of `gmRecursiveFamily` under `blumKeyGen`** whenever `gen` draws Blum
moduli. -/
theorem isCorrect_gmRecursiveFamily_blum
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (d : ℕ) (s : ℕ → ℕ) : (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) d s).IsCorrect :=
  SingleServerCPIRFamily.isCorrect_ofSeq fun n =>
    (isCorrect_gmRecursiveCPIR_blum hblum d (s n)).comap (proj_embed d (s n))

/-- **`1 / 2 ^ n`-statistical correctness of `gmRecursiveFamily` under `textbookKeyGen`**. -/
theorem isStatCorrect_gmRecursiveFamily_textbook (gen : ℕ → ProbComp ModulusDesc)
    (d : ℕ) (s : ℕ → ℕ) :
    (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) d s).IsStatCorrect
      (fun n => 1 / 2 ^ n) :=
  SingleServerCPIRFamily.isStatCorrect_ofSeq (δs := fun _ n => 1 / 2 ^ n) fun n =>
    (isStatCorrect_gmRecursiveCPIR_textbook gen d (s n)).comap (proj_embed d (s n))

/-- Growing-family adaptive chosen-index privacy step toward #12909 for `gmRecursiveFamily` under
`blumKeyGen` (after [KushilevitzOstrovsky1997], Section 3.2; parameterized by a modulus generator
`gen` under `QuadraticResiduosityHard` without any prime-size upper bound, #5293 §3 / #5578;
uniform strict-PPT privacy model). -/
theorem isChosenIndexPrivate_gmRecursiveFamily_blum
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d : ℕ) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) d s).IsChosenIndexPrivate
      (fun n => encFinNat (s n ^ d)) :=
  SingleServerCPIRFamily.indcpaOn_chosenIndexPrivate_family
    (GoldwasserMicali.indcpaOn_validBoundedWords_blumGoldwasserMicali hblum hsize hQR
      (maxLen := fun n => d * s n) (by realize_ppt))
    (computableInPolyTime_gmRecursiveEncodeWord d hs)
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords, length_gmRecursiveEncodeWord])
    (eval_serverQuery_gmRecursiveFamily _ d s)

/-- Growing-family adaptive chosen-index privacy step toward #12909 for `gmRecursiveFamily` under
`textbookKeyGen` (after [KushilevitzOstrovsky1997], Section 3.2; parameterized by a modulus
generator `gen` under `QuadraticResiduosityHard` with no Blum restriction or prime-size upper
bound, #5293 §3 / #5578; uniform strict-PPT privacy model). -/
theorem isChosenIndexPrivate_gmRecursiveFamily_textbook
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d : ℕ) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) d s).IsChosenIndexPrivate
      (fun n => encFinNat (s n ^ d)) :=
  SingleServerCPIRFamily.indcpaOn_chosenIndexPrivate_family
    (GoldwasserMicali.indcpaOn_validBoundedWords_textbookGoldwasserMicali hsize hQR
      (maxLen := fun n => d * s n) (by realize_ppt))
    (computableInPolyTime_gmRecursiveEncodeWord d hs)
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords, length_gmRecursiveEncodeWord])
    (eval_serverQuery_gmRecursiveFamily _ d s)

/-- **Communication bound of `gmRecursiveFamily` under `blumKeyGen`**. -/
theorem hasCommBound_gmRecursiveFamily_blum {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (d : ℕ) (s : ℕ → ℕ) :
    (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) d s).HasCommBound
      (fun n => gmRecursiveWireBound d (s n) (sizeBound n)) :=
  SingleServerCPIRFamily.hasCommBound_ofSeq
    (Bs := fun n k => gmRecursiveWireBound d (s n) (sizeBound k)) fun n =>
      (hasCommBound_gmRecursiveCPIR_blum hupper d (s n)).comap

/-- **Communication bound of `gmRecursiveFamily` under `textbookKeyGen`**. -/
theorem hasCommBound_gmRecursiveFamily_textbook {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (d : ℕ) (s : ℕ → ℕ) :
    (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) d s).HasCommBound
      (fun n => gmRecursiveWireBound d (s n) (sizeBound n)) :=
  SingleServerCPIRFamily.hasCommBound_ofSeq
    (Bs := fun n k => gmRecursiveWireBound d (s n) (sizeBound k)) fun n =>
      (hasCommBound_gmRecursiveCPIR_textbook hupper d (s n)).comap

end Guarantees

/-! ### Polynomial Side Length -/

/-- The side length `recursiveSide m a` is unary polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_recursiveSide (m a : ℕ) :
    ComputableInPolyTime (recursiveSide m a) encUnary encUnary := by
  realize_ppt [recursiveSide]

/-! ### Honest-Party Efficiency -/

/-- Query generation of `gmRecursiveFamily` is uniform strict PPT whenever key generation is and
the side length is unary polynomial-time. -/
theorem isPPTOn_query_gmRecursiveFamily {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hkey : IsPPTOn encUnary (encProd encBits encBits) keyGen) (d : ℕ) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    IsPPTOn (encSigma encUnary fun n => encFinNat (s n ^ d)) (encProd encBits encBits)
      (fun ⟨n, i⟩ => (gmRecursiveFamily keyGen d s).query n i) := by
  have _ := computableInPolyTime_gmRecursiveEncodeWord d hs
  have hprog : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun (⟨n, w⟩ : ℕ × List Bool) => do
        let keys ← keyGen n
        let ct ← GoldwasserMicali.encryptWord n keys.1 (gmRecursiveEncodeWord d s n w)
        return (keys.2, encProd encBits encBits (keys.1, ct))) := by
    have hbit := GoldwasserMicali.isPPTOn_encryptWord
    change IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun ⟨n, pk, bits⟩ => GoldwasserMicali.encryptWord n pk bits) at hbit
    realize_ppt
  have hview : ComputableInPolyTime (fun (x : Σ n, Fin (s n ^ d)) => (x.1, encNat x.2.val))
      (encSigma encUnary fun n => encFinNat (s n ^ d)) (encProd encUnary encBits) :=
    ComputableInPolyTime.sigmaView encUnary encBits (enc := fun n => encFinNat (s n ^ d))
      (fun _ (i : Fin _) => encNat i.val) fun _ _ => rfl
  refine (hprog.preprocess hview).congr fun ⟨n, i⟩ => ?_
  dsimp only [gmRecursiveFamily]
  simp only [SingleServerCPIRFamily.query_ofSeq, SingleServerCPIR.query_comap, gmRecursiveCPIR,
    multiOneHotBits_finFunctionFinEquiv_symm, encFinNat_apply]

/-- Word-level recursive reconstruction on a raw answer string `bs` of length `L ^ d`: decrypt
the `L`-bit ciphertext assembled from the `L` recursively reconstructed sub-blocks. -/
@[expose] def gmRecReconstructWord (p q L : ℕ) : ℕ → List Bool → Bool
  | 0, bs => bs.headD false
  | d + 1, bs => GoldwasserMicali.decryptNat p q
      (ofBits ((List.range L).map fun ℓ =>
        gmRecReconstructWord p q L d ((bs.drop (ℓ * L ^ d)).take (L ^ d))))

/-- `gmRecReconstruct` on an unflattened answer is the word-level `gmRecReconstructWord`. -/
theorem gmRecReconstruct_unflattenAnswer (p q L : ℕ) :
    ∀ (d : ℕ) (bs : List Bool),
      gmRecReconstruct p q L d (unflattenAnswer L d bs) = gmRecReconstructWord p q L d bs
  | 0, bs => rfl
  | d + 1, bs => by
    simp only [gmRecReconstruct, gmRecReconstructWord, ← ofBits_eq_lsbValue,
      listRange_eq_map_finRange, List.map_map, List.ofFn_eq_map]
    congr 3
    funext ℓ
    rw [Function.comp_apply, ← gmRecReconstruct_unflattenAnswer p q L d]
    congr 1

private structure GMRecReconstructInput where
  p : ℕ
  q : ℕ
  L : ℕ
  bs : List Bool

private enc_structure encGMRecReconstructInput : GMRecReconstructInput where
  p : encNat, q : encNat, L : encUnary, bs : encBits

/-- Word-level recursive reconstruction is polynomial-time for every fixed depth `d`. -/
private theorem computableInPolyTime_gmRecReconstructWord (d : ℕ) :
    ComputableInPolyTime (fun x : GMRecReconstructInput =>
        gmRecReconstructWord x.p x.q x.L d x.bs)
      encGMRecReconstructInput encBool := by
  induction d with
  | zero =>
    simp only [gmRecReconstructWord]
    realize_ppt
  | succ d ih =>
    simp only [gmRecReconstructWord]
    have hchunk : ComputableInPolyTime
        (fun p : GMRecReconstructInput × ℕ =>
          GMRecReconstructInput.mk p.1.p p.1.q p.1.L
            ((p.1.bs.drop (p.2 * p.1.L ^ d)).take (p.1.L ^ d)))
        (encProd encGMRecReconstructInput encUnary) encGMRecReconstructInput := by
      realize_ppt
    have hrange : ComputableInPolyTime (fun x : GMRecReconstructInput => List.range x.L)
        encGMRecReconstructInput (encList encUnary) := by
      realize_ppt
    have hmap := ComputableInPolyTime.mapWithInput
      (f := fun (x : GMRecReconstructInput) (ℓ : ℕ) =>
        gmRecReconstructWord x.p x.q x.L d ((x.bs.drop (ℓ * x.L ^ d)).take (x.L ^ d)))
      hrange (ih.comp hchunk)
    exact GoldwasserMicali.computableInPolyTime_decryptNat (by realize_ppt) (by realize_ppt)
      (ComputableInPolyTime.bitsToNat.comp ((bits_encList_polyTime encBool).2.comp hmap))

/-- Client reconstruction of `gmRecursiveFamily` is polynomial-time on `(1ⁿ, index, state,
answer)` for every fixed dimension `d`. -/
theorem computableInPolyTime_reconstruct_gmRecursiveFamily
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d : ℕ) (s : ℕ → ℕ) :
    ComputableInPolyTime (fun (x : Σ n, Fin (s n ^ d) × List Bool × List Bool) =>
        let (i, sk, ans) := x.2
        encBool ((gmRecursiveFamily keyGen d s).reconstruct x.1 i sk ans))
      (encSigma encUnary fun n => encProd (encFinNat (s n ^ d)) (encProd encBits encBits))
      encBits := by
  let E := encProd encUnary (encProd encNat (encProd encBits encBits))
  have hview := ComputableInPolyTime.sigmaView encUnary (encProd encNat (encProd encBits encBits))
    (enc := fun n => encProd (encFinNat (s n ^ d)) (encProd encBits encBits))
    (fun _ (i, sk, ans) => (i.val, sk, ans)) fun _ _ => rfl
  have hkeys : ComputableInPolyTime (fun (⟨_, _, sk, ans⟩ : ℕ × ℕ × List Bool × List Bool) =>
      GMRecReconstructInput.mk (ofBits (undelimit sk)) (ofBits (dropDelimited sk))
        (ofBits (undelimit sk) * ofBits (dropDelimited sk)).size ans)
      E encGMRecReconstructInput := by
    have _ : ComputableInPolyTime (fun ⟨_, _, sk, _⟩ => ofBits (undelimit sk)) E encNat :=
      ComputableInPolyTime.bitsToNat.comp (ComputableInPolyTime.undelimit.comp (by realize_ppt))
    have _ : ComputableInPolyTime (fun ⟨_, _, sk, _⟩ => ofBits (dropDelimited sk)) E encNat :=
      ComputableInPolyTime.bitsToNat.comp
        (ComputableInPolyTime.dropDelimited.comp (by realize_ppt))
    realize_ppt
  have hall := ComputableInPolyTime.encoding_comp
    (((computableInPolyTime_gmRecReconstructWord d).comp hkeys).comp hview)
  convert hall using 2 with ⟨n, i, sk, ans⟩
  exact congrArg encBool (by
    simp only [gmRecursiveFamily, SingleServerCPIRFamily.reconstruct_ofSeq,
      SingleServerCPIR.reconstruct_comap, gmRecursiveCPIR, id_eq]
    exact gmRecReconstruct_unflattenAnswer _ _ _ d _)

/-- Word-level recursive server answer on modulus `N`, ciphertext width `L`, side `s`, depth
`d`, little-endian flat database `db` of length `s ^ d`, and flat ciphertext list `cts`: fold the
first coordinate homomorphically into `s ^ d` ciphertexts, then recurse on each of their `L` bit
planes. -/
@[expose] def gmRecAnswerWord (N L s : ℕ) : ℕ → List Bool → List ℕ → List Bool
  | 0, db, _ => [db.headD false]
  | d + 1, db, cts => (List.range L).flatMap fun ℓ =>
      gmRecAnswerWord N L s d
        ((List.range (s ^ d)).map fun t =>
          (gmHomDotNat N ((db.drop (t * s)).take s) (cts.take s)).testBit ℓ)
        (cts.drop s)

private theorem val_finFunctionFinEquiv_cons {d s : ℕ} (j : Fin s) (tail : Fin d → Fin s) :
    (finFunctionFinEquiv (Fin.cons j tail : Fin (d + 1) → Fin s)).val =
      j.val + s * (finFunctionFinEquiv tail).val := by
  simp only [finFunctionFinEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The flattened recursive answer is the word-level `gmRecAnswerWord` on any little-endian
flat database and flat ciphertext list matching the hypercube database and coordinate queries. -/
theorem flattenAnswer_gmRecAnswer (N L s : ℕ) :
    ∀ (d : ℕ) (x : (Fin d → Fin s) → Bool) (db : List Bool) (cts : List ℕ)
      (q : Fin d → List ℕ), db.length = s ^ d →
      (∀ idx, x idx = db.getD (finFunctionFinEquiv idx).val false) →
      (∀ m : Fin d, q m = (cts.drop (m.val * s)).take s) →
      flattenAnswer L d (gmRecAnswer N L s d x q) = gmRecAnswerWord N L s d db cts
  | 0, x, db, cts, q, _, hx, _ => by
    have h0 : (finFunctionFinEquiv (Fin.elim0 : Fin 0 → Fin s)).val = 0 := by simp
    simp only [flattenAnswer, gmRecAnswer, gmRecAnswerWord, hx, h0]
    cases db <;> rfl
  | d + 1, x, db, cts, q, hlen, hx, hq => by
    simp only [flattenAnswer, gmRecAnswerWord, listRange_eq_map_finRange L, List.flatMap_map]
    congr 1
    funext ℓ
    have hrec : (fun g => gmRecAnswer N L s (d + 1) x q (Fin.cons ℓ g)) =
        gmRecAnswer N L s d (fun tail =>
          (gmHomDotNat N (List.ofFn fun j => x (Fin.cons j tail)) (q 0)).testBit ℓ.val)
          (Fin.tail q) := by
      funext g
      simp [gmRecAnswer]
    rw [hrec]
    refine flattenAnswer_gmRecAnswer N L s d _ _ _ _ (by simp) (fun tail => ?_) (fun m => ?_)
    · have ht := (finFunctionFinEquiv tail).isLt
      have hts : (finFunctionFinEquiv tail).val * s + s ≤ db.length := by
        rw [hlen, pow_succ]
        nlinarith
      rw [List.getD_eq_getElem _ _
        (by simp only [List.length_map, List.length_range]; exact ht)]
      simp only [List.getElem_map, List.getElem_range, hq 0, Fin.val_zero, zero_mul, List.drop_zero]
      congr 2
      apply List.ext_getElem
        (by
          simp only [List.length_ofFn, List.length_take, List.length_drop]
          omega)
      intro j h₁ h₂
      have hj : j < s := by simpa only [List.length_ofFn] using h₁
      rw [List.getElem_ofFn, hx, val_finFunctionFinEquiv_cons,
        List.getD_eq_getElem _ _ (by dsimp only; nlinarith)]
      simp only [List.getElem_take, List.getElem_drop]
      congr 1
      ring
    · simp only [Fin.tail, hq m.succ, Fin.val_succ, List.drop_drop]
      congr 2
      ring

/-- The server answer of `gmRecursiveFamily` is `gmRecAnswerWord` on the flattened database. -/
theorem answer_gmRecursiveFamily (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d : ℕ)
    (s : ℕ → ℕ) (n : ℕ) (x : Fin (s n ^ d) → Bool) (q : List Bool) :
    (gmRecursiveFamily keyGen d s).answer n x q =
      gmRecAnswerWord (ofBits (undelimit (undelimit q))) (ofBits (undelimit (undelimit q))).size
        (s n) d (List.ofFn x) ((frames (dropDelimited q)).map ofBits) := by
  simp only [gmRecursiveFamily, SingleServerCPIRFamily.answer_ofSeq, SingleServerCPIR.answer_comap,
    gmRecursiveCPIR]
  refine flattenAnswer_gmRecAnswer _ _ _ d _ _ _ _ (by simp) (fun idx => ?_) (fun _ => rfl)
  rw [List.getD_eq_getElem _ _
    (by simp only [List.length_ofFn]; exact (finFunctionFinEquiv idx).isLt), List.getElem_ofFn]

private structure GMRecAnswerInput where
  N : ℕ
  L : ℕ
  s : ℕ
  db : List Bool
  cts : List ℕ

private enc_structure encGMRecAnswerInput : GMRecAnswerInput where
  N : encNat, L : encUnary, s : encUnary, db : (encList encBool), cts : (encList encNat)

/-- Word-level recursive server answer is polynomial-time for every fixed depth `d`. -/
private theorem computableInPolyTime_gmRecAnswerWord (d : ℕ) :
    ComputableInPolyTime (fun x : GMRecAnswerInput =>
        gmRecAnswerWord x.N x.L x.s d x.db x.cts)
      encGMRecAnswerInput (encList encBool) := by
  induction d with
  | zero =>
    simp only [gmRecAnswerWord]
    realize_ppt
  | succ d ih =>
    simp only [gmRecAnswerWord]
    let step (x : GMRecAnswerInput) (ℓ t : ℕ) : Bool :=
      (gmHomDotNat x.N ((x.db.drop (t * x.s)).take x.s) (x.cts.take x.s)).testBit ℓ
    have hbit : ComputableInPolyTime (fun p : (GMRecAnswerInput × ℕ) × ℕ => step p.1.1 p.1.2 p.2)
        (encProd (encProd encGMRecAnswerInput encUnary) encUnary) encBool :=
      ComputableInPolyTime.binary_testBit
        (computableInPolyTime_gmHomDotNat (by realize_ppt)
          (ComputableInPolyTime.listTakeWithInput
            (ComputableInPolyTime.listDropWithInput (by realize_ppt) (by realize_ppt))
            (by realize_ppt))
          (ComputableInPolyTime.listTakeWithInput (by realize_ppt) (by realize_ppt)))
        (by realize_ppt)
    have hrangeD : ComputableInPolyTime (fun p : GMRecAnswerInput × ℕ => List.range (p.1.s ^ d))
        (encProd encGMRecAnswerInput encUnary) (encList encUnary) := by realize_ppt
    have hplane := ComputableInPolyTime.mapWithInput
      (f := fun p : GMRecAnswerInput × ℕ => step p.1 p.2) hrangeD hbit
    have hdrop : ComputableInPolyTime (fun p : GMRecAnswerInput × ℕ => p.1.cts.drop p.1.s)
        (encProd encGMRecAnswerInput encUnary) (encList encNat) :=
      ComputableInPolyTime.listDropWithInput (by realize_ppt) (by realize_ppt)
    have hnext : ComputableInPolyTime (fun p : GMRecAnswerInput × ℕ =>
          GMRecAnswerInput.mk p.1.N p.1.L p.1.s ((List.range (p.1.s ^ d)).map (step p.1 p.2))
            (p.1.cts.drop p.1.s))
        (encProd encGMRecAnswerInput encUnary) encGMRecAnswerInput := by realize_ppt
    have hrangeL : ComputableInPolyTime (fun x : GMRecAnswerInput => List.range x.L)
        encGMRecAnswerInput (encList encUnary) := by realize_ppt
    exact ComputableInPolyTime.flatMapWithInput hrangeL
      (show ComputableInPolyTime
        (fun p : GMRecAnswerInput × ℕ => gmRecAnswerWord p.1.N p.1.L p.1.s d
          ((List.range (p.1.s ^ d)).map (step p.1 p.2)) (p.1.cts.drop p.1.s)) _ _
        from ih.comp hnext)

/-- **Polynomial-time server answer of `gmRecursiveFamily`** on `(1ⁿ, database, query)` for every
fixed dimension `d`, with the database encoded in canonical index order by `encFinFn`. -/
theorem computableInPolyTime_answer_gmRecursiveFamily
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d : ℕ) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun (x : Σ n, (Fin (s n ^ d) → Bool) × List Bool) =>
        (gmRecursiveFamily keyGen d s).answer x.1 x.2.1 x.2.2)
      (encSigma encUnary fun n => encProd (encFinFn (s n ^ d) encBool) encBits) encBits := by
  let E := encProd encUnary (encProd (encList encBool) encBits)
  have hview := ComputableInPolyTime.sigmaView (β := fun n => (Fin (s n ^ d) → Bool) × List Bool)
    (enc := fun n => encProd (encFinFn (s n ^ d) encBool) encBits) encUnary
    (encProd (encList encBool) encBits) (fun _ p => (List.ofFn p.1, p.2)) fun _ _ => rfl
  have hN : ComputableInPolyTime
      (fun (⟨_, _, q⟩ : ℕ × List Bool × List Bool) => ofBits (undelimit (undelimit q)))
      E encNat :=
    ComputableInPolyTime.bitsToNat.comp
      (ComputableInPolyTime.undelimit.comp (ComputableInPolyTime.undelimit.comp (by realize_ppt)))
  have hframes : ComputableInPolyTime
      (fun (⟨_, _, q⟩ : ℕ × List Bool × List Bool) => (frames (dropDelimited q)).map ofBits)
      E (encList encNat) := by
    realize_ppt
  have hin : ComputableInPolyTime (fun (⟨n, db, q⟩ : ℕ × List Bool × List Bool) =>
      GMRecAnswerInput.mk (ofBits (undelimit (undelimit q)))
        (ofBits (undelimit (undelimit q))).size (s n) db ((frames (dropDelimited q)).map ofBits))
      E encGMRecAnswerInput := by
    realize_ppt
  have h := (bits_encList_polyTime encBool).2.comp
    (((computableInPolyTime_gmRecAnswerWord d).comp hin).comp hview)
  convert h using 2 with ⟨n, x, q⟩
  exact answer_gmRecursiveFamily keyGen d s n x q

/-- **Honest-party efficiency of `gmRecursiveFamily`** for every fixed dimension `d`: strict-PPT
query generation (given strict-PPT key generation), and polynomial-time answer and
reconstruction, for every unary polynomial-time side length `s`. -/
theorem isEfficient_gmRecursiveFamily {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    (hkey : IsPPTOn encUnary (encProd encBits encBits) keyGen) (d : ℕ) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    (gmRecursiveFamily keyGen d s).IsEfficient (fun n => encFinNat (s n ^ d))
      (fun n => encFinFn (s n ^ d) encBool) (fun _ => encBool) where
  query_isPPT := isPPTOn_query_gmRecursiveFamily hkey d hs
  answer_polyTime := computableInPolyTime_answer_gmRecursiveFamily keyGen d hs
  reconstruct_polyTime := computableInPolyTime_reconstruct_gmRecursiveFamily keyGen d s

/-! ### Headline Step: Simultaneous Security, Sublinearity and Efficiency -/

/-- Growing-family simultaneous correctness, privacy, efficiency, and `O(N ^ (1 / m))`
communication step toward #12909 under `blumKeyGen` (after [KushilevitzOstrovsky1997], Section 3.2;
fixed dimension `2 * m` rather than growing `d`; parameterized by a strict-PPT Blum-modulus sampler
`gen` under `QuadraticResiduosityHard`, #5293 §3 / #5578; uniform strict-PPT privacy model): with
side `recursiveSide m a n` (database size `N n = recursiveSide m a n ^ (2 * m)`) and prime
bit-lengths at most `C * (n + 1) ^ a`, the recursive Goldwasser–Micali family is perfectly correct,
adaptively chosen-index private, has communication `O(N ^ (1 / m))` (sublinear exponent for
`m ≥ 2`), eventually communicates strictly fewer than `N` bits, and is honest-party efficient. -/
theorem gmRecursiveFamily_blum_sublinear {gen : ℕ → ProbComp ModulusDesc} {m a C : ℕ}
    (hm : 1 ≤ m)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupperC : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ C * (n + 1) ^ a ∧ d.q.size ≤ C * (n + 1) ^ a)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) (2 * m) (recursiveSide m a)).IsCorrect ∧
      (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) (2 * m)
        (recursiveSide m a)).IsChosenIndexPrivate
          (fun n => encFinNat (recursiveSide m a n ^ (2 * m))) ∧
      (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) (2 * m)
        (recursiveSide m a)).HasCommBound
          (fun n => gmRecursiveWireBound (2 * m) (recursiveSide m a n) (C * (n + 1) ^ a)) ∧
      (fun n => (gmRecursiveWireBound (2 * m) (recursiveSide m a n) (C * (n + 1) ^ a) : ℝ))
        =O[Filter.atTop]
          (fun n => (((recursiveSide m a n ^ (2 * m) : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ∧
      (∀ᶠ n in Filter.atTop,
        gmRecursiveWireBound (2 * m) (recursiveSide m a n) (C * (n + 1) ^ a) <
          recursiveSide m a n ^ (2 * m)) ∧
      (gmRecursiveFamily (GoldwasserMicali.blumKeyGen gen) (2 * m)
        (recursiveSide m a)).IsEfficient (fun n => encFinNat (recursiveSide m a n ^ (2 * m)))
          (fun n => encFinFn (recursiveSide m a n ^ (2 * m)) encBool) (fun _ => encBool) :=
  ⟨isCorrect_gmRecursiveFamily_blum hblum _ _,
    isChosenIndexPrivate_gmRecursiveFamily_blum hblum hsize hQR _
      (computableInPolyTime_recursiveSide m a),
    hasCommBound_gmRecursiveFamily_blum hupperC _ _,
    gmRecursiveWireBound_isBigO hm fun _ => le_rfl,
    eventually_gmRecursiveWireBound_lt hm fun _ => le_rfl,
    isEfficient_gmRecursiveFamily (GoldwasserMicali.isPPTOn_blumKeyGen hgen) _
      (computableInPolyTime_recursiveSide m a)⟩

/-- Growing-family simultaneous statistical correctness, privacy, efficiency, and `O(N ^ (1 / m))`
communication step toward #12909 under `textbookKeyGen` (after [KushilevitzOstrovsky1997],
Section 3.2; fixed dimension `2 * m`; parameterized by `gen` under `QuadraticResiduosityHard` with
no Blum restriction, #5293 §3 / #5578; uniform strict-PPT privacy model): as
`gmRecursiveFamily_blum_sublinear`, with `1 / 2 ^ n`-statistical correctness. -/
theorem gmRecursiveFamily_textbook_sublinear {gen : ℕ → ProbComp ModulusDesc} {m a C : ℕ}
    (hm : 1 ≤ m)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupperC : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ C * (n + 1) ^ a ∧ d.q.size ≤ C * (n + 1) ^ a)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) (2 * m)
        (recursiveSide m a)).IsStatCorrect (fun n => 1 / 2 ^ n) ∧
      (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) (2 * m)
        (recursiveSide m a)).IsChosenIndexPrivate
          (fun n => encFinNat (recursiveSide m a n ^ (2 * m))) ∧
      (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) (2 * m)
        (recursiveSide m a)).HasCommBound
          (fun n => gmRecursiveWireBound (2 * m) (recursiveSide m a n) (C * (n + 1) ^ a)) ∧
      (fun n => (gmRecursiveWireBound (2 * m) (recursiveSide m a n) (C * (n + 1) ^ a) : ℝ))
        =O[Filter.atTop]
          (fun n => (((recursiveSide m a n ^ (2 * m) : ℕ) : ℝ)) ^ (1 / (m : ℝ))) ∧
      (∀ᶠ n in Filter.atTop,
        gmRecursiveWireBound (2 * m) (recursiveSide m a n) (C * (n + 1) ^ a) <
          recursiveSide m a n ^ (2 * m)) ∧
      (gmRecursiveFamily (GoldwasserMicali.textbookKeyGen gen) (2 * m)
        (recursiveSide m a)).IsEfficient (fun n => encFinNat (recursiveSide m a n ^ (2 * m)))
          (fun n => encFinFn (recursiveSide m a n ^ (2 * m)) encBool) (fun _ => encBool) :=
  ⟨isStatCorrect_gmRecursiveFamily_textbook gen _ _,
    isChosenIndexPrivate_gmRecursiveFamily_textbook hsize hQR _
      (computableInPolyTime_recursiveSide m a),
    hasCommBound_gmRecursiveFamily_textbook hupperC _ _,
    gmRecursiveWireBound_isBigO hm fun _ => le_rfl,
    eventually_gmRecursiveWireBound_lt hm fun _ => le_rfl,
    isEfficient_gmRecursiveFamily (GoldwasserMicali.isPPTOn_textbookKeyGen hgen) _
      (computableInPolyTime_recursiveSide m a)⟩

end Cslib.Crypto.Protocols.PIR.Computational
