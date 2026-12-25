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
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Paillier
public import CslibFrontier.Foundations.Data.BitString.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.RealizePPT

/-!
# Growing Paillier Block-Matrix Single-Server cPIR Families

Security-parameter-indexed family of 2D Paillier block-matrix single-server cPIR protocols: at
security parameter `n` the database consists of `N n = s n ^ 2` blocks of `B n` bits each
(`Fin (B n) → Bool`, converted via `Cslib.BitString.equivFin`), viewed as an `s n × s n` matrix in
row-major order.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.paillierBlockFamily`: the growing Paillier
  block-matrix family over flat indices `Fin (s n ^ 2)` and `B n`-bit blocks `Fin (B n) → Bool`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_paillierBlockFamily`: perfect correctness
  whenever `2 ^ B n ≤ d.modulus`.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_paillierBlockFamily`: adaptive
  chosen-index computational privacy under `DCR` (implying `IsCompPrivate` via `.isCompPrivate`).
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_paillierBlockFamily`,
  `Cslib.Crypto.Protocols.PIR.Computational.paillierBlockComm_le_sqrt`: worst-case communication
  `(4 * K + 1) + 2 * s * (8 * K + 1) ≤ 21 * s * (K + 1) = O(√N · K)`.
* `Cslib.Crypto.Protocols.PIR.Computational.isEfficient_paillierBlockFamily`: uniform strict-PPT
  query generation and polynomial-time answer and reconstruction.
* `Cslib.Crypto.Protocols.PIR.Computational.paillierBlockFamily_secure_sublinear_efficient`: joint
  correctness, adaptive chosen-index privacy, sublinear wire bound, and honest-party efficiency for
  `B n = max 1 n`.

## Scope and modeling boundaries

* **Modulus generator**: `gen : ℕ → ProbComp BalancedModulus.Desc` is an abstract zero-error
  balanced-modulus generator parameter (matching `Cslib.Crypto.Paillier.isPPTOn_keyGen` and
  `Paillier.DCR.indcpaOn_paillier`), whereas `Paillier.genBalancedModulus` in
  `CslibFrontier.Crypto.Computational.Paillier.ModulusGeneration` has a negligible failure tail
  `nativeModulusErr`.

## References

This module is an **original** asymptotic growing-family formalization extending
`CslibFrontier.Crypto.Protocols.PIR.Computational.Paillier`.

* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Construction 15.11.
* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-- Growing Paillier block-matrix single-server cPIR family: at security parameter `n`, a flat
database of `s n ^ 2` blocks of `B n` bits is viewed via `BitString.equivFin (B n)` as an
`s n × s n` matrix of `B n`-bit integers and queried with `paillierBlockMatrixCPIR`. -/
@[expose] noncomputable def paillierBlockFamily (gen : ℕ → ProbComp BalancedModulus.Desc)
    (s B : ℕ → ℕ) :
    SingleServerCPIRFamily (fun n => Fin (s n ^ 2)) (fun n => Fin (B n) → Bool) :=
  SingleServerCPIRFamily.ofSeq fun n => (paillierBlockMatrixCPIR gen (s n) (s n) (B n)).comap
    (flatToMatrixIdx (s n))
    (fun x p => BitString.equivFin (B n) (flatToMatrixDb (s n) x p))
    (BitString.equivFin (B n)).symm

/-! ### Correctness -/

/-- Perfect correctness of `paillierBlockFamily` whenever every modulus generated at security
parameter `n` is at least `2 ^ B n`. -/
theorem isCorrect_paillierBlockFamily {gen : ℕ → ProbComp BalancedModulus.Desc} {s B : ℕ → ℕ}
    (hB : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, 2 ^ B n ≤ d.modulus) :
    (paillierBlockFamily gen s B).IsCorrect := by
  intro n x i
  have h := (isCorrect_paillierBlockMatrixCPIR (gen := fun _ => gen n) (r := s n) (c := s n)
    (B := B n) fun _ d hd => hB n d hd).comap (e := flatToMatrixIdx (s n))
    (embed := fun x p => BitString.equivFin (B n) (flatToMatrixDb (s n) x p))
    (proj := (BitString.equivFin (B n)).symm) fun x i => by
      simp [Equiv.symm_apply_apply]
  simpa only [paillierBlockFamily, SingleServerCPIRFamily.run_eq, SingleServerCPIR.run_eq,
    SingleServerCPIRFamily.query_ofSeq, SingleServerCPIRFamily.answer_ofSeq,
    SingleServerCPIRFamily.reconstruct_ofSeq, SingleServerCPIR.query_comap,
    SingleServerCPIR.answer_comap, SingleServerCPIR.reconstruct_comap,
    paillierBlockMatrixCPIR, Paillier.keyGen] using h n x i

private theorem two_pow_max_one_le_modulus {n : ℕ} {d : BalancedModulus.Desc}
    (hp : n ≤ d.p.size) : 2 ^ max 1 n ≤ d.modulus := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · have : max 1 n = 1 := by omega
    rw [this, pow_one]
    exact d.one_lt_modulus
  · have hq_sz : n ≤ d.q.size := d.property.size_eq ▸ hp
    have hp' : 2 ^ (n - 1) ≤ d.p := Nat.lt_size.mp (by omega)
    have hq' : 2 ^ (n - 1) ≤ d.q := Nat.lt_size.mp (by omega)
    calc 2 ^ max 1 n ≤ 2 ^ (n - 1) * 2 ^ (n - 1) := by
          rw [show max 1 n = n by omega, ← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ d.p * d.q := Nat.mul_le_mul hp' hq'
      _ = d.modulus := rfl

/-! ### Computational Privacy -/

private def paillierBlockEncodeWord (s : ℕ → ℕ) (n : ℕ) (w : List Bool) : List Bool :=
  oneHotNat (s n) (ofBits w % s n)

private theorem computableInPolyTime_paillierBlockEncodeWord {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => paillierBlockEncodeWord s p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have _ := ComputableInPolyTime.bitsToNat
  realize_ppt [paillierBlockEncodeWord]

private theorem oneHotBits_flatToMatrixIdx (s : ℕ) (i : Fin (s ^ 2)) :
    oneHotBits s (flatToMatrixIdx s i).2 = oneHotNat s (ofBits (encNat i.val) % s) := by
  rw [oneHotBits_eq_oneHotNat, val_flatToMatrixIdx_snd, ofBits_encNat]

private theorem eval_serverQuery_paillierBlockFamily (gen : ℕ → ProbComp BalancedModulus.Desc)
    (s B : ℕ → ℕ) (n : ℕ) (i : Fin (s n ^ 2)) :
    ProbComp.eval ((paillierBlockFamily gen s B).serverQuery n i) =
      ProbComp.eval (pkCiphertextQuery (Paillier.keyGen gen) paillierEncryptWord n
        (paillierBlockEncodeWord s n (encFinNat (s n ^ 2) i))) := by
  rw [paillierBlockFamily, SingleServerCPIRFamily.serverQuery_ofSeq,
    SingleServerCPIR.serverQuery_comap, eval_serverQuery_paillierBlockMatrixCPIR,
    oneHotBits_flatToMatrixIdx]
  rfl

/-- Adaptive chosen-index computational privacy of `paillierBlockFamily` under `DCR`, with flat
indices encoded in binary (`encFinNat`). -/
theorem isChosenIndexPrivate_paillierBlockFamily {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (s B : ℕ → ℕ) (hs : ComputableInPolyTime s encUnary encUnary)
    (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    (paillierBlockFamily gen s B).IsChosenIndexPrivate fun n => encFinNat (s n ^ 2) :=
  SingleServerCPIRFamily.wordINDCPA_chosenIndexPrivate_family
    (wordINDCPA_paillierBit hbound hsize hupper hDCR)
    (computableInPolyTime_paillierBlockEncodeWord hs)
    (fun _ _ _ => by simp [paillierBlockEncodeWord, oneHotNat])
    (eval_serverQuery_paillierBlockFamily gen s B)

/-! ### Communication -/

/-- Worst-case communication of `paillierBlockFamily`: when generated primes have at most `K n`
bits, query plus answer take at most `(4 * K n + 1) + (s n + s n) * (8 * K n + 1)` bits. -/
theorem hasCommBound_paillierBlockFamily {gen : ℕ → ProbComp BalancedModulus.Desc}
    {K : ℕ → ℕ} (s B : ℕ → ℕ)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ K n) :
    (paillierBlockFamily gen s B).HasCommBound
      (fun n => (4 * K n + 1) + (s n + s n) * (8 * K n + 1)) :=
  SingleServerCPIRFamily.hasCommBound_ofSeq
    (Bs := fun n k => (4 * K k + 1) + (s n + s n) * (8 * K k + 1)) fun n =>
      (hasCommBound_paillierBlockMatrixCPIR (s n) (s n) (B n) hupper).comap

/-- The Paillier block wire bound is `O(s · K)`: at most `21 * s * (K + 1)` for `s ≥ 1`. -/
theorem paillierBlockComm_le_sqrt {s K : ℕ} (hs : 1 ≤ s) :
    (4 * K + 1) + (s + s) * (8 * K + 1) ≤ 21 * s * (K + 1) := by
  nlinarith

/-! ### Efficiency -/

/-- Query generation of `paillierBlockFamily` is uniform strict PPT on `(1ⁿ, i)`. -/
theorem isPPTOn_query_paillierBlockFamily {gen : ℕ → ProbComp BalancedModulus.Desc}
    {s : ℕ → ℕ} (B : ℕ → ℕ) (hgen : IsPPTOn encUnary BalancedModulus.encDesc gen)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    IsPPTOn (encSigma encUnary fun n => encFinNat (s n ^ 2)) (encProd encBits encBits)
      (fun ⟨n, i⟩ => (paillierBlockFamily gen s B).query n i) := by
  have hprog : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p : ℕ × List Bool => do
        let keys ← Paillier.keyGen gen p.1
        let ct ← paillierEncryptWord p.1 keys.1 (paillierBlockEncodeWord s p.1 p.2)
        return (keys.2, encProd encBits encBits (keys.1, ct))) := by
    have _ := Paillier.isPPTOn_keyGen hgen
    have hbit := Encryption.isPPTOn_bitwiseEncrypt isPPTOn_paillierEncryptBit
    change IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
      (fun p => paillierEncryptWord p.1 p.2.1 p.2.2) at hbit
    have _ := computableInPolyTime_paillierBlockEncodeWord hs
    ppt
  have hview : ComputableInPolyTime (fun x : Σ n, Fin (s n ^ 2) => (x.1, encNat x.2.val))
      (encSigma encUnary fun n => encFinNat (s n ^ 2)) (encProd encUnary encBits) :=
    ComputableInPolyTime.sigmaView encUnary encBits (fun _ (i : Fin _) => encNat i.val)
      fun _ _ => rfl
  have heq : (fun ⟨n, i⟩ => (paillierBlockFamily gen s B).query n i) =
      (fun p : ℕ × List Bool => do
        let keys ← Paillier.keyGen gen p.1
        let ct ← paillierEncryptWord p.1 keys.1 (paillierBlockEncodeWord s p.1 p.2)
        return (keys.2, encProd encBits encBits (keys.1, ct))) ∘
      (fun x : Σ n, Fin (s n ^ 2) => (x.1, encNat x.2.val)) := by
    funext ⟨n, i⟩
    simp only [Function.comp_apply, paillierBlockFamily, SingleServerCPIRFamily.query_ofSeq,
      SingleServerCPIR.query_comap, paillierBlockMatrixCPIR, paillierBlockEncodeWord,
      oneHotBits_flatToMatrixIdx]
  rw [heq]
  exact hprog.preprocess hview

private def innerStep (N acc : ℕ) (vc : ℕ × ℕ) : ℕ :=
  acc * powMod (N ^ 2) vc.2 vc.1 % N ^ 2

private theorem foldl_innerStep (N : ℕ) (vals cts : List ℕ) (acc : ℕ) :
    (List.zip vals cts).foldl (innerStep N) (acc % N ^ 2) =
      acc * paillierInnerProdNat N vals cts % N ^ 2 := by
  induction vals generalizing cts acc with
  | nil => simp [paillierInnerProdNat, Nat.mul_mod_mod]
  | cons v vs ih =>
    cases cts with
    | nil => simp [paillierInnerProdNat, Nat.mul_mod_mod]
    | cons c cs =>
      simp only [List.zip_cons_cons, List.foldl_cons, innerStep, Nat.mod_mul_mod]
      rw [ih]
      simp only [paillierInnerProdNat, Nat.mul_mod_mod, mul_assoc]

private theorem paillierInnerProdNat_eq_foldl (N : ℕ) (vals cts : List ℕ) :
    paillierInnerProdNat N vals cts = (List.zip vals cts).foldl (innerStep N) (1 % N ^ 2) := by
  rw [foldl_innerStep, one_mul]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (Nat.mod_eq_of_lt (paillierInnerProdNat_lt hN.ne' vals cts)).symm

private theorem length_encNat_innerStep_le (N acc : ℕ) (vc : ℕ × ℕ) :
    (encNat (innerStep N acc vc)).length ≤
      (encNat acc).length + ((encNat N).length + (encNat N).length) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [innerStep, powMod]
  · have hN2 : N ^ 2 < 2 ^ ((encNat N).length + (encNat N).length) := by
      rw [encNat_apply, Nat.size_eq_bits_len, pow_add, sq]
      exact Nat.mul_lt_mul'' (Nat.lt_size_self N) (Nat.lt_size_self N)
    have hsz : (innerStep N acc vc).size ≤ (encNat N).length + (encNat N).length :=
      Nat.size_le.mpr ((Nat.mod_lt (acc * powMod (N ^ 2) vc.2 vc.1) (Nat.pow_pos hN)).trans hN2)
    rw [encNat_apply, Nat.size_eq_bits_len]
    omega

@[local fun_prop]
private theorem computableInPolyTime_paillierInnerProdNat {γ : Type} {encIn : γ ↪ List Bool}
    {N : γ → ℕ} {vals cts : γ → List ℕ} (hN : ComputableInPolyTime N encIn encNat)
    (hv : ComputableInPolyTime vals encIn (encList encNat))
    (hc : ComputableInPolyTime cts encIn (encList encNat)) :
    ComputableInPolyTime (fun x => paillierInnerProdNat (N x) (vals x) (cts x)) encIn encNat := by
  have heq : (fun x => paillierInnerProdNat (N x) (vals x) (cts x)) =
      fun x => (List.zip (vals x) (cts x)).foldl (innerStep (N x)) (1 % N x ^ 2) :=
    funext fun x => paillierInnerProdNat_eq_foldl _ _ _
  rw [heq]
  have hsq : ∀ {δ : Type} {e : δ ↪ List Bool} {f : δ → ℕ},
      ComputableInPolyTime f e encNat → ComputableInPolyTime (fun a => f a ^ 2) e encNat :=
    Paillier.computableInPolyTime_sq
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) => innerStep p.1.1 p.1.2 p.2)
      (encProd (encProd encNat encNat) (encProd encNat encNat)) encNat := by
    have hsq1 := hsq (e := encProd (encProd encNat encNat) (encProd encNat encNat))
      (f := fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.1.1) (by realize_ppt)
    have _ := computableInPolyTime_powMod hsq1
      (x := fun p : (ℕ × ℕ) × (ℕ × ℕ) => p.2.2) (e := fun p => p.2.1)
      (by realize_ppt) (by realize_ppt)
    realize_ppt [innerStep]
  have hlen : ComputableInPolyTime (fun x => (encNat (N x)).length) encIn encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp' hN
  refine ComputableInPolyTime.foldlWith_of_bounded_growth (step := innerStep) hN
    (by realize_ppt) ?_ hstep
    (growth := fun x => (encNat (N x)).length + (encNat (N x)).length)
    (by realize_ppt : ComputableInPolyTime _ encIn encUnary).polyBounded
    fun x acc vc _ => length_encNat_innerStep_le _ _ _
  have _ := hsq hN
  realize_ppt

private def blockAnswerWord (s : ℕ) (vals : List ℕ) (q : List Bool) : List Bool :=
  encList encBits ((List.range s).map fun a =>
    encNat (paillierInnerProdNat (ofBits (undelimit q)) ((vals.drop (a * s)).take s)
      ((frames (dropDelimited q)).map ofBits)))

private theorem answer_paillierBlockFamily_eq (gen : ℕ → ProbComp BalancedModulus.Desc)
    (s B : ℕ → ℕ) (n : ℕ) (x : Fin (s n ^ 2) → Fin (B n) → Bool) (q : List Bool) :
    (paillierBlockFamily gen s B).answer n x q =
      blockAnswerWord (s n) ((List.ofFn x).map fun v => ofBits (List.ofFn v)) q := by
  simp only [paillierBlockFamily, SingleServerCPIRFamily.answer_ofSeq,
    SingleServerCPIR.answer_comap, paillierBlockMatrixCPIR, blockAnswerWord]
  congr 1
  apply List.ext_getElem (by simp)
  intro a h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have hrow := ofFn_flatToMatrixDb_row (s n) (fun i => ofBits (List.ofFn (x i)))
    ⟨a, by simpa using h₁⟩
  rw [List.map_ofFn, Function.comp_def, ← hrow]
  simp [flatToMatrixDb, ofBits_ofFn]

/-- The server answer of `paillierBlockFamily` is polynomial-time on `(1ⁿ, database, query)`. -/
theorem computableInPolyTime_answer_paillierBlockFamily
    (gen : ℕ → ProbComp BalancedModulus.Desc) {s : ℕ → ℕ} (B : ℕ → ℕ)
    (hs : ComputableInPolyTime s encUnary encUnary) :
    ComputableInPolyTime
      (fun ⟨n, x, q⟩ => (paillierBlockFamily gen s B).answer n x q)
      (encSigma encUnary fun n => encProd (encFinFn (s n ^ 2) (encFinFn (B n) encBool)) encBits)
      encBits := by
  let E := encProd encUnary (encProd (encList (encList encBool)) encBits)
  have hview := ComputableInPolyTime.sigmaView encUnary (encProd (encList (encList encBool))
    encBits) (enc := fun n => encProd (encFinFn (s n ^ 2) (encFinFn (B n) encBool)) encBits)
    (fun n (xq : (Fin (s n ^ 2) → Fin (B n) → Bool) × List Bool) =>
      ((List.ofFn xq.1).map List.ofFn, xq.2)) fun n xq => by
      simp only [encProd_apply, encFinFn_apply]
      rw [encList_eq_encList_bits_map (encList encBool),
        encList_eq_encList_bits_map (encFinFn (B n) encBool), List.map_map]
      rfl
  have hG : ComputableInPolyTime (fun (n, db, q) =>
      blockAnswerWord (s n) (db.map fun bs => ofBits bs) q) E encBits := by
    have _ := ComputableInPolyTime.bitsToNat
    have _ := (bits_encList_polyTime encBool).2
    have _ := ComputableInPolyTime.undelimit
    have _ := ComputableInPolyTime.dropDelimited
    realize_ppt [blockAnswerWord]
  convert hG.comp' hview using 1
  funext ⟨n, x, q⟩
  dsimp only
  rw [answer_paillierBlockFamily_eq, List.map_map]
  rfl

private def blockDecrypt (s i : ℕ) (sk ans : List Bool) : ℕ :=
  ofBits ((Paillier.decrypt sk ((frames ans).getD (i / s) [])).getD [])

private def clampBlock (B v : ℕ) : ℕ :=
  if decide (v < 2 ^ B) = true then v else 0

private def blockReconstructWord (s B i : ℕ) (sk ans : List Bool) : List Bool :=
  encList encBool ((List.range B).map fun t =>
    decide (clampBlock B (blockDecrypt s i sk ans) / 2 ^ t % 2 = 1))

private theorem reconstruct_paillierBlockFamily_eq (gen : ℕ → ProbComp BalancedModulus.Desc)
    (s B : ℕ → ℕ) (n : ℕ) (i : Fin (s n ^ 2)) (sk ans : List Bool) :
    encFinFn (B n) encBool ((paillierBlockFamily gen s B).reconstruct n i sk ans) =
      blockReconstructWord (s n) (B n) i.val sk ans := by
  simp only [paillierBlockFamily, SingleServerCPIRFamily.reconstruct_ofSeq,
    SingleServerCPIR.reconstruct_comap, paillierBlockMatrixCPIR, blockReconstructWord,
    encFinFn_apply]
  have key :
      ofBits ((Paillier.decrypt sk
        ((frames ans).getD (flatToMatrixIdx (s n) i).1.val [])).getD []) =
        blockDecrypt (s n) i.val sk ans := by
    rw [blockDecrypt, val_flatToMatrixIdx_fst]
  rw [key]
  generalize blockDecrypt (s n) i.val sk ans = v
  congr 1
  apply List.ext_getElem (by simp)
  intro t h₁ h₂
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, clampBlock]
  split_ifs with hv <;> simp [BitString.equivFin_symm_apply, Nat.testBit_eq_decide_div_mod_eq, hv]

/-- Client reconstruction of `paillierBlockFamily` is polynomial-time on
`(1ⁿ, index, state, answer)`. -/
theorem computableInPolyTime_reconstruct_paillierBlockFamily
    (gen : ℕ → ProbComp BalancedModulus.Desc) {s B : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime
      (fun ⟨n, i, sk, ans⟩ =>
        encFinFn (B n) encBool ((paillierBlockFamily gen s B).reconstruct n i sk ans))
      (encSigma encUnary fun n => encProd (encFinNat (s n ^ 2)) (encProd encBits encBits))
      encBits := by
  have hview := ComputableInPolyTime.sigmaView encUnary (encProd encNat (encProd encBits encBits))
    (enc := fun n => encProd (encFinNat (s n ^ 2)) (encProd encBits encBits))
    (fun _ (y : Fin _ × List Bool × List Bool) => (y.1.val, y.2)) fun _ _ => by
      simp only [encProd_apply, encFinNat_apply]
  have hrec : ComputableInPolyTime
      (fun (n, i, sk, ans) => blockReconstructWord (s n) (B n) i sk ans)
      (encProd encUnary (encProd encNat (encProd encBits encBits))) encBits := by
    let E := encProd encUnary (encProd encNat (encProd encBits encBits))
    have _ := Paillier.computableInPolyTime_decrypt
    have _ := ComputableInPolyTime.bitsToNat
    have hframe : ComputableInPolyTime
        (fun (n, i, _, ans) => (frames ans).getD (i / s n) []) E encBits :=
      ComputableInPolyTime.listGetD_binary [] (by realize_ppt) (by realize_ppt)
    have hpowB : ComputableInPolyTime (fun (n, _, _, _) => 2 ^ B n) E encNat :=
      ComputableInPolyTime.binary_pow' (.const 2) (by realize_ppt)
    have hdec : ComputableInPolyTime
        (fun (n, i, sk, ans) => clampBlock (B n) (blockDecrypt (s n) i sk ans)) E encNat := by
      realize_ppt [clampBlock, blockDecrypt]
    have hbit : ComputableInPolyTime
        (fun (v, t) => decide (v / 2 ^ t % 2 = 1)) (encProd encNat encUnary) encBool := by
      have _ : ComputableInPolyTime (fun (_, t) => 2 ^ t) (encProd encNat encUnary) encNat :=
        ComputableInPolyTime.binary_pow' (.const 2) (by realize_ppt)
      realize_ppt
    exact (ComputableInPolyTime.mapWith hbit hdec (by realize_ppt)).encoding_comp
  convert hrec.comp' hview using 1
  funext ⟨n, i, sk, ans⟩
  exact reconstruct_paillierBlockFamily_eq gen s B n i sk ans

/-- Honest-party efficiency of `paillierBlockFamily`: for a strict-PPT modulus generator and
unary-polynomial-time `s` and `B`, query generation is strict PPT and the server answer and client
reconstruction are polynomial-time. -/
theorem isEfficient_paillierBlockFamily {gen : ℕ → ProbComp BalancedModulus.Desc}
    {s B : ℕ → ℕ} (hgen : IsPPTOn encUnary BalancedModulus.encDesc gen)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    (paillierBlockFamily gen s B).IsEfficient (fun n => encFinNat (s n ^ 2))
      (fun n => encFinFn (s n ^ 2) (encFinFn (B n) encBool)) (fun n => encFinFn (B n) encBool) where
  query_isPPT := isPPTOn_query_paillierBlockFamily B hgen hs
  answer_polyTime := computableInPolyTime_answer_paillierBlockFamily gen B hs
  reconstruct_polyTime := computableInPolyTime_reconstruct_paillierBlockFamily gen hs hB

/-- Secure, `O(√N · K)`-communication, honest-party-efficient growing Paillier block-matrix cPIR
family with `B n = max 1 n`-bit blocks under `DCR`. -/
theorem paillierBlockFamily_secure_sublinear_efficient {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n))
    (hgen : IsPPTOn encUnary BalancedModulus.encDesc gen) {s : ℕ → ℕ}
    (hs : ComputableInPolyTime s encUnary encUnary) :
    let P := paillierBlockFamily gen s fun n => max 1 n
    let C := fun n => (4 * sizeBound n + 1) + (s n + s n) * (8 * sizeBound n + 1)
    P.IsCorrect ∧ P.IsChosenIndexPrivate (fun n => encFinNat (s n ^ 2)) ∧ P.HasCommBound C ∧
      (∀ n, 1 ≤ s n → C n ≤ 21 * s n * (sizeBound n + 1)) ∧
      (∀ n, 20 * sizeBound n + 3 < s n * max 1 n → C n < s n ^ 2 * max 1 n) ∧
      P.IsEfficient (fun n => encFinNat (s n ^ 2))
        (fun n => encFinFn (s n ^ 2) (encFinFn (max 1 n) encBool))
        (fun n => encFinFn (max 1 n) encBool) := by
  have hB : ComputableInPolyTime (fun n : ℕ => max 1 n) encUnary encUnary := by
    realize_ppt
  have hpriv : (paillierBlockFamily gen s fun n => max 1 n).IsChosenIndexPrivate
      fun n => encFinNat (s n ^ 2) :=
    SingleServerCPIRFamily.wordINDCPA_chosenIndexPrivate_family
      (Encryption.INDCPA.wordINDCPA_bitwiseEncrypt (Paillier.isPPTOn_keyGen hgen)
        isPPTOn_paillierEncryptBit (indcpa_paillierBit hsize hDCR))
      (computableInPolyTime_paillierBlockEncodeWord hs)
      (fun _ _ _ => by simp [paillierBlockEncodeWord, oneHotNat])
      (eval_serverQuery_paillierBlockFamily gen s _)
  exact ⟨isCorrect_paillierBlockFamily fun n d hd => two_pow_max_one_le_modulus (hsize n d hd).1,
    hpriv, hasCommBound_paillierBlockFamily s _ hupper,
    fun _ hn => paillierBlockComm_le_sqrt hn,
    fun _ h => by rw [sq]; exact paillierBlockComm_lt_dbBits h,
    isEfficient_paillierBlockFamily hgen hs hB⟩

end Cslib.Crypto.Protocols.PIR.Computational
