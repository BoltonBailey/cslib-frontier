/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.GoldwasserMicali
public import CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Basic
public import CslibFrontier.Crypto.Protocols.PIR.SingleServer
public import CslibFrontier.Foundations.Data.BitString.Binary

import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Fixed-Shape Goldwasser–Micali Single-Server cPIR (Step Toward Kushilevitz–Ostrovsky 1997)

Fixed-shape 2D matrix and `d`-dimensional recursive single-server computational Private Information
Retrieval (cPIR) protocols over the Goldwasser–Micali XOR-homomorphic public-key encryption scheme,
as a step toward [KushilevitzOstrovsky1997] Sections 3.1–3.2 (tracked under #12909; see also
[KatzLindell2020], Section 15.4.4).

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.boolDot`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmHomDotNat`: plaintext Boolean inner product and
  homomorphic XOR dot product over Goldwasser–Micali ciphertexts modulo `N`.
* `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixWireBound`: fixed-shape 2D matrix single-server
  cPIR protocol on an `r × c` Boolean database and its explicit wire-length bound.
* `Cslib.Crypto.Protocols.PIR.Computational.multiOneHotBits`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecReconstruct`,
  `Cslib.Crypto.Protocols.PIR.Computational.flattenAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.unflattenAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveWireBound`: fixed-shape `d`-dimensional
  recursive single-server cPIR protocol on an `s ^ d`-bit hypercube database with zero-overhead
  `L ^ d`-bit answer serialization and its explicit wire-length bound.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.gmHomDotNat_eq_ciphertext`,
  `Cslib.Crypto.Protocols.PIR.Computational.decryptNat_gmHomDotNat_oneHot`,
  `Cslib.Crypto.Protocols.PIR.Computational.computableInPolyTime_gmHomDotNat`: homomorphic XOR
  dot-product invariant, exact selection under one-hot encrypted indicator vectors, and
  polynomial-time computability.
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmMatrixCPIR_keyGen`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmMatrixCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrect_gmMatrixCPIR_textbook`: perfect
  correctness (for `keyGen` and `blumKeyGen`) and `1 / 2 ^ n`-statistical correctness (for
  `textbookKeyGen`) of `gmMatrixCPIR`.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmMatrixCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmMatrixCPIR_textbook`: adaptive
  chosen-index computational privacy (and hence `IsCompPrivate` via
  `SingleServerCPIR.IsChosenIndexPrivate.isCompPrivate`) of `gmMatrixCPIR` from
  `QuadraticResiduosityHard`.
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmMatrixCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmMatrixCPIR_textbook`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixWireBound_lt_sq`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmMatrixWireBound_lt_itpir_communication`: explicit
  `O(B (r + c))` full framed wire-length bounds for `gmMatrixCPIR`, strictly sublinear (`< r * r`)
  for `r ≥ 8 * B + 4` and strictly below every single-server IT-PIR scheme on `Fin r × Fin r`.
* `Cslib.Crypto.Protocols.PIR.Computational.length_flattenAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.unflattenAnswer_flattenAnswer`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecReconstruct_gmRecAnswer`: exact `L ^ d` answer
  length, serialization round-trip, and inductive algebraic correctness of the `d`-dimensional
  recursive protocol.
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmRecursiveCPIR_keyGen`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_gmRecursiveCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isStatCorrect_gmRecursiveCPIR_textbook`: perfect and
  `1 / 2 ^ n`-statistical correctness of `gmRecursiveCPIR`.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmRecursiveCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_gmRecursiveCPIR_textbook`:
  adaptive chosen-index computational privacy of `gmRecursiveCPIR` from `QuadraticResiduosityHard`.
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmRecursiveCPIR_blum`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_gmRecursiveCPIR_textbook`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveWireBound_lt_pow`,
  `Cslib.Crypto.Protocols.PIR.Computational.exists_gmRecursiveWireBound_lt`,
  `Cslib.Crypto.Protocols.PIR.Computational.gmRecursiveWireBound_lt_itpir_communication`: explicit
  `O(d s B + (2 B) ^ d)` full framed wire-length bounds for `gmRecursiveCPIR`, strictly sublinear
  (`< s ^ d`) for every `d ≥ 2` and sufficiently large `s`, and strictly below every single-server
  IT-PIR scheme on `Fin d → Fin s`.

## Scope and modeling boundaries

* **Efficiency vs. security (#12909)**: Mirroring `Cslib.Crypto.Protocols.PIR.Scheme`,
  `SingleServerCPIR` (and hence `gmMatrixCPIR` and `gmRecursiveCPIR`) does not bundle client/server
  polynomial-time efficiency certificates for `query`, `answer`, or `reconstruct`. Computational
  privacy holds against uniform strict-PPT adversaries, and all wire functions are explicit
  bitstring algorithms. Pure arithmetic `O(N ^ (1 / m))` bounds on `gmRecursiveWireBound` live in
  `CslibFrontier.Crypto.Protocols.PIR.Computational.GoldwasserMicali.Asymptotics`; growing
  `SingleServerCPIRFamily` schemes with honest-party efficiency certificates are tracked as
  follow-up layers under #12909.
* **Fixed database shape vs. security parameter (#12909)**: The database dimensions `(r, c)` and
  `(d, s)` are fixed outside the security parameter `n : ℕ`. Under `hsize : n ≤ d.p.size ∧
  n ≤ d.q.size`, `sizeBound n` grows with `n`, so for any fixed `(r, c)` or `(d, s)` the wire bound
  exceeds the database size as `n → ∞`; strict sublinearity and IT-PIR separation hold pointwise at
  any target security parameter `n₀` once database dimensions exceed the explicit threshold
  (`r ≥ 8 * B + 4` for 2D matrix, `(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)` for
  `d`-dimensional recursive). Growing families that achieve simultaneous asymptotic privacy,
  efficiency, and sublinear communication are tracked under #12909.
* **Modulus generator & QR assumption (#5293, #5578)**: Privacy theorems are parameterized by a
  caller-supplied modulus generator `gen : ℕ → ProbComp ModulusDesc` under
  `QuadraticResiduosityHard` (native prime-pair generation is tracked in #5293 §3, and the
  `[KatzLindell2020]` locator for `QuadraticResiduosityHard` remains unverified under #5578).

## References

* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373, Sections 3.1–3.2 (exact internal theorem numbering not verified against proceedings
  PDF).
* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 15.4.4.
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Part A: Homomorphic XOR Dot-Product Core -/

/-- Plaintext Boolean inner product (XOR of pairwise ANDs) of two bit lists. -/
@[expose] def boolDot : List Bool → List Bool → Bool
  | [], _ => false
  | _, [] => false
  | b :: bs, e :: es => (b && e) ^^ boolDot bs es

/-- Homomorphic XOR dot product of a plaintext bit list `bits` against a list of
Goldwasser–Micali ciphertexts `cts` modulo `N`, multiplying those `cts[j]` with `bits[j] = true`
starting from `1 % N`. -/
@[expose] def gmHomDotNat (N : ℕ) : List Bool → List ℕ → ℕ
  | [], _ => 1 % N
  | _, [] => 1 % N
  | b :: bs, c :: cs =>
    let rest := gmHomDotNat N bs cs
    if b then GoldwasserMicali.mulCiphertextsNat N c rest else rest

/-- Every output of `gmHomDotNat N` is strictly less than `N` whenever `0 < N`. -/
theorem gmHomDotNat_lt {N : ℕ} (hN : 0 < N) (bits : List Bool) (cts : List ℕ) :
    gmHomDotNat N bits cts < N :=
  match bits, cts with
  | [], _ | _ :: _, [] => Nat.mod_lt 1 hN
  | false :: bs, _ :: cs => gmHomDotNat_lt hN bs cs
  | true :: _, _ :: _ => Nat.mod_lt _ hN

private def gmHomDotFold (N : ℕ) (l : List (Bool × ℕ)) : ℕ :=
  l.foldl (fun acc bc => if bc.1 then bc.2 * acc % N else acc) (1 % N)

private theorem gmHomDotNat_eq_gmHomDotFold (N : ℕ) (bits : List Bool) (cts : List ℕ) :
    gmHomDotNat N bits cts = gmHomDotFold N (bits.zip cts).reverse :=
  match bits, cts with
  | [], _ | _ :: _, [] => rfl
  | b :: bs, c :: cs => by
    have ih := gmHomDotNat_eq_gmHomDotFold N bs cs
    simp only [gmHomDotFold, List.foldl_reverse] at ih ⊢
    simp only [gmHomDotNat, List.zip_cons_cons, List.foldr_cons, ih,
      GoldwasserMicali.mulCiphertextsNat]

/-- `gmHomDotNat` is polynomial-time on binary modulus `N`, Boolean list `bits`, and binary
ciphertext list `cts`. -/
@[fun_prop]
theorem computableInPolyTime_gmHomDotNat {γ : Type} {encIn : γ ↪ List Bool}
    {N : γ → ℕ} {bits : γ → List Bool} {cts : γ → List ℕ}
    (hN : ComputableInPolyTime N encIn encNat)
    (hbits : ComputableInPolyTime bits encIn (encList encBool))
    (hcts : ComputableInPolyTime cts encIn (encList encNat)) :
    ComputableInPolyTime (fun x => gmHomDotNat (N x) (bits x) (cts x)) encIn encNat := by
  let E := encProd encNat (encList (encProd encBool encNat))
  simpa only [Function.comp_def, gmHomDotNat_eq_gmHomDotFold, gmHomDotFold] using
    (ComputableInPolyTime.foldlWith_of_bounded_growth (encIn := E) (encA := encProd encBool encNat)
      (encL := encList (encProd encBool encNat)) (encB := encNat)
      (par := Prod.fst) (list := Prod.snd) (init := fun p => 1 % p.1)
      (step := fun m acc bc => if bc.1 then bc.2 * acc % m else acc)
      (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
      (growth := fun p => (E p).length) .self fun p acc bc hbc => by
        have hmem := SizedListEncoding.length_elem_le (encA := encProd encBool encNat)
          (encL := encList (encProd encBool encNat)) p.2 bc hbc
        have hpair : (encNat bc.2).length ≤ (encProd encBool encNat bc).length := by enc_len
        have hlist : (encList (encProd encBool encNat) p.2).length ≤ (E p).length := by enc_len [E]
        split_ifs
        · simp only [encNat_apply, Nat.size_eq_bits_len] at hpair ⊢
          have := Nat.size_le_size (Nat.mod_le (bc.2 * acc) p.1)
          have := Nat.size_mul_le bc.2 acc
          omega
        · omega).comp (hN.prod ((ComputableInPolyTime.listReverse _).comp
      ((ComputableInPolyTime.zip encBool encNat).comp (hbits.prod hcts))))

/-- **Homomorphic XOR dot-product invariant**: under a valid `KeyDesc` `k`, if `cts` encrypts the
bit list `es` entrywise with coprime randomness, then `gmHomDotNat k.modulus bits cts` is a valid
Goldwasser–Micali encryption of `boolDot bits es` with coprime randomness. -/
theorem gmHomDotNat_eq_ciphertext (k : GoldwasserMicali.KeyDesc) (bits es : List Bool)
    (cts : List ℕ) (hlen : cts.length = es.length)
    (hcts : ∀ (j : ℕ) (hj : j < es.length),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        cts[j]'(hlen.symm ▸ hj) = GoldwasserMicali.ciphertext k.modulus k.z es[j] r) :
    ∃ rF : ℕ, rF.Coprime k.modulus ∧
      gmHomDotNat k.modulus bits cts =
        GoldwasserMicali.ciphertext k.modulus k.z (boolDot bits es) rF := by
  have hN : k.modulus ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one k.one_lt_modulus)
  match bits, es, cts with
  | [], [], [] | _ :: _, [], [] | [], _ :: _, _ :: _ =>
    exact ⟨1, Nat.coprime_one_left _, by
      simp [gmHomDotNat, boolDot, GoldwasserMicali.ciphertext, powMod_of_ne_zero hN]⟩
  | _, [], _ :: _ | _, _ :: _, [] => simp at hlen
  | b :: bs, e :: es', c :: cs =>
    obtain ⟨rRest, hrRest, hrest⟩ := gmHomDotNat_eq_ciphertext k bs es' cs (by simpa using hlen)
      fun j hj => by simpa using hcts (j + 1) (Nat.succ_lt_succ hj)
    obtain ⟨r0, hr0, hc0⟩ := hcts 0 (Nat.zero_lt_succ _)
    cases b with
    | false => exact ⟨rRest, hrRest, by simpa [gmHomDotNat, boolDot] using hrest⟩
    | true =>
      refine ⟨(if e && boolDot bs es' then k.z else 1) * r0 * rRest,
        ((by cases e && boolDot bs es' <;>
            first | exact Nat.coprime_one_left _ | exact k.coprime_z :
            Nat.Coprime (if e && boolDot bs es' then k.z else 1) k.modulus).mul_left hr0).mul_left
          hrRest,
        ?_⟩
      simp only [List.getElem_cons_zero] at hc0
      simpa only [gmHomDotNat, boolDot, Bool.true_and, ↓reduceIte, hc0, hrest] using
        GoldwasserMicali.mulCiphertextsNat_ciphertext hN k.z e (boolDot bs es') r0 rRest

/-- Plaintext Boolean inner product against a one-hot vector selects entry `j`. -/
theorem boolDot_oneHotBits {c : ℕ} {bits : List Bool} (hbits : bits.length = c) (j : Fin c) :
    boolDot bits (oneHotBits c j) = bits[j.val]'(hbits.symm ▸ j.isLt) := by
  let rec hfalse : ∀ n (bs : List Bool), boolDot bs (List.replicate n false) = false
    | 0, bs => by cases bs <;> rfl
    | n + 1, bs => by cases bs <;> simp [List.replicate_succ, boolDot, hfalse n]
  induction c generalizing bits with
  | zero => exact j.elim0
  | succ c ih =>
    cases bits with
    | nil => simp at hbits
    | cons b bs =>
      refine Fin.cases ?_ (fun j' => ?_) j
      · simp [oneHotBits, List.finRange_succ, boolDot, Function.comp_def, Fin.succ_ne_zero,
          List.map_const', hfalse]
      · simpa [oneHotBits, List.finRange_succ, boolDot, Function.comp_def, Fin.succ_inj,
          (Fin.succ_ne_zero j').symm] using ih (by simpa using hbits) j'

/-- **Homomorphic selection via one-hot Goldwasser–Micali query**: decrypting
`gmHomDotNat k.modulus bits cts` recovers `bits[j]` whenever `cts` encrypts `oneHotBits c j`
under `k`. -/
theorem decryptNat_gmHomDotNat_oneHot (k : GoldwasserMicali.KeyDesc) {c : ℕ}
    {bits : List Bool} (hbits : bits.length = c) (j : Fin c) {cts : List ℕ}
    (hlen : cts.length = c)
    (hcts : ∀ (idx : ℕ) (hidx : idx < c),
      ∃ r : ℕ, r.Coprime k.modulus ∧
        cts[idx]'(hlen.symm ▸ hidx) =
          GoldwasserMicali.ciphertext k.modulus k.z
            ((oneHotBits c j)[idx]'(by simp [hidx])) r) :
    GoldwasserMicali.decryptNat k.p k.q (gmHomDotNat k.modulus bits cts) =
      bits[j.val]'(hbits.symm ▸ j.isLt) := by
  obtain ⟨rF, hrF, heq⟩ := gmHomDotNat_eq_ciphertext k bits (oneHotBits c j) cts (by simp [hlen])
    fun idx hidx => hcts idx (by simpa using hidx)
  rw [heq, k.decryptNat_ciphertext hrF, boolDot_oneHotBits hbits j]

/-! #### Internal Support & Correctness Helpers -/

private theorem support_encryptWord_spec {n N z : ℕ} {es : List Bool} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z)) es)).support) :
    ∃ ctList : List (List Bool),
      ct = encList encBits ctList ∧
      List.Forall₂
        (fun b w => ∃ r : ℕ, r.Coprime N ∧ w = encNat (GoldwasserMicali.ciphertext N z b r))
        es ctList := by
  supp_cases hct [GoldwasserMicali.encryptWord, GoldwasserMicali.encryptBits] with
    ⟨ctList, hctList, rfl⟩
  rw [ProbComp.mem_support_mapM_iff] at hctList
  exact ⟨ctList, rfl, hctList.imp fun _ _ h => GoldwasserMicali.exists_of_mem_support_encrypt rfl h⟩

private theorem eval_run_eq_pure_of_keyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp GoldwasserMicali.KeyDesc} {encode : ι → List Bool}
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.keyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hdet : ∀ n x i (k : GoldwasserMicali.KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
          (encode i))).support →
      P.reconstruct n i (encProd encNat encNat (k.p, k.q))
        (P.answer n x (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) =
        x i) :
    P.IsCorrect :=
  SingleServerCPIR.isCorrect_iff_forall_mem_support.mpr fun n x i _ hb => by
    supp_cases hb [SingleServerCPIR.run_eq, hquery] with ⟨_, ⟨keys, hkeys, ct, hct, rfl⟩, rfl⟩
    obtain ⟨k, rfl⟩ := GoldwasserMicali.exists_of_mem_support_keyGen hkeys
    exact hdet n x i k hct

private theorem eval_run_eq_pure_of_blumKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {encode : ι → List Bool}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.blumKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hdet : ∀ n x i (k : GoldwasserMicali.KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
          (encode i))).support →
      P.reconstruct n i (encProd encNat encNat (k.p, k.q))
        (P.answer n x (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) =
        x i) :
    P.IsCorrect :=
  SingleServerCPIR.isCorrect_iff_forall_mem_support.mpr fun n x i _ hb => by
    supp_cases hb [SingleServerCPIR.run_eq, hquery, GoldwasserMicali.blumKeyGen] with
      ⟨_, ⟨_, ⟨d, hd, rfl⟩, ct, hct, rfl⟩, rfl⟩
    exact hdet n x i (GoldwasserMicali.KeyDesc.ofBlum d (hblum n d hd)) hct

private theorem isStatCorrect_of_textbookKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {encode : ι → List Bool}
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.textbookKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hdet : ∀ n x i (k : GoldwasserMicali.KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
          (encode i))).support →
      P.reconstruct n i (encProd encNat encNat (k.p, k.q))
        (P.answer n x (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) =
        x i) :
    P.IsStatCorrect (fun n => 1 / 2 ^ n) := by
  intro n x i
  rw [SingleServerCPIR.run_eq, hquery, closeTo_pure_iff]
  simp only [pmf_norm]
  refine (Cslib.Probability.PMF.toOuterMeasure_bind_le_add _ _
    {keys | ¬ ∃ k : GoldwasserMicali.KeyDesc,
      keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))}
    {x i}ᶜ 0 fun keys _ hnotbad => ?_).trans
    ((add_zero _).trans_le
      (GoldwasserMicali.toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le gen n))
  obtain ⟨k, rfl⟩ := not_not.mp hnotbad
  simp only [nonpos_iff_eq_zero, PMF.toOuterMeasure_apply, tsum_eq_zero_iff,
    Set.indicator_apply_eq_zero, Set.mem_compl_iff, Set.mem_singleton_iff, PMF.apply_eq_zero_iff]
  intro out hne hout
  supp_cases hout with ⟨ct, hct, rfl⟩
  exact hne (hdet n x i k hct)

private theorem length_encryptWord_le {n N z B : ℕ} {es ct : List Bool}
    (hN_pos : 0 < N) (hN_lt : N < 2 ^ (2 * B))
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z)) es)).support) :
    ct.length ≤ es.length * (4 * B + 1) := by
  obtain ⟨ctList, rfl, hfor⟩ := support_encryptWord_spec hct
  refine (length_encList_le encBits ctList (b := 2 * B) fun w hw => ?_).trans_eq
    (by rw [hfor.length_eq.symm, show 2 * (2 * B) + 1 = 4 * B + 1 by omega])
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
  obtain ⟨r, _, hweq⟩ := (List.forall₂_iff_get.mp hfor).2 j (hfor.length_eq.symm ▸ hj) hj
  simp only [List.get_eq_getElem] at hweq
  rw [encBits_apply, hweq]
  exact length_encNat_le_of_lt_two_pow (lt_trans (Nat.mod_lt _ hN_pos) hN_lt)

private theorem hasCommBound_of_blumKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {sizeBound bound : ℕ → ℕ} {encode : ι → List Bool}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.blumKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hwire : ∀ n x i N z {ct : List Bool}, 0 < N → N < 2 ^ (2 * sizeBound n) →
      (encProd encNat encNat (N, z)).length ≤ 6 * sizeBound n + 1 →
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z)) (encode i))).support →
      let q := encProd encBits encBits (encProd encNat encNat (N, z), ct)
      q.length + (P.answer n x q).length ≤ bound n) :
    P.HasCommBound bound := by
  intro n x i sk q hsupp
  supp_cases hsupp [hquery, GoldwasserMicali.blumKeyGen] with ⟨_, ⟨d, hd, rfl⟩, ct, hct, rfl, rfl⟩
  obtain ⟨hp, hq⟩ := hupper n d hd
  exact hwire n x i (d.p * d.q) (d.p * d.q - 1) (lt_trans Nat.zero_lt_one d.one_lt_mul)
    ((Nat.mul_lt_mul'' (Nat.size_le.mp hp) (Nat.size_le.mp hq)).trans_eq
      (by rw [← pow_add, ← two_mul]))
    (GoldwasserMicali.length_blumPublicKey_le hp hq) hct

private theorem hasCommBound_of_textbookKeyGen {ι : Type} {P : SingleServerCPIR ι Bool}
    {gen : ℕ → ProbComp ModulusDesc} {sizeBound bound : ℕ → ℕ} {encode : ι → List Bool}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hquery : ∀ n i, P.query n i = do
      let keys ← GoldwasserMicali.textbookKeyGen gen n
      let ct ← GoldwasserMicali.encryptWord n keys.1 (encode i)
      return (keys.2, encProd encBits encBits (keys.1, ct)))
    (hwire : ∀ n x i N z {ct : List Bool}, 0 < N → N < 2 ^ (2 * sizeBound n) →
      (encProd encNat encNat (N, z)).length ≤ 6 * sizeBound n + 1 →
      ct ∈ (ProbComp.eval
        (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z)) (encode i))).support →
      let q := encProd encBits encBits (encProd encNat encNat (N, z), ct)
      q.length + (P.answer n x q).length ≤ bound n) :
    P.HasCommBound bound := by
  intro n x i sk q hsupp
  supp_cases hsupp [hquery] with ⟨keys, hkeys, ct, hct, rfl, rfl⟩
  obtain ⟨d, hd, z_p, z_q, rfl⟩ := GoldwasserMicali.exists_of_mem_support_textbookKeyGen hkeys
  obtain ⟨hp, hq⟩ := hupper n d hd
  exact hwire n x i (d.p * d.q) (crtCombine d.p d.q (z_p % d.p) z_q (BinaryGcd.modInv d.p d.q))
    (lt_trans Nat.zero_lt_one d.one_lt_mul)
    ((Nat.mul_lt_mul'' (Nat.size_le.mp hp) (Nat.size_le.mp hq)).trans_eq
      (by rw [← pow_add, ← two_mul]))
    (GoldwasserMicali.length_textbookPublicKey_le
      (lt_trans Nat.zero_lt_two d.two_lt_p) (lt_trans Nat.zero_lt_two d.two_lt_q) hp hq z_p z_q) hct

/-! ### Part B: Fixed-Shape 2D Matrix Single-Server cPIR -/

/-- Fixed-shape 2D matrix single-server cPIR over an `r × c` Boolean database (step toward
[KushilevitzOstrovsky1997], Section 3.1, tracked under #12909; fixed dimensions outside `n`, no
bundled honest-party efficiency certificates), parameterized by a Goldwasser–Micali key generator
`keyGen`.
- `query n (_, j*)`: sample `(pk, sk) ← keyGen n`, encrypt `oneHotBits c j*` with
  `GoldwasserMicali.encryptWord`, and return `(sk, encProd encBits encBits (pk, ct))`.
- `answer _ x q`: unpack modulus `N` and `c` ciphertexts from `q`, evaluate `gmHomDotNat` on every
  row `a : Fin r`, and return the framed list of `r` ciphertexts.
- `reconstruct _ (i*, _) sk ans`: decrypt the `i*`-th answer ciphertext under `sk`. -/
@[expose] noncomputable def gmMatrixCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c : ℕ) :
    SingleServerCPIR (Fin r × Fin c) Bool where
  query n idx := do
    let keys ← keyGen n
    let ct ← GoldwasserMicali.encryptWord n keys.1 (oneHotBits c idx.2)
    return (keys.2, encProd encBits encBits (keys.1, ct))
  answer _ x q :=
    let N := ofBits (undelimit (undelimit q))
    let cts := (frames (dropDelimited q)).map ofBits
    encList encBits (List.ofFn fun a : Fin r =>
      encNat (gmHomDotNat N (List.ofFn fun j : Fin c => x (a, j)) cts))
  reconstruct _ idx sk ans :=
    GoldwasserMicali.decrypt sk ((frames ans).getD idx.1.val [])

/-- Explicit wire-length bound for `gmMatrixCPIR` with prime bit-length cap `B`:
`(12 * B + 3) + (r + c) * (4 * B + 1)` bits (framed public key plus `c` upload and `r` download
framed ciphertexts). -/
@[expose] def gmMatrixWireBound (r c B : ℕ) : ℕ :=
  (12 * B + 3) + (r + c) * (4 * B + 1)

private theorem gmMatrixCPIR_reconstruct_answer_of_keyDesc
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c n : ℕ)
    (x : Fin r × Fin c → Bool) (idx : Fin r × Fin c) (k : GoldwasserMicali.KeyDesc)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
        (oneHotBits c idx.2))).support) :
    (gmMatrixCPIR keyGen r c).reconstruct n idx (encProd encNat encNat (k.p, k.q))
      ((gmMatrixCPIR keyGen r c).answer n x
        (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) = x idx := by
  obtain ⟨ctList, rfl, hfor⟩ := support_encryptWord_spec hct
  simp only [gmMatrixCPIR, undelimit_encProd, dropDelimited_encProd, encBits_apply,
    ofBits_encNat, frames_encList, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_ofFn, idx.1.isLt, dite_true, Option.map_some, Option.getD_some,
    GoldwasserMicali.decrypt_encProd]
  simpa [frames_encList] using decryptNat_gmHomDotNat_oneHot k
    (List.length_ofFn (f := fun j : Fin c => x (idx.1, j))) idx.2
    (by simpa [frames_encList] using hfor.length_eq.symm) fun j hj => by
      obtain ⟨r, hr, hct_j⟩ := (List.forall₂_iff_get.mp hfor).2 j (by simp [hj])
        (by simpa [hfor.length_eq.symm] using hj)
      simp only [List.get_eq_getElem] at hct_j
      exact ⟨r, hr, by simp [hct_j]⟩

/-- **Perfect correctness of `gmMatrixCPIR` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmMatrixCPIR_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.keyGen gen) r c).IsCorrect :=
  eval_run_eq_pure_of_keyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmMatrixCPIR_reconstruct_answer_of_keyDesc _ r c n x idx k hct

/-- **Perfect correctness of `gmMatrixCPIR` under `GoldwasserMicali.blumKeyGen`** whenever `gen`
draws Blum moduli. -/
theorem isCorrect_gmMatrixCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c).IsCorrect :=
  eval_run_eq_pure_of_blumKeyGen hblum (fun _ _ => rfl) fun n x idx k _ hct =>
    gmMatrixCPIR_reconstruct_answer_of_keyDesc _ r c n x idx k hct

/-- **`1 / 2 ^ n`-statistical correctness of `gmMatrixCPIR` under
`GoldwasserMicali.textbookKeyGen`** (no Blum restriction required). -/
theorem isStatCorrect_gmMatrixCPIR_textbook (gen : ℕ → ProbComp ModulusDesc) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c).IsStatCorrect
      (fun n => 1 / 2 ^ n) :=
  isStatCorrect_of_textbookKeyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmMatrixCPIR_reconstruct_answer_of_keyDesc _ r c n x idx k hct

/-- The server query of `gmMatrixCPIR` is the public-key ciphertext query on the encrypted
indicator vector. -/
theorem eval_serverQuery_gmMatrixCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c n : ℕ) (idx : Fin r × Fin c) :
    ProbComp.eval ((gmMatrixCPIR keyGen r c).serverQuery n idx) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord n
        (oneHotBits c idx.2)) := by
  simp [SingleServerCPIR.serverQuery_eq, gmMatrixCPIR, pkCiphertextQuery_eq, pmf_norm]

/-- Fixed-shape adaptive chosen-index computational privacy step toward #12909 for `gmMatrixCPIR`
under `blumKeyGen` (after [KushilevitzOstrovsky1997], Section 3.1; parameterized by a modulus
generator `gen` under `QuadraticResiduosityHard`, #5293 §3 / #5578; no honest-party efficiency
certificate): holds for any index encoding `encIdx : (Fin r × Fin c) ↪ List Bool` without any
prime-size upper bound. -/
theorem isChosenIndexPrivate_gmMatrixCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (r c : ℕ)
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c).IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.indcpaOn_validBoundedWords_blumGoldwasserMicali hblum hsize hQR (.const c))
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c)

/-- Fixed-shape adaptive chosen-index computational privacy step toward #12909 for `gmMatrixCPIR`
under `textbookKeyGen` (after [KushilevitzOstrovsky1997], Section 3.1; parameterized by a modulus
generator `gen` under `QuadraticResiduosityHard` with no Blum restriction or prime-size upper
bound, #5293 §3 / #5578; no honest-party efficiency certificate). -/
theorem isChosenIndexPrivate_gmMatrixCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (r c : ℕ)
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c).IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.indcpaOn_validBoundedWords_textbookGoldwasserMicali hsize hQR (.const c))
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c)

private theorem gmMatrixCPIR_wire_le_of_pk
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (r c n B N z : ℕ)
    (hN_pos : 0 < N) (hN_lt : N < 2 ^ (2 * B))
    (hpk_len : (encProd encNat encNat (N, z)).length ≤ 6 * B + 1)
    (x : Fin r × Fin c → Bool) (idx : Fin r × Fin c) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z))
        (oneHotBits c idx.2))).support) :
    let q := encProd encBits encBits (encProd encNat encNat (N, z), ct)
    q.length + ((gmMatrixCPIR keyGen r c).answer n x q).length ≤ gmMatrixWireBound r c B := by
  have hct_len : ct.length ≤ c * (4 * B + 1) :=
    length_oneHotBits c idx.2 ▸ length_encryptWord_le hN_pos hN_lt hct
  have hans_len :
      ((gmMatrixCPIR keyGen r c).answer n x
        (encProd encBits encBits (encProd encNat encNat (N, z), ct))).length ≤
        r * (4 * B + 1) := by
    simp only [gmMatrixCPIR, undelimit_encProd, dropDelimited_encProd, encBits_apply, ofBits_encNat]
    refine (length_encList_le encBits _ (b := 2 * B) fun _ hw => ?_).trans_eq
      (by rw [List.length_ofFn, show 2 * (2 * B) + 1 = 4 * B + 1 by omega])
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hw
    exact length_encNat_le_of_lt_two_pow (lt_trans (gmHomDotNat_lt hN_pos _ _) hN_lt)
  dsimp only
  rw [length_encProd, encBits_apply, encBits_apply, gmMatrixWireBound, Nat.add_mul]
  dsimp only
  omega

/-- **Explicit wire-length communication bound for `gmMatrixCPIR` under `blumKeyGen`**: when prime
sizes are at most `sizeBound n`, total query plus answer wire length is at most
`gmMatrixWireBound r c (sizeBound n) = (12 * B + 3) + (r + c) * (4 * B + 1)`. -/
theorem hasCommBound_gmMatrixCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.blumKeyGen gen) r c).HasCommBound
      (fun n => gmMatrixWireBound r c (sizeBound n)) :=
  hasCommBound_of_blumKeyGen hupper (fun _ _ => rfl) fun n x idx N z _ hN hlt hpk hct =>
    gmMatrixCPIR_wire_le_of_pk _ r c n (sizeBound n) N z hN hlt hpk x idx hct

/-- **Explicit wire-length communication bound for `gmMatrixCPIR` under `textbookKeyGen`**: holds
for every supported transcript whenever prime sizes are at most `sizeBound n`. -/
theorem hasCommBound_gmMatrixCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (r c : ℕ) :
    (gmMatrixCPIR (GoldwasserMicali.textbookKeyGen gen) r c).HasCommBound
      (fun n => gmMatrixWireBound r c (sizeBound n)) :=
  hasCommBound_of_textbookKeyGen hupper (fun _ _ => rfl) fun n x idx N z _ hN hlt hpk hct =>
    gmMatrixCPIR_wire_le_of_pk _ r c n (sizeBound n) N z hN hlt hpk x idx hct

/-- **Sublinearity of 2D matrix wire communication**: for any prime bit-length cap `B` and square
matrix side `r ≥ 8 * B + 4`, total wire communication `gmMatrixWireBound r r B` is strictly less
than the database size `r * r`. -/
theorem gmMatrixWireBound_lt_sq {r B : ℕ} (hr : 8 * B + 4 ≤ r) :
    gmMatrixWireBound r r B < r * r := by
  simp only [gmMatrixWireBound]
  nlinarith

/-- Pointwise framed wire-bound comparison against single-server IT-PIR (fixed-shape 2D GM matrix
step toward #12909): for any prime bit-length cap `B` and square matrix side `r ≥ 8 * B + 4`, the
wire bound `gmMatrixWireBound r r B` is strictly less than `Protocols.PIR.communication S Q A` for
every perfectly correct and perfectly private single-server IT-PIR scheme on `Fin r × Fin r`. -/
theorem gmMatrixWireBound_lt_itpir_communication {r B : ℕ} {S R Q A : Type}
    [Fintype S] [Unique S] [Fintype Q] [Fintype A]
    {P : Protocols.PIR.Scheme (Fin r × Fin r) S R Q A}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate) (hr : 8 * B + 4 ≤ r) :
    gmMatrixWireBound r r B < Protocols.PIR.communication S Q A :=
  (gmMatrixWireBound_lt_sq hr).trans_le
    (by simpa [Fintype.card_prod, Fintype.card_fin] using P.card_le_communication hcorr hpriv)

/-! ### Part C: Kushilevitz–Ostrovsky Section 3.2 — `d`-Dimensional Recursive cPIR -/

/-- Concatenated `d`-fold one-hot Boolean indicator vector of length `d * s` for a
`d`-dimensional hypercube index `idx : Fin d → Fin s`. -/
@[expose] def multiOneHotBits {d s : ℕ} (idx : Fin d → Fin s) : List Bool :=
  (List.finRange d).flatMap (fun k => oneHotBits s (idx k))

/-- Length of `multiOneHotBits idx` is `d * s`. -/
@[simp] theorem length_multiOneHotBits {d s : ℕ} (idx : Fin d → Fin s) :
    (multiOneHotBits idx).length = d * s := by
  simp [multiOneHotBits, List.length_flatMap]

private theorem take_drop_flatMap_finRange {α : Type*} {L k : ℕ}
    (g : Fin L → List α) (hlen : ∀ i : Fin L, (g i).length = k) (i : Fin L) :
    (((List.finRange L).flatMap g).drop (i.val * k)).take k = g i := by
  induction L with
  | zero => exact i.elim0
  | succ L ih =>
    rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.val_zero, zero_mul, List.drop_zero] using List.take_left' (hlen 0)
    · rw [show j.succ.val * k = (g 0).length + j.val * k by
          rw [hlen 0, Fin.val_succ, add_mul, one_mul, add_comm],
        ← List.drop_drop, List.drop_left' rfl]
      exact ih (fun m => g m.succ) (fun m => hlen m.succ) j

/-- Indexing into `multiOneHotBits idx` at block `k : Fin d` and offset `j : Fin s`. -/
theorem getElem_multiOneHotBits {d s : ℕ} (idx : Fin d → Fin s) (k : Fin d) (j : Fin s)
    (h : k.val * s + j.val < (multiOneHotBits idx).length) :
    (multiOneHotBits idx)[k.val * s + j.val] = decide (j = idx k) := by
  have hslice := take_drop_flatMap_finRange (fun m => oneHotBits s (idx m))
    (fun m => length_oneHotBits s (idx m)) k
  rw [show (multiOneHotBits idx)[k.val * s + j.val] =
      (((multiOneHotBits idx).drop (k.val * s)).take s)[j.val]'(by simp [multiOneHotBits, hslice])
    from by simp [List.getElem_take, List.getElem_drop]]
  simp [multiOneHotBits, hslice, getElem_oneHotBits, Fin.ext_iff]

/-- Inductive server answer computation for Kushilevitz–Ostrovsky `d`-dimensional recursive cPIR
over an `s ^ d`-bit hypercube database `x : (Fin d → Fin s) → Bool`, modulus `N`, ciphertext
bit-width `L`, and per-coordinate encrypted indicator lists `q : Fin d → List ℕ`. -/
@[expose] def gmRecAnswer (N L s : ℕ) :
    (d : ℕ) → ((Fin d → Fin s) → Bool) → (Fin d → List ℕ) → ((Fin d → Fin L) → Bool)
  | 0, x, _ => fun _ => x Fin.elim0
  | d + 1, x, q =>
    let ct : (Fin d → Fin s) → ℕ :=
      fun tail => gmHomDotNat N (List.ofFn fun j : Fin s => x (Fin.cons j tail)) (q 0)
    let recAns : Fin L → (Fin d → Fin L) → Bool :=
      fun ℓ => gmRecAnswer N L s d (fun tail => (ct tail).testBit ℓ.val) (Fin.tail q)
    fun f => recAns (f 0) (Fin.tail f)

/-- Inductive client reconstruction for Kushilevitz–Ostrovsky `d`-dimensional recursive cPIR using
secret primes `(p, q)` and ciphertext bit-width `L`. -/
@[expose] def gmRecReconstruct (p q L : ℕ) :
    (d : ℕ) → ((Fin d → Fin L) → Bool) → Bool
  | 0, ans => ans Fin.elim0
  | d + 1, ans =>
    GoldwasserMicali.decryptNat p q
      (BitString.lsbValue (List.ofFn fun ℓ : Fin L =>
        gmRecReconstruct p q L d (fun g => ans (Fin.cons ℓ g))))

/-- Serialize a `d`-dimensional answer function `(Fin d → Fin L) → Bool` into a raw bit string of
exact length `L ^ d` (zero framing overhead). -/
@[expose] def flattenAnswer (L : ℕ) : (d : ℕ) → ((Fin d → Fin L) → Bool) → List Bool
  | 0, f => [f Fin.elim0]
  | d + 1, f =>
    (List.finRange L).flatMap (fun ℓ => flattenAnswer L d (fun g => f (Fin.cons ℓ g)))

/-- Deserialize a raw bit string of length `L ^ d` back into `(Fin d → Fin L) → Bool`. -/
@[expose] def unflattenAnswer (L : ℕ) : (d : ℕ) → List Bool → (Fin d → Fin L) → Bool
  | 0, bs, _ => bs.headD false
  | d + 1, bs, f =>
    unflattenAnswer L d ((bs.drop ((f 0).val * L ^ d)).take (L ^ d)) (Fin.tail f)

/-- `flattenAnswer L d f` has exact length `L ^ d`. -/
@[simp] theorem length_flattenAnswer (L : ℕ) :
    ∀ (d : ℕ) (f : (Fin d → Fin L) → Bool), (flattenAnswer L d f).length = L ^ d
  | 0, _ => by simp [flattenAnswer]
  | d + 1, f => by
    simp only [flattenAnswer, List.length_flatMap, length_flattenAnswer L d,
      List.map_const', List.length_finRange, List.sum_replicate, smul_eq_mul]
    rw [pow_succ']

/-- Exact round-trip serialization: `unflattenAnswer L d (flattenAnswer L d f) = f`. -/
@[simp] theorem unflattenAnswer_flattenAnswer (L : ℕ) :
    ∀ (d : ℕ) (f : (Fin d → Fin L) → Bool),
      unflattenAnswer L d (flattenAnswer L d f) = f
  | 0, f => funext fun x => by
    simp [unflattenAnswer, flattenAnswer, Subsingleton.elim x Fin.elim0]
  | d + 1, f => funext fun x => by
    simp only [unflattenAnswer, flattenAnswer,
      take_drop_flatMap_finRange (fun ℓ => flattenAnswer L d fun g => f (Fin.cons ℓ g))
        (fun _ => length_flattenAnswer L d _) (x 0),
      unflattenAnswer_flattenAnswer L d, Fin.cons_self_tail]

/-- **Inductive algebraic correctness of Kushilevitz–Ostrovsky `d`-dimensional recursive cPIR**:
for any valid `KeyDesc` `k` with `k.modulus ≤ 2 ^ L`, if each coordinate query `q m` encrypts
`oneHotBits s (idx m)` under `k`, then `gmRecReconstruct` recovers `x idx` from `gmRecAnswer`. -/
theorem gmRecReconstruct_gmRecAnswer (k : GoldwasserMicali.KeyDesc) {L s : ℕ}
    (hL : k.modulus ≤ 2 ^ L) :
    ∀ (d : ℕ) (x : (Fin d → Fin s) → Bool) (q : Fin d → List ℕ) (idx : Fin d → Fin s)
      (hq_len : ∀ m : Fin d, (q m).length = s),
      (∀ (m : Fin d) (j : ℕ) (hj : j < s),
        ∃ r : ℕ, r.Coprime k.modulus ∧
          (q m)[j]'(hq_len m ▸ hj) =
            GoldwasserMicali.ciphertext k.modulus k.z
              ((oneHotBits s (idx m))[j]'(by simp [hj])) r) →
      gmRecReconstruct k.p k.q L d (gmRecAnswer k.modulus L s d x q) = x idx
  | 0, x, _, idx, _, _ => by
    simp [gmRecReconstruct, gmRecAnswer, Subsingleton.elim idx Fin.elim0]
  | d + 1, x, q, idx, hq_len, hq_enc => by
    let ct : (Fin d → Fin s) → ℕ :=
      fun tail => gmHomDotNat k.modulus (List.ofFn fun j : Fin s => x (Fin.cons j tail)) (q 0)
    have hrec (ℓ : Fin L) : gmRecReconstruct k.p k.q L d
        (fun g => gmRecAnswer k.modulus L s (d + 1) x q (Fin.cons ℓ g)) =
        (ct (Fin.tail idx)).testBit ℓ.val := by
      simpa only [gmRecAnswer, Fin.cons_zero, Fin.tail_cons] using
        gmRecReconstruct_gmRecAnswer k hL d (fun tail => (ct tail).testBit ℓ.val)
          (Fin.tail q) (Fin.tail idx) (fun m => hq_len m.succ) (fun m => hq_enc m.succ)
    simp only [gmRecReconstruct, hrec, ← BitString.lowBits_eq_ofFn]
    rw [BitString.lsbValue_lowBits
      (lt_of_lt_of_le (gmHomDotNat_lt (lt_trans Nat.zero_lt_one k.one_lt_modulus) _ _) hL)]
    simpa [ct, Fin.cons_self_tail] using decryptNat_gmHomDotNat_oneHot k
      (List.length_ofFn (f := fun j : Fin s => x (Fin.cons j (Fin.tail idx))))
      (idx 0) (hq_len 0) (hq_enc 0)

/-- Fixed-shape `d`-dimensional recursive single-server cPIR over an `s ^ d`-bit hypercube database
`x : (Fin d → Fin s) → Bool` (step toward [KushilevitzOstrovsky1997], Section 3.2, tracked under
#12909; fixed dimensions outside `n`, no bundled honest-party efficiency certificates),
parameterized by a Goldwasser–Micali key generator `keyGen`.
- `query n idx`: sample `(pk, sk) ← keyGen n`, encrypt `multiOneHotBits idx` (length `d * s`) via
  `GoldwasserMicali.encryptWord`, and return `(sk, encProd encBits encBits (pk, ct))`.
- `answer _ x q`: extract modulus `N`, set `L := N.size`, split the `d * s` ciphertexts into `d`
  blocks of length `s`, run `gmRecAnswer N L s d`, and flatten to `L ^ d` bits.
- `reconstruct _ _ sk ans`: extract `(p, q)` from `sk`, set `L := (p * q).size`, unflatten `ans`,
  and run `gmRecReconstruct p q L d`. -/
@[expose] noncomputable def gmRecursiveCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s : ℕ) :
    SingleServerCPIR (Fin d → Fin s) Bool where
  query n idx := do
    let keys ← keyGen n
    let ct ← GoldwasserMicali.encryptWord n keys.1 (multiOneHotBits idx)
    return (keys.2, encProd encBits encBits (keys.1, ct))
  answer _ x q :=
    let N := ofBits (undelimit (undelimit q))
    let L := N.size
    let cts := (frames (dropDelimited q)).map ofBits
    let blocks : Fin d → List ℕ := fun m => (cts.drop (m.val * s)).take s
    flattenAnswer L d (gmRecAnswer N L s d x blocks)
  reconstruct _ _ sk ans :=
    let p := ofBits (undelimit sk)
    let q := ofBits (dropDelimited sk)
    let L := (p * q).size
    gmRecReconstruct p q L d (unflattenAnswer L d ans)

/-- Explicit wire-length bound for `gmRecursiveCPIR` with prime bit-length cap `B`:
`(12 * B + 3) + d * s * (4 * B + 1) + (2 * B) ^ d` bits (framed public key, `d * s` upload
ciphertexts, and `(2 * B) ^ d` raw download bits). -/
@[expose] def gmRecursiveWireBound (d s B : ℕ) : ℕ :=
  (12 * B + 3) + d * s * (4 * B + 1) + (2 * B) ^ d

private theorem gmRecursiveCPIR_reconstruct_answer_of_keyDesc
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n : ℕ)
    (x : (Fin d → Fin s) → Bool) (idx : Fin d → Fin s) (k : GoldwasserMicali.KeyDesc)
    {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (k.modulus, k.z))
        (multiOneHotBits idx))).support) :
    (gmRecursiveCPIR keyGen d s).reconstruct n idx (encProd encNat encNat (k.p, k.q))
      ((gmRecursiveCPIR keyGen d s).answer n x
        (encProd encBits encBits (encProd encNat encNat (k.modulus, k.z), ct))) = x idx := by
  obtain ⟨ctList, rfl, hfor⟩ := support_encryptWord_spec hct
  let cts : List ℕ := (frames (encList encBits ctList)).map ofBits
  have hmul (m : Fin d) : m.val * s + s ≤ d * s := by
    simpa [Nat.add_mul, one_mul] using Nat.mul_le_mul_right s m.isLt
  dsimp only [gmRecursiveCPIR]
  rw [undelimit_encProd, ofBits_encNat, dropDelimited_encProd, ofBits_encNat,
    undelimit_encProd, encBits_apply, undelimit_encProd, ofBits_encNat,
    dropDelimited_encProd, encBits_apply]
  change gmRecReconstruct k.p k.q k.modulus.size d
    (unflattenAnswer k.modulus.size d (flattenAnswer k.modulus.size d _)) = x idx
  rw [unflattenAnswer_flattenAnswer]
  refine gmRecReconstruct_gmRecAnswer k (le_of_lt (Nat.size_le.mp le_rfl)) d x
    (fun m => (cts.drop (m.val * s)).take s) idx (fun m => ?_) fun m j hj => ?_
  · have := hmul m
    have hcts : cts.length = d * s := by simpa [cts, frames_encList] using hfor.length_eq.symm
    simp only [List.length_take, List.length_drop, hcts]
    omega
  · have hpos : m.val * s + j < (multiOneHotBits idx).length :=
      (Nat.add_lt_add_left hj _).trans_le ((hmul m).trans_eq (length_multiOneHotBits idx).symm)
    obtain ⟨r, hr, hct_pos⟩ := (List.forall₂_iff_get.mp hfor).2 (m.val * s + j) hpos
      (hfor.length_eq ▸ hpos)
    simp only [List.get_eq_getElem] at hct_pos
    exact ⟨r, hr, by
      rw [← show (multiOneHotBits idx)[m.val * s + j]'hpos =
          (oneHotBits s (idx m))[j]'(by simp [hj]) by
        simp [getElem_multiOneHotBits idx m ⟨j, hj⟩ hpos, getElem_oneHotBits, Fin.ext_iff]]
      simp [cts, frames_encList, hct_pos]⟩

/-- **Perfect correctness of `gmRecursiveCPIR` under `GoldwasserMicali.keyGen`**. -/
theorem isCorrect_gmRecursiveCPIR_keyGen (gen : ℕ → ProbComp GoldwasserMicali.KeyDesc)
    (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.keyGen gen) d s).IsCorrect :=
  eval_run_eq_pure_of_keyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmRecursiveCPIR_reconstruct_answer_of_keyDesc _ d s n x idx k hct

/-- **Perfect correctness of `gmRecursiveCPIR` under `GoldwasserMicali.blumKeyGen`** whenever
`gen` draws Blum moduli. -/
theorem isCorrect_gmRecursiveCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s).IsCorrect :=
  eval_run_eq_pure_of_blumKeyGen hblum (fun _ _ => rfl) fun n x idx k _ hct =>
    gmRecursiveCPIR_reconstruct_answer_of_keyDesc _ d s n x idx k hct

/-- **`1 / 2 ^ n`-statistical correctness of `gmRecursiveCPIR` under
`GoldwasserMicali.textbookKeyGen`** (no Blum restriction required). -/
theorem isStatCorrect_gmRecursiveCPIR_textbook (gen : ℕ → ProbComp ModulusDesc) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s).IsStatCorrect
      (fun n => 1 / 2 ^ n) :=
  isStatCorrect_of_textbookKeyGen (fun _ _ => rfl) fun n x idx k _ hct =>
    gmRecursiveCPIR_reconstruct_answer_of_keyDesc _ d s n x idx k hct

/-- The server query of `gmRecursiveCPIR` is the public-key ciphertext query on the encrypted
indicator vector. -/
theorem eval_serverQuery_gmRecursiveCPIR
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n : ℕ) (idx : Fin d → Fin s) :
    ProbComp.eval ((gmRecursiveCPIR keyGen d s).serverQuery n idx) =
      ProbComp.eval (pkCiphertextQuery keyGen GoldwasserMicali.encryptWord n
        (multiOneHotBits idx)) := by
  simp [SingleServerCPIR.serverQuery_eq, gmRecursiveCPIR, pkCiphertextQuery_eq, pmf_norm]

/-- Fixed-shape adaptive chosen-index computational privacy step toward #12909 for
`gmRecursiveCPIR` under `blumKeyGen` (after [KushilevitzOstrovsky1997], Section 3.2; parameterized
by a modulus generator `gen` under `QuadraticResiduosityHard` with no prime-size upper bound,
#5293 §3 / #5578; no honest-party efficiency certificate). -/
theorem isChosenIndexPrivate_gmRecursiveCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d s : ℕ)
    (encIdx : (Fin d → Fin s) ↪ List Bool) :
    (gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s).IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.indcpaOn_validBoundedWords_blumGoldwasserMicali hblum hsize hQR
      (.const (d * s)))
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s)

/-- Fixed-shape adaptive chosen-index computational privacy step toward #12909 for
`gmRecursiveCPIR` under `textbookKeyGen` (after [KushilevitzOstrovsky1997], Section 3.2;
parameterized by a modulus generator `gen` under `QuadraticResiduosityHard` with no Blum
restriction or prime-size upper bound, #5293 §3 / #5578; no honest-party efficiency certificate).
-/
theorem isChosenIndexPrivate_gmRecursiveCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) (d s : ℕ)
    (encIdx : (Fin d → Fin s) ↪ List Bool) :
    (gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s).IsChosenIndexPrivate encIdx :=
  indcpaOn_chosenIndexPrivate_of_finite encIdx
    (GoldwasserMicali.indcpaOn_validBoundedWords_textbookGoldwasserMicali hsize hQR
      (.const (d * s)))
    (fun _ _ _ _ => by simp [Encryption.validBoundedWords])
    (eval_serverQuery_gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s)

private theorem gmRecursiveCPIR_wire_le_of_pk
    (keyGen : ℕ → ProbComp (List Bool × List Bool)) (d s n B N z : ℕ)
    (hN_pos : 0 < N) (hN_lt : N < 2 ^ (2 * B))
    (hpk_len : (encProd encNat encNat (N, z)).length ≤ 6 * B + 1)
    (x : (Fin d → Fin s) → Bool) (idx : Fin d → Fin s) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval
      (GoldwasserMicali.encryptWord n (encProd encNat encNat (N, z))
        (multiOneHotBits idx))).support) :
    let q := encProd encBits encBits (encProd encNat encNat (N, z), ct)
    q.length + ((gmRecursiveCPIR keyGen d s).answer n x q).length ≤ gmRecursiveWireBound d s B := by
  have hct_len : ct.length ≤ d * s * (4 * B + 1) :=
    length_multiOneHotBits idx ▸ length_encryptWord_le hN_pos hN_lt hct
  have hans_len :
      ((gmRecursiveCPIR keyGen d s).answer n x
        (encProd encBits encBits (encProd encNat encNat (N, z), ct))).length ≤ (2 * B) ^ d := by
    simpa only [gmRecursiveCPIR, undelimit_encProd, encBits_apply, ofBits_encNat,
      length_flattenAnswer] using Nat.pow_le_pow_left (Nat.size_le.mpr hN_lt) d
  dsimp only
  rw [length_encProd, encBits_apply, encBits_apply, gmRecursiveWireBound]
  dsimp only
  omega

/-- **Explicit wire-length communication bound for `gmRecursiveCPIR` under `blumKeyGen`**: when
prime sizes are at most `sizeBound n`, total wire length is at most
`gmRecursiveWireBound d s (sizeBound n) = (12 * B + 3) + d * s * (4 * B + 1) + (2 * B) ^ d`. -/
theorem hasCommBound_gmRecursiveCPIR_blum {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.blumKeyGen gen) d s).HasCommBound
      (fun n => gmRecursiveWireBound d s (sizeBound n)) :=
  hasCommBound_of_blumKeyGen hupper (fun _ _ => rfl) fun n x idx N z _ hN hlt hpk hct =>
    gmRecursiveCPIR_wire_le_of_pk _ d s n (sizeBound n) N z hN hlt hpk x idx hct

/-- **Explicit wire-length communication bound for `gmRecursiveCPIR` under `textbookKeyGen`**:
holds for every supported transcript whenever prime sizes are at most `sizeBound n`. -/
theorem hasCommBound_gmRecursiveCPIR_textbook {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ}
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n) (d s : ℕ) :
    (gmRecursiveCPIR (GoldwasserMicali.textbookKeyGen gen) d s).HasCommBound
      (fun n => gmRecursiveWireBound d s (sizeBound n)) :=
  hasCommBound_of_textbookKeyGen hupper (fun _ _ => rfl) fun n x idx N z _ hN hlt hpk hct =>
    gmRecursiveCPIR_wire_le_of_pk _ d s n (sizeBound n) N z hN hlt hpk x idx hct

/-- Sublinearity of the `d`-dimensional recursive wire bound: for `d ≥ 2` and
`(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)`, the total wire length
`gmRecursiveWireBound d s B` is strictly less than the hypercube database size `s ^ d`. -/
theorem gmRecursiveWireBound_lt_pow {d s B : ℕ} (hd : 2 ≤ d)
    (hs : (12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)) :
    gmRecursiveWireBound d s B < s ^ d := by
  have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, zero_pow (by omega)] at hs
    omega
  rw [show s ^ d = s ^ (d - 1) * s by rw [← pow_succ, Nat.sub_add_cancel (by omega)],
    gmRecursiveWireBound]
  nlinarith [Nat.mul_lt_mul_of_pos_right hs hs_pos, Nat.le_mul_of_pos_right (12 * B + 3) hs_pos,
    Nat.le_mul_of_pos_right ((2 * B) ^ d) hs_pos]

/-- Explicit threshold for sublinear `O(d * B * s)` recursive wire bounds (step toward #12909):
for every `d ≥ 2` and prime bit-length cap `B`, there exists `S₀` such that for all `s ≥ S₀`,
`gmRecursiveWireBound d s B < s ^ d` and `gmRecursiveWireBound d s B ≤ (d * (4 * B + 1) + 1) * s`.
-/
theorem exists_gmRecursiveWireBound_lt {d : ℕ} (hd : 2 ≤ d) (B : ℕ) :
    ∃ S₀ : ℕ, ∀ s ≥ S₀, gmRecursiveWireBound d s B < s ^ d ∧
      gmRecursiveWireBound d s B ≤ (d * (4 * B + 1) + 1) * s :=
  ⟨(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d + 1, fun s hs =>
    ⟨gmRecursiveWireBound_lt_pow hd (lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) s)), by
      rw [gmRecursiveWireBound]
      nlinarith⟩⟩

/-- Pointwise framed wire-bound comparison against single-server IT-PIR (fixed-shape
`d`-dimensional recursive GM step toward #12909): for `d ≥ 2` and
`(12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)`, the wire bound
`gmRecursiveWireBound d s B` is strictly less than `Protocols.PIR.communication S Q A` for every
perfectly correct and perfectly private single-server IT-PIR scheme over `Fin d → Fin s`. -/
theorem gmRecursiveWireBound_lt_itpir_communication {d s B : ℕ} {S R Q A : Type}
    [Fintype S] [Unique S] [Fintype Q] [Fintype A]
    {P : Protocols.PIR.Scheme (Fin d → Fin s) S R Q A}
    (hcorr : P.IsCorrect) (hpriv : P.IsPrivate)
    (hd : 2 ≤ d)
    (hs : (12 * B + 3) + d * (4 * B + 1) + (2 * B) ^ d < s ^ (d - 1)) :
    gmRecursiveWireBound d s B < Protocols.PIR.communication S Q A :=
  (gmRecursiveWireBound_lt_pow hd hs).trans_le
    (by simpa [Fintype.card_fin] using P.card_le_communication hcorr hpriv)

end Cslib.Crypto.Protocols.PIR.Computational
