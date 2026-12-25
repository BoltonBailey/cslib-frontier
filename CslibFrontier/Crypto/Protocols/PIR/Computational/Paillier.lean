/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Protocols.PIR.Computational.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.Paillier.Security
import CslibFrontier.Languages.Probabilistic.Traverse
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paillier-Based Single-Server Computational Private Information Retrieval (cPIR)

Concrete one-round 2D block-matrix single-server computational Private Information Retrieval (cPIR)
instantiating the matrix paradigm of [KushilevitzOstrovsky1997] with the additively homomorphic
Paillier cryptosystem (`Cslib.Crypto.Paillier`, [KatzLindell2020], Construction 15.11;
[BonehShoup2023], Exercise 11.13, pp. 461–462). Replacing bit-level XOR homomorphism with additive
homomorphism modulo `N` so that each answer ciphertext carries a `B`-bit block (`2 ^ B ≤ N`) gives
a single-recursion-level (2D matrix) block cPIR protocol with full framed worst-case wire length
`(4 * K + 1) + (r + c) * (8 * K + 1)` when generated primes have at most `K` bits — strictly less
than `s * s * B` total database bits (and hence strictly below every single-server one-round or
interactive IT-PIR scheme) whenever `20 * K + 3 < s * B`.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.Computational.paillierEncryptBit`,
  `Cslib.Crypto.Protocols.PIR.Computational.paillierEncryptWord`: single-bit and bitwise multi-bit
  Paillier encryption wrappers.
* `Cslib.Crypto.Protocols.PIR.Computational.paillierInnerProdNat`,
  `Cslib.Crypto.Protocols.PIR.Computational.natDot`: homomorphic inner product modulo `N ^ 2` and
  natural-number dot product.
* `Cslib.Crypto.Protocols.PIR.Computational.paillierBlockMatrixCPIR`: 2D `r × c` matrix
  single-server cPIR over `B`-bit blocks `Fin (2 ^ B)`.
* `Cslib.Crypto.Protocols.PIR.Computational.paillierBitMatrixCPIR`: 2D `r × c` single-bit matrix
  cPIR obtained from `paillierBlockMatrixCPIR` (`B = 1`) via `SingleServerCPIR.comap`.

## Main results

* `Cslib.Crypto.Protocols.PIR.Computational.isPPTOn_paillierEncryptBit`,
  `Cslib.Crypto.Protocols.PIR.Computational.indcpa_paillierBit`,
  `Cslib.Crypto.Protocols.PIR.Computational.wordINDCPA_paillierBit`: `DCR` implies single-bit
  `INDCPA` and bitwise multi-bit `WordINDCPA` for Paillier encryption.
* `Cslib.Crypto.Protocols.PIR.Computational.natCast_paillierInnerProdNat`,
  `Cslib.Crypto.Protocols.PIR.Computational.decryptNat_paillierInnerProdNat_oneHot`: homomorphic
  inner-product invariant in `ZMod (N ^ 2)` and exact decryption on one-hot encrypted queries.
* `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_paillierBlockMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isCorrect_paillierBitMatrixCPIR`: perfect correctness.
* `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_paillierBlockMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.isChosenIndexPrivate_paillierBitMatrixCPIR`: adaptive
  chosen-index computational privacy under `DCR` (implying `IsCompPrivate` via `.isCompPrivate`).
* `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_paillierBlockMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.hasCommBound_paillierBitMatrixCPIR`,
  `Cslib.Crypto.Protocols.PIR.Computational.paillierBlockComm_lt_dbBits`:
  explicit full framed wire-length bounds and strict sublinearity against `s * s * B`.

## Scope and modeling boundaries

* Fixed matrix dimensions `(r, c)` and block width `B` are treated here; growing families with
  uniform honest-party efficiency certificates (`IsEfficient`) live in
  `CslibFrontier.Crypto.Protocols.PIR.Computational.PaillierFamily`.

## References

This module is an **original** Lean formalization of single-level Paillier block-matrix cPIR atop
`Cslib.Crypto.Paillier` and `PIR.Computational.Basic` (not a registered formalization of a cited
theorem from Chang 2004 or Lipmaa 2005).

* [J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Construction 15.11 (Paillier encryption, via `Cslib.Crypto.Paillier`).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Exercise 11.13 (pp. 461–462, additive homomorphism of Paillier encryption).
* [E. Kushilevitz and R. Ostrovsky, *Replication is not needed: single database,
  computationally-private information retrieval*][KushilevitzOstrovsky1997], FOCS 1997,
  pp. 364–373.
* Historical context: P. Paillier (EUROCRYPT 1999, LNCS 1592, pp. 223–238); Y.-C. Chang (ACISP
  2004, LNCS 3108, pp. 50–61); H. Lipmaa (ISC 2005, LNCS 3650, pp. 314–328).
-/

public section

namespace Cslib.Crypto.Protocols.PIR.Computational

open Cslib Cslib.Crypto Cslib.Crypto.BalancedModulus Cslib.Probability Turing.MultiTapeTM
open scoped Cslib.Probability.PMF Encryption

/-! ### Part A: Bitwise Paillier `WordINDCPA` from `DCR` -/

/-- Single-bit Paillier encryption: encrypt `b : Bool` as `1` or `0` in `ℤ_N`. -/
@[expose] noncomputable def paillierEncryptBit (n : ℕ) (pk : List Bool) (b : Bool) :
    ProbComp (List Bool) :=
  Paillier.encrypt n pk (if b then 1 else 0)

/-- Bitwise multi-bit Paillier encryption obtained by applying `Encryption.bitwiseEncrypt` to
`paillierEncryptBit`. -/
@[expose] noncomputable def paillierEncryptWord (n : ℕ) (pk : List Bool) (bits : List Bool) :
    ProbComp (List Bool) :=
  Encryption.bitwiseEncrypt paillierEncryptBit n pk bits

/-- `paillierEncryptBit` is uniformly strict PPT. -/
theorem isPPTOn_paillierEncryptBit :
    IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => paillierEncryptBit n pk b) := by
  have h := Paillier.isPPTOn_encrypt
  unfold encKeyedInput at h ⊢
  realize_ppt [paillierEncryptBit]

/-- Sends a single-bit message selection to the natural-number selection `false ↦ 0`, `true ↦ 1`,
keeping the saved state. -/
@[expose] def bitToNatChoice (c : Encryption.ChoiceOut Bool) : Encryption.ChoiceOut ℕ :=
  { msg₀ := if c.msg₀ then 1 else 0, msg₁ := if c.msg₁ then 1 else 0, state := c.state }

/-- `bitToNatChoice` is computable in polynomial time. -/
theorem computableInPolyTime_bitToNatChoice :
    ComputableInPolyTime bitToNatChoice (Encryption.encChoiceOut encBool)
      (Encryption.encChoiceOut encNat) := by
  realize_ppt [bitToNatChoice]

/-- Adapts a single-bit IND-CPA adversary to a natural-number adversary sending `false ↦ 0` and
`true ↦ 1`. -/
@[expose] def bitToNatAdversary (A : Encryption.Adversary) : Encryption.AdversaryOf ℕ where
  choose n pk := bitToNatChoice <$> A.choose n pk
  guess n st ct := A.guess n st ct

private theorem isPPT_bitToNatAdversary {A : Encryption.Adversary} (hA : A.IsPPT) :
    (bitToNatAdversary A).IsPPT encNat where
  choose := by
    have hc := hA.choose
    have _ := computableInPolyTime_bitToNatChoice
    realize_ppt [bitToNatAdversary]
  guess := hA.guess

/-- Playing the single-bit IND-CPA game for `paillierEncryptBit` against `A` has the same output
distribution as playing `Encryption.gameOn valid` for `Paillier.encrypt` against
`bitToNatAdversary A` at the security parameter `n`, whenever `valid n` accepts the message pairs
in `{0, 1}` that `bitToNatAdversary` submits under a public key `pk` with `1 < ofBits pk`. -/
theorem eval_game_bitToNatAdversary (gen : ℕ → ProbComp BalancedModulus.Desc)
    (valid : ℕ → List Bool → ℕ → ℕ → Bool) (n : ℕ)
    (hvalid : ∀ (pk : List Bool) (m₀ m₁ : ℕ), 1 < ofBits pk → m₀ ≤ 1 → m₁ ≤ 1 →
      valid n pk m₀ m₁ = true)
    (A : Encryption.Adversary) (bit : Bool) :
    ProbComp.eval (Encryption.game (Paillier.keyGen gen) paillierEncryptBit A bit n) =
      ProbComp.eval
        (Encryption.gameOn valid (Paillier.keyGen gen) Paillier.encrypt
          (bitToNatAdversary A) bit n) := by
  rw [Encryption.eval_game, Encryption.eval_gameOn]
  refine PMF.bind_congr_on_support _ _ _ fun pk hpk => ?_
  rw [PMF.mem_support_map_iff] at hpk
  obtain ⟨keys, hkeys, rfl⟩ := hpk
  obtain ⟨d, rfl⟩ := Paillier.exists_of_mem_support_keyGen hkeys
  simp only [bitToNatAdversary, ProbComp.eval_map, PMF.monad_bind_eq_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨b₀, b₁⟩, st⟩ _ => ?_
  have hv : valid n (encNat d.modulus)
      (if b₀ then 1 else 0) (if b₁ then 1 else 0) = true :=
    hvalid _ _ _ ((ofBits_encNat _).symm ▸ d.one_lt_modulus) (by split_ifs <;> omega)
      (by split_ifs <;> omega)
  simp only [Function.comp_apply, bitToNatChoice, hv, ↓reduceIte, paillierEncryptBit]
  cases bit <;> rfl

/-- Single-bit Paillier encryption (`Paillier.keyGen gen`, `paillierEncryptBit`) is `INDCPA`-secure
under `DCR` whenever generated primes have at least `n` bits. -/
theorem indcpa_paillierBit {gen : ℕ → ProbComp BalancedModulus.Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    Encryption.INDCPA (Paillier.keyGen gen) paillierEncryptBit := by
  have hind := Paillier.DCR.indcpaOn_paillier hsize hDCR
  intro A hA
  have hred := hind (bitToNatAdversary A) (isPPT_bitToNatAdversary hA)
  have hgame (n : ℕ) := eval_game_bitToNatAdversary gen Paillier.validMessages n
    fun _ _ _ hpk h₀ h₁ => by
      simp only [Paillier.validMessages, decide_eq_true_eq]
      omega
  simpa only [← hgame] using hred

private theorem modulus_lt_two_pow {d : BalancedModulus.Desc} {K : ℕ}
    (hp : d.p.size ≤ K) : d.modulus < 2 ^ (2 * K) := by
  have hp_lt : d.p < 2 ^ K := (Nat.lt_size_self d.p).trans_le (Nat.pow_le_pow_right (by omega) hp)
  have hq_lt : d.q < 2 ^ K :=
    (Nat.lt_size_self d.q).trans_le (Nat.pow_le_pow_right (by omega) (d.property.size_eq ▸ hp))
  calc d.modulus = d.p * d.q := rfl
    _ < 2 ^ K * 2 ^ K := Nat.mul_lt_mul'' hp_lt hq_lt
    _ = 2 ^ (2 * K) := by rw [← pow_add, two_mul]

/-- Public-key bit-length bound for `Paillier.keyGen`: when every prime drawn by `gen n` has
bit-length at most `K`, every public key in the support of `Paillier.keyGen gen n` has length at
most `2 * K`. -/
theorem length_paillierPublicKey_le {gen : ℕ → ProbComp BalancedModulus.Desc} {n K : ℕ}
    (hupper : ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ K)
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (Paillier.keyGen gen n)).support) :
    keys.1.length ≤ 2 * K := by
  supp_cases hkeys [Paillier.keyGen] with ⟨d, hd, rfl⟩
  exact length_encNat_le_of_lt_two_pow (modulus_lt_two_pow (hupper d hd))

/-- Bitwise multi-bit Paillier encryption (`Paillier.keyGen gen`, `paillierEncryptWord`) is
`WordINDCPA`-secure under `DCR` whenever generated primes have bit-length between `n` and a
polynomially bounded function `sizeBound n`. -/
theorem wordINDCPA_paillierBit {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n)) :
    Encryption.WordINDCPA (Paillier.keyGen gen) paillierEncryptWord :=
  Encryption.INDCPA.wordINDCPA_bitwiseEncrypt_of_publicKey_length_le
    ((Cslib.PolynomiallyBounded.const 2).mul hbound)
    (fun n _ hkeys => length_paillierPublicKey_le (hupper n) hkeys)
    isPPTOn_paillierEncryptBit (indcpa_paillierBit hsize hDCR)

/-! ### Part B: Homomorphic Inner Product over `ℤ_N` -/

/-- Natural-number inner product of two lists `vals` and `es`. -/
@[expose] def natDot : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | v :: vals, e :: es => v * e + natDot vals es

/-- Homomorphic inner product of plaintext coefficients `vals` against Paillier ciphertexts `cts`
modulo `N ^ 2`: computes `∏ j, cts[j] ^ vals[j] mod N ^ 2`. -/
@[expose] def paillierInnerProdNat (N : ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => 1 % N ^ 2
  | _, [] => 1 % N ^ 2
  | v :: vals, c :: cts => powMod (N ^ 2) c v * paillierInnerProdNat N vals cts % N ^ 2

/-- Every `paillierInnerProdNat N vals cts` lies strictly below `N ^ 2` when `N ≠ 0`. -/
theorem paillierInnerProdNat_lt {N : ℕ} (hN : N ≠ 0) (vals cts : List ℕ) :
    paillierInnerProdNat N vals cts < N ^ 2 := by
  have hpos : 0 < N ^ 2 := Nat.pow_pos (Nat.pos_of_ne_zero hN)
  cases vals with
  | nil => exact Nat.mod_lt _ hpos
  | cons _ _ => cases cts <;> exact Nat.mod_lt _ hpos

/-- Algebraic homomorphic inner-product invariant: if each ciphertext `cts[j]` satisfies
`cts[j] ≡ (1 + N) ^ es[j] * r_j ^ N (mod N ^ 2)` for some unit `r_j` coprime to `N`, then
`paillierInnerProdNat N vals cts` encrypts `natDot vals es` with combined randomness coprime to `N`.
-/
theorem natCast_paillierInnerProdNat {N : ℕ} (hN : N ≠ 0)
    (vals cts es : List ℕ) (hvc : vals.length = cts.length) (hce : cts.length = es.length)
    (hcts : ∀ (j : ℕ) (hj : j < cts.length),
      ∃ r : ℕ, r.Coprime N ∧
        (cts[j] : ZMod (N ^ 2)) =
          (1 + (N : ZMod (N ^ 2))) ^ (es[j]'(hce ▸ hj)) * (r : ZMod (N ^ 2)) ^ N) :
    ∃ rF : ℕ, rF.Coprime N ∧
      (paillierInnerProdNat N vals cts : ZMod (N ^ 2)) =
        (1 + (N : ZMod (N ^ 2))) ^ natDot vals es * (rF : ZMod (N ^ 2)) ^ N := by
  induction vals generalizing cts es with
  | nil =>
    cases cts with
    | nil =>
      cases es with
      | nil =>
        refine ⟨1, Nat.coprime_one_left N, ?_⟩
        simp [paillierInnerProdNat, natDot, ZMod.natCast_mod]
      | cons _ _ => simp at hce
    | cons _ _ => simp at hvc
  | cons v vs ih =>
    cases cts with
    | nil => simp at hvc
    | cons c cs =>
      cases es with
      | nil => simp at hce
      | cons e es' =>
        simp only [List.length_cons, Nat.succ.injEq] at hvc hce
        obtain ⟨r₀, hr₀, hc₀⟩ := hcts 0 (by simp)
        simp only [List.getElem_cons_zero] at hc₀
        obtain ⟨rT, hrT, hcT⟩ := ih cs es' hvc hce fun j hj => by
          obtain ⟨r, hr, h⟩ := hcts (j + 1) (by simpa using hj)
          exact ⟨r, hr, h⟩
        refine ⟨r₀ ^ v * rT, (hr₀.pow_left v).mul_left hrT, ?_⟩
        simp only [paillierInnerProdNat, natDot, powMod_of_ne_zero (pow_ne_zero 2 hN),
          ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
        rw [hc₀, hcT]
        rw [pow_add, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_comm e v, mul_comm N v]
        ring

private theorem natDot_eq_zero_of_all_zero (vals es : List ℕ) (hlen : vals.length = es.length)
    (hzero : ∀ (j : ℕ) (hj : j < es.length), es[j] = 0) :
    natDot vals es = 0 := by
  induction vals generalizing es with
  | nil => rfl
  | cons v vs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have he : e = 0 := hzero 0 (by simp)
      have hrest := ih es' hlen fun j hj => hzero (j + 1) (by simpa using hj)
      simp [natDot, he, hrest]

private theorem natDot_indicator (vals es : List ℕ) (hlen : vals.length = es.length)
    (idx : ℕ) (hidx : idx < vals.length) (hself : es[idx]'(hlen ▸ hidx) = 1)
    (hne : ∀ (j : ℕ) (hj : j < es.length), j ≠ idx → es[j] = 0) :
    natDot vals es = vals[idx] := by
  induction vals generalizing es idx with
  | nil => simp at hidx
  | cons v vs ih =>
    cases es with
    | nil => simp at hlen
    | cons e es' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero] at hself ⊢
        have hzero := natDot_eq_zero_of_all_zero vs es' hlen fun j hj =>
          hne (j + 1) (by simpa using hj) (by omega)
        simp [natDot, hself, hzero]
      | succ k =>
        have he0 : e = 0 := hne 0 (by simp) (by omega)
        have htail := ih es' hlen k (Nat.lt_of_succ_lt_succ hidx) hself
          fun j hj hjk => hne (j + 1) (by simpa using hj) (by omega)
        simp [natDot, he0, htail]

/-- Exact one-hot inner-product decryption: for a balanced modulus `d`, if `cts` encrypts the
one-hot indicator vector of column `jStar : Fin c` and `vals[jStar] < d.modulus`, then Paillier
decryption of `paillierInnerProdNat d.modulus vals cts` recovers `vals[jStar]` exactly. -/
theorem decryptNat_paillierInnerProdNat_oneHot (d : BalancedModulus.Desc) {c : ℕ} (jStar : Fin c)
    (vals cts : List ℕ) (hvals : vals.length = c) (hcts : cts.length = c)
    (hv : vals[jStar.val]'(hvals.symm ▸ jStar.isLt) < d.modulus)
    (henc : ∀ (j : ℕ) (hj : j < c),
      ∃ r : ℕ, r.Coprime d.modulus ∧
        (cts[j]'(hcts.symm ▸ hj) : ZMod (d.modulus ^ 2)) =
          (1 + (d.modulus : ZMod (d.modulus ^ 2))) ^ (if j = jStar.val then 1 else 0) *
            (r : ZMod (d.modulus ^ 2)) ^ d.modulus) :
    Paillier.decryptNat d.modulus d.modulus.totient (paillierInnerProdNat d.modulus vals cts) =
      some (vals[jStar.val]'(hvals.symm ▸ jStar.isLt)) := by
  let es : List ℕ := (oneHotBits c jStar).map fun b => if b then 1 else 0
  have hes_len : es.length = c := by simp [es]
  have hN : d.modulus ≠ 0 := by have := d.one_lt_modulus; omega
  obtain ⟨rF, hrF, hcast⟩ :=
    natCast_paillierInnerProdNat hN vals cts es (hvals.trans hcts.symm) (hcts.trans hes_len.symm)
      fun j hj => by
        obtain ⟨r, hr, hcr⟩ := henc j (hcts ▸ hj)
        refine ⟨r, hr, ?_⟩
        have hesj : es[j]'(by simp [es, hcts ▸ hj]) = if j = jStar.val then 1 else 0 := by
          simp [es, getElem_oneHotBits]
        simpa [hesj] using hcr
  have hdec := Paillier.decryptNat_eq d.one_lt_modulus d.coprime_totient
    (paillierInnerProdNat_lt hN vals cts) hrF hcast
  have hdot : natDot vals es = vals[jStar.val]'(hvals.symm ▸ jStar.isLt) :=
    natDot_indicator vals es (hvals.trans hes_len.symm) jStar.val (hvals.symm ▸ jStar.isLt)
      (by simp [es, getElem_oneHotBits])
      fun j _ hne => by simp [es, getElem_oneHotBits, hne]
  rw [hdec, hdot, Nat.mod_eq_of_lt hv]

/-! ### Part C: Block-Entry and Bit-Entry Paillier 2D Matrix Single-Server cPIR -/

/-- Paillier 2D block-matrix single-server cPIR: retrieves a `B`-bit block `x (i*, j*)` from an
`r × c` database of `B`-bit values (`Fin (2 ^ B)`). The client encrypts the `c`-bit column
selector `oneHotBits c j*` bit-by-bit under Paillier; the server evaluates the `r` homomorphic
row inner products modulo `N ^ 2`; the client decrypts row `i*`. -/
@[expose] noncomputable def paillierBlockMatrixCPIR
    (gen : ℕ → ProbComp BalancedModulus.Desc) (r c B : ℕ) :
    SingleServerCPIR (Fin r × Fin c) (Fin (2 ^ B)) where
  query n idx := do
    let (pk, sk) ← Paillier.keyGen gen n
    let ct ← paillierEncryptWord n pk (oneHotBits c idx.2)
    return (sk, encProd encBits encBits (pk, ct))
  answer _ x q :=
    let N := ofBits (undelimit q)
    let cts := (frames (dropDelimited q)).map ofBits
    encList encBits (List.ofFn fun a : Fin r =>
      encNat (paillierInnerProdNat N (List.ofFn fun j : Fin c => (x (a, j)).val) cts))
  reconstruct _ idx sk ans :=
    let v := ofBits ((Paillier.decrypt sk ((frames ans).getD idx.1.val [])).getD [])
    if hv : v < 2 ^ B then ⟨v, hv⟩ else ⟨0, Nat.two_pow_pos B⟩

/-- Paillier 2D bit-matrix single-server cPIR: specialization of `paillierBlockMatrixCPIR` to
single-bit database entries `Bool` on an `r × c` matrix via `SingleServerCPIR.comap`. -/
@[expose] noncomputable def paillierBitMatrixCPIR
    (gen : ℕ → ProbComp BalancedModulus.Desc) (r c : ℕ) :
    SingleServerCPIR (Fin r × Fin c) Bool :=
  (paillierBlockMatrixCPIR gen r c 1).comap id
    (fun x a => if x a then (1 : Fin (2 ^ 1)) else 0) (fun v => decide (v.val = 1))

private theorem exists_of_mem_support_paillierEncryptWord {n : ℕ} {d : BalancedModulus.Desc}
    {bits ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (paillierEncryptWord n (encNat d.modulus) bits)).support) :
    ∃ (ctWords : List (List Bool)) (hlen : ctWords.length = bits.length),
      ct = encList encBits ctWords ∧
      ∀ (j : ℕ) (hj : j < bits.length),
        ∃ r : ℕ, r.Coprime d.modulus ∧
          ctWords[j]'(hlen.symm ▸ hj) =
            encNat (Paillier.ciphertext d.modulus (if bits[j] then 1 else 0) r) := by
  supp_cases hct [paillierEncryptWord, Encryption.bitwiseEncrypt] with ⟨ctWords, hmap, rfl⟩
  rw [ProbComp.mem_support_mapM_iff] at hmap
  have hlen : ctWords.length = bits.length := hmap.length_eq.symm
  refine ⟨ctWords, hlen, rfl, fun j hj => ?_⟩
  exact Paillier.exists_of_mem_support_encrypt ((List.forall₂_iff_get.mp hmap).2 j hj
    (hlen.symm ▸ hj))

/-- Perfect correctness of `paillierBlockMatrixCPIR`: whenever every modulus generated by `gen`
satisfies `2 ^ B ≤ d.modulus`, every `B`-bit block query is recovered with probability `1`. -/
theorem isCorrect_paillierBlockMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {r c B : ℕ} (hB : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, 2 ^ B ≤ d.modulus) :
    (paillierBlockMatrixCPIR gen r c B).IsCorrect := by
  refine SingleServerCPIR.isCorrect_iff_forall_mem_support.mpr fun n x ⟨i, jStar⟩ out hout => ?_
  rw [SingleServerCPIR.run_eq] at hout
  supp_cases hout with ⟨rq, hrq, rfl⟩
  supp_cases hrq [paillierBlockMatrixCPIR] with ⟨keys, hkeys, ct, hct, hpair⟩
  supp_cases hkeys [Paillier.keyGen] with ⟨d, hd, rfl⟩
  cases hpair
  obtain ⟨ctWords, hlen, rfl, hword⟩ := exists_of_mem_support_paillierEncryptWord hct
  have hlen_c : ctWords.length = c := by simpa using hlen
  have hN : d.modulus ≠ 0 := by have := d.one_lt_modulus; omega
  have hcts_len : (ctWords.map ofBits).length = c := by simp [hlen_c]
  let rowVals : List ℕ := List.ofFn fun j : Fin c => (x (i, j)).val
  have hrow_len : rowVals.length = c := by simp [rowVals]
  have hgetRow : rowVals[jStar.val]'(hrow_len.symm ▸ jStar.isLt) = (x (i, jStar)).val := by
    simp [rowVals]
  have hdec := decryptNat_paillierInnerProdNat_oneHot d jStar rowVals (ctWords.map ofBits)
    hrow_len hcts_len (hgetRow ▸ lt_of_lt_of_le (x (i, jStar)).isLt (hB n d hd))
    fun j hj => by
      obtain ⟨rho, hrho, hctj⟩ := hword j (by simp [hj])
      refine ⟨rho, hrho, ?_⟩
      have hcast_ct : (ctWords.map ofBits)[j]'(hcts_len.symm ▸ hj) =
          Paillier.ciphertext d.modulus (if j = jStar.val then 1 else 0) rho := by
        simp only [List.getElem_map, hctj, getElem_oneHotBits, ofBits_encNat, decide_eq_true_eq]
      exact hcast_ct ▸ Paillier.natCast_ciphertext hN _ rho
  rw [hgetRow] at hdec
  have hgetD :
      (List.ofFn fun a : Fin r =>
        encNat (paillierInnerProdNat d.modulus
          (List.ofFn fun j : Fin c => (x (a, j)).val) (ctWords.map ofBits))).getD i.val [] =
      encNat (paillierInnerProdNat d.modulus rowVals (ctWords.map ofBits)) := by
    simp [List.getD, i.isLt, rowVals]
  have hmapBits : ∀ xs : List (List Bool), xs.map encBits = xs := by
    intro xs; induction xs <;> simp [*]
  simp only [paillierBlockMatrixCPIR, undelimit_encProd, dropDelimited_encProd, encBits_apply,
    ofBits_encNat, frames_encList, hmapBits, hgetD, Paillier.decrypt_encNat, d.totient_eq, hdec,
    Option.map_some, Option.getD_some, (x (i, jStar)).isLt, ↓reduceDIte, Fin.eta]

/-- Perfect correctness of `paillierBitMatrixCPIR`: unconditional for every balanced-modulus
generator `gen`, because `2 ^ 1 ≤ d.modulus` holds automatically from `1 < d.modulus`. -/
theorem isCorrect_paillierBitMatrixCPIR (gen : ℕ → ProbComp BalancedModulus.Desc) (r c : ℕ) :
    (paillierBitMatrixCPIR gen r c).IsCorrect :=
  (isCorrect_paillierBlockMatrixCPIR fun _ d _ => d.one_lt_modulus).comap fun x a => by
    cases h : x a <;> simp [h]

/-- The server query of `paillierBlockMatrixCPIR` is `pkCiphertextQuery` on `oneHotBits c idx.2`. -/
theorem eval_serverQuery_paillierBlockMatrixCPIR
    (gen : ℕ → ProbComp BalancedModulus.Desc) (r c B n : ℕ) (idx : Fin r × Fin c) :
    ProbComp.eval ((paillierBlockMatrixCPIR gen r c B).serverQuery n idx) =
      ProbComp.eval (pkCiphertextQuery (Paillier.keyGen gen) paillierEncryptWord n
        (oneHotBits c idx.2)) := by
  rw [SingleServerCPIR.serverQuery_eq, pkCiphertextQuery_eq]
  simp [paillierBlockMatrixCPIR, ProbComp.eval_map, ProbComp.eval_bind]

/-- Adaptive chosen-index computational privacy of `paillierBlockMatrixCPIR` under `DCR` (implying
`IsCompPrivate` via `.isCompPrivate`). -/
theorem isChosenIndexPrivate_paillierBlockMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (r c B : ℕ) (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n))
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (paillierBlockMatrixCPIR gen r c B).IsChosenIndexPrivate encIdx :=
  wordINDCPA_chosenIndexPrivate_of_finite encIdx
    (wordINDCPA_paillierBit hbound hsize hupper hDCR)
    (fun _ _ => by simp)
    (eval_serverQuery_paillierBlockMatrixCPIR gen r c B)

/-- Adaptive chosen-index computational privacy of `paillierBitMatrixCPIR` under `DCR`. -/
theorem isChosenIndexPrivate_paillierBitMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {sizeBound : ℕ → ℕ} (r c : ℕ) (hbound : Cslib.PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ sizeBound n)
    (hDCR : DCR fun n => ProbComp.eval (gen n))
    (encIdx : (Fin r × Fin c) ↪ List Bool) :
    (paillierBitMatrixCPIR gen r c).IsChosenIndexPrivate encIdx :=
  (isChosenIndexPrivate_paillierBlockMatrixCPIR r c 1 hbound hsize hupper hDCR encIdx).comap
    (ComputableInPolyTime.id' (encIn := encIdx)) _ _

/-! #### Explicit Wire-Length Communication Bounds and Block-cPIR Sublinearity -/

private theorem length_encNat_lt_sq_le {d : BalancedModulus.Desc} {K y : ℕ}
    (hp : d.p.size ≤ K) (hy : y < d.modulus ^ 2) :
    (encNat y).length ≤ 4 * K := by
  have hN := modulus_lt_two_pow hp
  have hsq : d.modulus ^ 2 < 2 ^ (4 * K) := by
    calc d.modulus ^ 2 = d.modulus * d.modulus := sq d.modulus
      _ < 2 ^ (2 * K) * 2 ^ (2 * K) := Nat.mul_lt_mul'' hN hN
      _ = 2 ^ (4 * K) := by rw [← pow_add]; congr 1; omega
  exact length_encNat_le_of_lt_two_pow (hy.trans hsq)

private theorem length_paillierCiphertext_query_le {n c K : ℕ} {d : BalancedModulus.Desc}
    {jStar : Fin c} {ct : List Bool} (hp : d.p.size ≤ K)
    (hct : ct ∈ (ProbComp.eval (paillierEncryptWord n (encNat d.modulus)
      (oneHotBits c jStar))).support) :
    (encProd encBits encBits (encNat d.modulus, ct)).length ≤
      (4 * K + 1) + c * (8 * K + 1) := by
  obtain ⟨ctWords, hlen, rfl, hword⟩ := exists_of_mem_support_paillierEncryptWord hct
  have hlen_c : ctWords.length = c := by simpa using hlen
  have hpos : 0 < d.modulus ^ 2 := Nat.pow_pos (by have := d.one_lt_modulus; omega)
  have hpk : (encNat d.modulus).length ≤ 2 * K :=
    length_encNat_le_of_lt_two_pow (modulus_lt_two_pow hp)
  have hws : ∀ w ∈ ctWords, (encBits w).length ≤ 4 * K := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨_, _, hctj⟩ := hword j (by simp [hlen_c ▸ hj])
    rw [hctj, encBits_apply]
    exact length_encNat_lt_sq_le hp (Nat.mod_lt _ hpos)
  have hct_len : (encList encBits ctWords).length ≤ c * (8 * K + 1) := by
    have h1 := length_encList_le_mul encBits hlen_c.le hws
    rwa [show 2 * (4 * K) + 1 = 8 * K + 1 by ring] at h1
  enc_len

/-- Worst-case wire-length communication bound for `paillierBlockMatrixCPIR`: when every generated
prime has bit-length at most `K n`, total query-plus-answer wire length is at most
`(4 * K n + 1) + (r + c) * (8 * K n + 1)`. -/
theorem hasCommBound_paillierBlockMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {K : ℕ → ℕ} (r c B : ℕ)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ K n) :
    (paillierBlockMatrixCPIR gen r c B).HasCommBound
      (fun n => (4 * K n + 1) + (r + c) * (8 * K n + 1)) := by
  intro n x idx sk q hsupp
  supp_cases hsupp [paillierBlockMatrixCPIR] with ⟨keys, hkeys, ct, hct, hpair⟩
  supp_cases hkeys [Paillier.keyGen] with ⟨d, hd, rfl⟩
  rcases hpair with ⟨rfl, rfl⟩
  dsimp only
  have hp := hupper n d hd
  have hN : d.modulus ≠ 0 := by have := d.one_lt_modulus; omega
  have hq_len := length_paillierCiphertext_query_le hp hct
  have hans_ws :
      ∀ w ∈ (List.ofFn fun a : Fin r =>
          encNat (paillierInnerProdNat d.modulus
            (List.ofFn fun j : Fin c => (x (a, j)).val)
            ((frames ct).map ofBits))),
        (encBits w).length ≤ 4 * K n := by
    intro w hw
    rw [List.mem_ofFn] at hw
    obtain ⟨a, rfl⟩ := hw
    exact length_encNat_lt_sq_le hp (paillierInnerProdNat_lt hN _ _)
  have hans_len :
      ((paillierBlockMatrixCPIR gen r c B).answer n x
        (encProd encBits encBits (encNat d.modulus, ct))).length ≤ r * (8 * K n + 1) := by
    simp only [paillierBlockMatrixCPIR, undelimit_encProd_encBits, dropDelimited_encProd_encBits,
      ofBits_encNat]
    have h1 := length_encList_le_mul encBits (by simp : (List.ofFn _).length ≤ r) hans_ws
    rwa [show 2 * (4 * K n) + 1 = 8 * K n + 1 by ring] at h1
  have hcomb : (r + c) * (8 * K n + 1) = r * (8 * K n + 1) + c * (8 * K n + 1) := by ring
  omega

/-- Worst-case wire-length communication bound for `paillierBitMatrixCPIR`. -/
theorem hasCommBound_paillierBitMatrixCPIR {gen : ℕ → ProbComp BalancedModulus.Desc}
    {K : ℕ → ℕ} (r c : ℕ)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, d.p.size ≤ K n) :
    (paillierBitMatrixCPIR gen r c).HasCommBound
      (fun n => (4 * K n + 1) + (r + c) * (8 * K n + 1)) :=
  (hasCommBound_paillierBlockMatrixCPIR r c 1 hupper).comap

/-- Strict sublinearity of Paillier block-cPIR communication against total database bit size:
on a square `s × s` matrix of `B`-bit blocks, the worst-case wire bound
`(4 * K + 1) + (s + s) * (8 * K + 1)` is strictly less than `s * s * B` whenever
`20 * K + 3 < s * B`. -/
theorem paillierBlockComm_lt_dbBits {s B K : ℕ} (h : 20 * K + 3 < s * B) :
    (4 * K + 1) + (s + s) * (8 * K + 1) < s * s * B := by
  have hs : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0, zero_mul] at h
    omega
  have h1 : 4 * K + 1 ≤ s * (4 * K + 1) := Nat.le_mul_of_pos_left _ hs
  nlinarith [Nat.mul_lt_mul_of_pos_left h hs]

end Cslib.Crypto.Protocols.PIR.Computational
