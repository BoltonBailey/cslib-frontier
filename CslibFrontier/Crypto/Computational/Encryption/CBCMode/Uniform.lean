/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CBCMode
public import CslibFrontier.Crypto.Computational.Encryption.IVStream.Reduction
public import CslibFrontier.Crypto.Computational.PseudorandomPermutation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Foundations.Data.BitString.List.Rows
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.QueryCount.Iterate
import CslibFrontier.Probability.BitString
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.Flatten
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.CompleteRows

/-!
# Cipher block chaining with a random IV from a uniform block cipher

Cipher block chaining (CBC) with a random initialization vector ([BonehShoup2023], Section 5.4.3,
printed p. 194) encrypts a message of `v` blocks `m[0], …, m[v - 1]` under a key `k` by drawing a
uniform initial value `c[0] = iv` and computing `c[j + 1] = E(k, c[j] ⊕ m[j])`, outputting
`c[0] ++ c[1] ++ … ++ c[v]`; decryption recovers `m[j] = c[j] ⊕ D(k, c[j + 1])`. Unlike CTR and OFB
modes, CBC decryption applies the block cipher's inverse `D`, so the cipher
(`BlockCipher.cbcEncrypt`, `BlockCipher.cbcDecrypt`) is parameterized by an arbitrary uniform
`E : BlockCipher` with key length `E.keyLen n` and block length `E.blockLen n` (with no `id`
restriction on either schedule), built from the width-parameterized core `cbcWordEncrypt` and
`cbcWordDecrypt` via `ivModeEncrypt` and `ivModeDecrypt` with the chained bodies `cbcWordBody` and
`cbcWordDecBody` (truncating each step output to the block width so encryption and decryption are
polynomial-time on arbitrary keys, which changes nothing on valid outputs).

Security is many-query left-or-right CPA security (`SymmetricINDCPAOn`, Attack Game 5.2 and
Definition 5.2) on equal-length pairs of whole blocks (`blockPairValid`), in the standard model,
against uniform strict oracle-PPT adversaries. For a `BlockCipher` `E`, the distinguisher
`E.cbcToPrpDistinguisher adversary bit` runs `ivModeToPrfDistinguisher cbcBodyQueries` at block
width `E.blockLen n` on `adversary n []`, answering each admissible pair by drawing a uniform
`E.blockLen n`-bit initial value and querying its encryption oracle sequentially on `c[j] ⊕ m[j]`.

1. `E.cbcToPrpDistinguisher adversary bit` is uniform strict oracle PPT whenever the adversary is
   (`BlockCipher.isOraclePPT_cbcToPrpDistinguisher`).
2. Against `E.prpRealGame`, it has the exact output law of `adversary` in the random-IV CBC CPA
   game for `E.cbcEncrypt` with challenge bit `bit`
   (`BlockCipher.eval_prpRealGame_cbcToPrpDistinguisher`).
3. Against a uniform random permutation, for an adversary whose requests have at most `L` bits, it
   has the output law of the typed CBC experiment (`CBCMode.lean`), giving the concrete block-cipher
   bound `BlockCipher.advantage_cbcEncrypt_le` (after Theorem 5.4, (5.22)) and the asymptotic CPA
   security theorem `BlockCipher.PRP.indcpa_cbcEncrypt` ([BonehShoup2023], Theorem 5.4, for any
   `E : BlockCipher` with `E.PRP` and super-polynomial block space
   `Negligible fun n => ((2 : ℝ≥0) ^ E.blockLen n)⁻¹`).

## Deviations from Theorem 5.4

* **Any number of whole blocks.** Section 5.4.3 fixes a poly-bounded `ℓ` and the message space
  `X^{≤ℓ}`. Here `blockPairValid` admits equal-length pairs of any number of whole
  `E.blockLen n`-bit blocks, which implies the statement for every `ℓ` (a PPT adversary can only
  write polynomially long requests).
* **Two fixed-bit distinguishers and a cruder collision term.** As in
  `CslibFrontier/Crypto/Computational/Encryption/CTRMode/Uniform.lean` and
  `CslibFrontier/Crypto/Computational/Encryption/OFBMode/Uniform.lean`,
  `BlockCipher.advantage_cbcEncrypt_le` sums the PRP advantages of the `false` and `true`
  distinguishers instead of one coin-flipping distinguisher with factor `2`, and bounds the total
  encrypted blocks of `Q` requests of at most `L` bits by `Q * L`, giving the additive term
  `4 * ((Q * L).choose 2 / 2 ^ E.blockLen n)` rather than `(5.22)`'s `2 Q ^ 2 ℓ ^ 2 / N` for `ℓ`
  blocks per request.
* **Uniform strict oracle-PPT adversaries** in place of concrete/circuit adversaries, following the
  asymptotic reading of [BonehShoup2023], Sections 2.3 and 4.1.5.

## Main definitions

* `Cslib.Crypto.cbcWordBody`, `Cslib.Crypto.cbcWordDecBody`: the CBC encryption and decryption
  bodies after the initial value.
* `Cslib.Crypto.cbcWordEncrypt`, `Cslib.Crypto.cbcWordDecrypt`: width-parameterized random-IV CBC
  encryption and decryption core.
* `Cslib.Crypto.BlockCipher.cbcEncrypt`, `Cslib.Crypto.BlockCipher.cbcDecrypt`: random-IV CBC
  encryption and decryption for an arbitrary `BlockCipher`.
* `Cslib.Crypto.cbcBodyStep`, `Cslib.Crypto.cbcBodyQueries`: the CBC body computed from a function
  oracle.
* `Cslib.Crypto.BlockCipher.cbcToPrpDistinguisher`: the certified function-oracle block-cipher
  reduction.

## Main results

* `Cslib.Crypto.cbcWordDecrypt_cbcWordEncrypt`,
  `Cslib.Crypto.BlockCipher.cbcDecrypt_cbcEncrypt`: round-trip decryption correctness.
* `Cslib.Crypto.BlockCipher.isPPTOn_cbcEncrypt`,
  `Cslib.Crypto.BlockCipher.computableInPolyTime_cbcDecrypt`: efficiency of the honest algorithms.
* `Cslib.Crypto.run_cbcBodyQueries`: `cbcBodyQueries` computes `cbcWordBody` against any
  deterministic oracle.
* `Cslib.Crypto.BlockCipher.isOraclePPT_cbcToPrpDistinguisher`,
  `Cslib.Crypto.isQueryBounded_cbcBodyQueries`,
  `Cslib.Crypto.BlockCipher.isQueryBounded_cbcToPrpDistinguisher`: strict oracle-PPT and
  oracle-query certificates for `cbcBodyQueries` and the block-cipher reduction.
* `Cslib.Crypto.BlockCipher.eval_prpRealGame_cbcToPrpDistinguisher`: exact real-game bridge.
* `Cslib.Crypto.BlockCipher.advantage_cbcEncrypt_le`: concrete word-level CPA bound (after
  Theorem 5.4, (5.22)).
* `Cslib.Crypto.BlockCipher.PRP.indcpa_cbcEncrypt`: CBC mode with a random IV is CPA-secure for any
  `BlockCipher.PRP` with super-polynomial block space ([BonehShoup2023], Theorem 5.4).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.3 (Attack Game 5.2 and Definition 5.2, printed pp. 181–182), Section 5.4.3 (random-IV
  CBC, Theorem 5.4 and equation (5.22), printed pp. 194–199), and Section 4.4.3 (Theorems 4.4 and
  4.6 and Corollary 4.5, printed pp. 134–136).
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

/-! ### The cipher -/

/-- The CBC ciphertext body (after the initial value `iv`) of the `msg.length / n` blocks of `msg`
under `encFamily k`: starting from `(iv, [])`, XOR the current chaining block with the next `n`-bit
message block, apply `encFamily k` truncated to `n` bits, and append it to the body so far. -/
@[expose]
def cbcWordBody (encFamily : List Bool → List Bool → List Bool) (n : ℕ) (k iv msg : List Bool) :
    List Bool :=
  ((BitString.listRows (msg.length / n) n msg).foldl
    (fun (prev, acc) block =>
      let c := (encFamily k (List.zipWith xor prev block)).take n
      (c, acc ++ c))
    (iv, [])).2

/-- Random-IV CBC encryption ([BonehShoup2023], Section 5.4.3, printed pp. 194–195): draw a uniform
`n`-bit initial value `iv` and output `iv` followed by `cbcWordBody encFamily n k iv msg`. -/
@[expose]
noncomputable def cbcWordEncrypt (encFamily : List Bool → List Bool → List Bool) :
    ℕ → List Bool → List Bool → ProbComp (List Bool) :=
  ivModeEncrypt (cbcWordBody encFamily)

/-- The CBC decryption body (from initial value `iv` and ciphertext body `body`): recover each
`n`-bit plaintext block as the XOR of the previous ciphertext block with `decFamily k` of the
current ciphertext block (truncated to `n` bits). -/
@[expose]
def cbcWordDecBody (decFamily : List Bool → List Bool → List Bool) (n : ℕ)
    (k iv body : List Bool) : List Bool :=
  ((BitString.listRows (body.length / n) n body).foldl
    (fun (prev, acc) block =>
      (block, acc ++ List.zipWith xor prev ((decFamily k block).take n)))
    (iv, [])).2

/-- Random-IV CBC decryption ([BonehShoup2023], Section 5.4.3, printed p. 194): accept an `n`-bit
initial value followed by whole `n`-bit ciphertext blocks (`ivModeDecrypt`), and recover the
plaintext blocks via `cbcWordDecBody`. Malformed ciphertexts (shorter than `n` bits, or whose body
is not a multiple of `n` bits) return `none`. -/
@[expose]
def cbcWordDecrypt (decFamily : List Bool → List Bool → List Bool) :
    ℕ → List Bool → List Bool → Option (List Bool) :=
  ivModeDecrypt (cbcWordDecBody decFamily)

/-- Block-list representation of the CBC encryption chain under `g`. -/
private def cbcChainWords (g : List Bool → List Bool) (n : ℕ) :
    List Bool → List (List Bool) → List (List Bool)
  | _, [] => []
  | prev, m :: ms =>
    let c := (g (List.zipWith xor prev m)).take n
    c :: cbcChainWords g n c ms

private theorem foldl_cbcStep_eq (g : List Bool → List Bool) (n : ℕ) (prev acc : List Bool)
    (ms : List (List Bool)) :
    (ms.foldl
      (fun (p, a) block =>
        let c := (g (List.zipWith xor p block)).take n
        (c, a ++ c))
      (prev, acc)).2 =
      acc ++ (cbcChainWords g n prev ms).flatten := by
  induction ms generalizing prev acc with
  | nil => simp [cbcChainWords]
  | cons m ms ih =>
    simp only [List.foldl_cons, cbcChainWords, List.flatten_cons]
    rw [ih, List.append_assoc]

private theorem cbcWordBody_eq_flatten_cbcChainWords
    (encFamily : List Bool → List Bool → List Bool) (n : ℕ) (k iv msg : List Bool) :
    cbcWordBody encFamily n k iv msg =
      (cbcChainWords (encFamily k) n iv (BitString.listRows (msg.length / n) n msg)).flatten := by
  rw [cbcWordBody, foldl_cbcStep_eq, List.nil_append]

private theorem length_cbcChainWords {g : List Bool → List Bool} {n : ℕ} (prev : List Bool)
    (ms : List (List Bool)) :
    (cbcChainWords g n prev ms).length = ms.length := by
  induction ms generalizing prev with
  | nil => rfl
  | cons m ms ih => simp [cbcChainWords, ih]

private theorem length_of_mem_cbcChainWords {g : List Bool → List Bool} {n : ℕ}
    (hg : ∀ x : List Bool, x.length = n → (g x).length = n)
    {prev : List Bool} (hprev : prev.length = n) {ms : List (List Bool)}
    (hms : ∀ m ∈ ms, m.length = n) {c : List Bool} (hc : c ∈ cbcChainWords g n prev ms) :
    c.length = n := by
  induction ms generalizing prev with
  | nil => simp [cbcChainWords] at hc
  | cons m ms ih =>
    have hc' : ((g (List.zipWith xor prev m)).take n).length = n := by
      rw [List.length_take, hg _ (by simp [hprev, hms m List.mem_cons_self]), Nat.min_self]
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hc'
    · exact ih hc' (fun b hb => hms b (List.mem_cons_of_mem _ hb)) hc

private theorem foldl_cbcDecStep_cbcChainWords {g gInv : List Bool → List Bool} {n : ℕ}
    (hg : ∀ x : List Bool, x.length = n → (g x).length = n)
    (hinv : ∀ x : List Bool, x.length = n → gInv (g x) = x)
    {prev : List Bool} (hprev : prev.length = n) (acc : List Bool) {ms : List (List Bool)}
    (hms : ∀ m ∈ ms, m.length = n) :
    ((cbcChainWords g n prev ms).foldl
      (fun (p, a) block => (block, a ++ List.zipWith xor p ((gInv block).take n)))
      (prev, acc)).2 = acc ++ ms.flatten := by
  induction ms generalizing prev acc with
  | nil => simp [cbcChainWords]
  | cons m ms ih =>
    have hm : m.length = n := hms m List.mem_cons_self
    have hxor : (List.zipWith xor prev m).length = n := by simp [hprev, hm]
    have hgLen : (g (List.zipWith xor prev m)).length = n := hg _ hxor
    simp only [cbcChainWords, List.foldl_cons, List.take_of_length_le hgLen.le, hinv _ hxor,
      List.take_of_length_le hxor.le, BitString.zipWith_xor_self_left prev m (hprev.trans hm.symm),
      List.flatten_cons]
    rw [ih hgLen (acc ++ m) fun b hb => hms b (List.mem_cons_of_mem _ hb), List.append_assoc]

/-- **Decryption inverts encryption** on whole-block messages whenever `encFamily k` preserves
`n`-bit blocks and `decFamily k` left-inverts `encFamily k` on `n`-bit blocks. -/
theorem cbcWordDecrypt_cbcWordEncrypt {encFamily decFamily : List Bool → List Bool → List Bool}
    {n : ℕ} {k : List Bool}
    (hlen : ∀ block : List Bool, block.length = n → (encFamily k block).length = n)
    (hinv : ∀ block : List Bool, block.length = n → decFamily k (encFamily k block) = block)
    {msg : List Bool} (hmsg : msg.length % n = 0)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (cbcWordEncrypt encFamily n k msg)).support) :
    cbcWordDecrypt decFamily n k ct = some msg := by
  set ms := BitString.listRows (msg.length / n) n msg
  have hms : ∀ m ∈ ms, m.length = n := fun _ hm => BitString.length_of_mem_listRows hm
  have hcs (iv : List Bool) (hivLen : iv.length = n) :
      ∀ c ∈ cbcChainWords (encFamily k) n iv ms, c.length = n :=
    fun _ hc => length_of_mem_cbcChainWords hlen hivLen hms hc
  have hbodyLen (iv : List Bool) (hivLen : iv.length = n) :
      (cbcWordBody encFamily n k iv msg).length = msg.length := by
    rw [cbcWordBody_eq_flatten_cbcChainWords, List.length_flatten,
      List.map_congr_left (hcs iv hivLen), List.map_const', List.sum_replicate_nat,
      length_cbcChainWords, BitString.length_listRows,
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmsg)]
  refine ivModeDecrypt_ivModeEncrypt hbodyLen (fun iv hivLen => ?_) hmsg hct
  rw [cbcWordDecBody, hbodyLen iv hivLen, cbcWordBody_eq_flatten_cbcChainWords]
  nth_rw 1 [← BitString.length_listRows (msg.length / n) n msg,
    ← length_cbcChainWords (g := encFamily k) iv ms]
  rw [BitString.listRows_flatten _ (hcs iv hivLen),
    foldl_cbcDecStep_cbcChainWords hlen hinv hivLen [] hms, List.nil_append]
  exact BitString.flatten_listRows_of_length
    (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmsg)).symm

/-- Random-IV CBC encryption for an arbitrary uniform `BlockCipher` `E` ([BonehShoup2023],
Section 5.4.3, printed p. 194): at parameter `n`, draw a uniform `E.blockLen n`-bit initial
value `iv` and output `iv` followed by `cbcWordBody (E.encrypt n) (E.blockLen n) k iv msg`. -/
@[expose]
noncomputable def BlockCipher.cbcEncrypt (E : BlockCipher) (n : ℕ) (k msg : List Bool) :
    ProbComp (List Bool) :=
  ivModeEncrypt (cbcWordBody (E.encrypt n)) (E.blockLen n) k msg

/-- Random-IV CBC decryption for an arbitrary uniform `BlockCipher` `E` ([BonehShoup2023],
Section 5.4.3, printed p. 194): accept an `E.blockLen n`-bit initial value followed by whole
`E.blockLen n`-bit ciphertext blocks (`ivModeDecrypt`), and recover the plaintext blocks via
`cbcWordDecBody (E.decrypt n)`. -/
@[expose]
def BlockCipher.cbcDecrypt (E : BlockCipher) (n : ℕ) (k ct : List Bool) : Option (List Bool) :=
  ivModeDecrypt (cbcWordDecBody (E.decrypt n)) (E.blockLen n) k ct

/-- For every `BlockCipher` `E`, `E.cbcDecrypt` inverts `E.cbcEncrypt` on whole-block messages
under `E.keyLen n`-bit keys. -/
theorem BlockCipher.cbcDecrypt_cbcEncrypt (E : BlockCipher) {n : ℕ} {k : List Bool}
    (hk : k.length = E.keyLen n) {msg : List Bool} (hmsg : msg.length % E.blockLen n = 0)
    {ct : List Bool} (hct : ct ∈ (ProbComp.eval (E.cbcEncrypt n k msg)).support) :
    E.cbcDecrypt n k ct = some msg :=
  cbcWordDecrypt_cbcWordEncrypt (fun block hb => E.length_encrypt n k block hk hb)
    (fun block hb => E.decrypt_encrypt n k block hk hb) hmsg hct

/-! ### Efficiency of the honest algorithms -/

/-- Shared CBC chaining fold parameters `(par, width, key)`. -/
private structure CBCFoldPar where
  /-- Security/index parameter passed to the block cipher family (`encUnary`). -/
  par : ℕ
  /-- Block width in bits (`encUnary`). -/
  width : ℕ
  /-- Block cipher key bits (`encBits`). -/
  key : List Bool

/-- Bit-for-bit encoding of `CBCFoldPar` matching `encProd encUnary (encProd encUnary encBits)`:
framed unary `par`, framed unary `width`, then `encBits` `key`. -/
private enc_structure encCBCFoldPar : CBCFoldPar where
  par : encUnary,
  width : encUnary,
  key : encBits

private theorem computableInPolyTime_cbcWordBody_param
    {encFamily : ℕ → List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun ((n, k, x) : ℕ × List Bool × List Bool) => encFamily n k x)
      (encProd encUnary (encProd encBits encBits)) encBits)
    {α : Type} {input : α ↪ List Bool} {par width : α → ℕ} {k iv msg : α → List Bool}
    (hpar : ComputableInPolyTime par input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hk : ComputableInPolyTime k input encBits)
    (hiv : ComputableInPolyTime iv input encBits)
    (hmsg : ComputableInPolyTime msg input encBits) :
    ComputableInPolyTime
      (fun a => cbcWordBody (encFamily (par a)) (width a) (k a) (iv a) (msg a))
      input encBits := by
  let EState := encProd encBits encBits
  let step (pwk : CBCFoldPar) (st : List Bool × List Bool) (block : List Bool) :=
    let c := (encFamily pwk.par pwk.key (List.zipWith xor st.1 block)).take pwk.width
    (c, st.2 ++ c)
  have hblocks := ComputableInPolyTime.bitsCompleteRowsWithInput hwidth hmsg
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encBits) (encL := encList encBits) (encP := encCBCFoldPar) (encB := EState)
    (par := fun a => (⟨par a, width a, k a⟩ : CBCFoldPar))
    (list := fun a => BitString.listRows ((msg a).length / width a) (width a) (msg a))
    (init := fun a => (iv a, ([] : List Bool)))
    (step := step)
    (by realize_ppt) hblocks (by realize_ppt) (by realize_ppt [step])
    (growth := fun a => 3 * width a) ((PolyBounded.const 3).mul hwidth.polyBounded)
    (fun a (prev, acc) block _ => by
      have htake := List.length_take_le (width a)
        (encFamily (par a) (k a) (List.zipWith xor prev block))
      simp only [EState, step, length_encProd, encBits_apply, List.length_append]
      omega)
  exact (ComputableInPolyTime.snd encBits encBits).comp hfold

private theorem computableInPolyTime_cbcWordDecBody_param
    {decFamily : ℕ → List Bool → List Bool → List Bool}
    (hpoly : ComputableInPolyTime (fun ((n, k, y) : ℕ × List Bool × List Bool) => decFamily n k y)
      (encProd encUnary (encProd encBits encBits)) encBits)
    {α : Type} {input : α ↪ List Bool} {par width : α → ℕ} {k iv body : α → List Bool}
    (hpar : ComputableInPolyTime par input encUnary)
    (hwidth : ComputableInPolyTime width input encUnary)
    (hk : ComputableInPolyTime k input encBits)
    (hiv : ComputableInPolyTime iv input encBits)
    (hbody : ComputableInPolyTime body input encBits) :
    ComputableInPolyTime
      (fun a => cbcWordDecBody (decFamily (par a)) (width a) (k a) (iv a) (body a))
      input encBits := by
  let EState := encProd encBits encBits
  let step (pwk : CBCFoldPar) (st : List Bool × List Bool) (block : List Bool) :=
    (block, st.2 ++ List.zipWith xor st.1 ((decFamily pwk.par pwk.key block).take pwk.width))
  have hblocks := ComputableInPolyTime.bitsCompleteRowsWithInput hwidth hbody
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encBits) (encL := encList encBits) (encP := encCBCFoldPar) (encB := EState)
    (par := fun a => (⟨par a, width a, k a⟩ : CBCFoldPar))
    (list := fun a => BitString.listRows ((body a).length / width a) (width a) (body a))
    (init := fun a => (iv a, ([] : List Bool)))
    (step := step)
    (by realize_ppt) hblocks (by realize_ppt) (by realize_ppt [step])
    (growth := fun a => 3 * width a) ((PolyBounded.const 3).mul hwidth.polyBounded)
    (fun a (prev, acc) block hmem => by
      have hblk : block.length = width a := BitString.length_of_mem_listRows hmem
      have htake := List.length_take_le (width a) (decFamily (par a) (k a) block)
      have hzip : (List.zipWith xor prev
          ((decFamily (par a) (k a) block).take (width a))).length ≤ width a := by
        rw [List.length_zipWith]
        omega
      simp only [EState, step, length_encProd, encBits_apply, List.length_append, hblk]
      omega)
  exact (ComputableInPolyTime.snd encBits encBits).comp hfold

/-- For every `BlockCipher` `E`, `E.cbcEncrypt` is uniformly strict PPT in `(n, k, msg)`. -/
theorem BlockCipher.isPPTOn_cbcEncrypt (E : BlockCipher) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ((n, k, msg) : ℕ × List Bool × List Bool) => E.cbcEncrypt n k msg) := by
  have _ := computableInPolyTime_cbcWordBody_param E.encrypt_polyTime
    (input := encProd (encKeyedInput encBits) encBits)
    (par := fun p => p.1.1) (width := fun p => E.blockLen p.1.1)
    (k := fun p => p.1.2.1) (iv := fun p => p.2) (msg := fun p => p.1.2.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [BlockCipher.cbcEncrypt, ivModeEncrypt]

/-- For every `BlockCipher` `E`, `E.cbcDecrypt` is computable in polynomial time on `(n, k, ct)`. -/
theorem BlockCipher.computableInPolyTime_cbcDecrypt (E : BlockCipher) :
    ComputableInPolyTime
      (fun ((n, k, ct) : ℕ × List Bool × List Bool) => E.cbcDecrypt n k ct)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  have _ := computableInPolyTime_cbcWordDecBody_param E.decrypt_polyTime
    (input := encKeyedInput encBits)
    (par := fun p => p.1) (width := fun p => E.blockLen p.1)
    (k := fun p => p.2.1) (iv := fun p => p.2.2.take (E.blockLen p.1))
    (body := fun p => p.2.2.drop (E.blockLen p.1))
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [BlockCipher.cbcDecrypt, ivModeDecrypt]

/-! ### Certified function-oracle reduction -/

/-- One CBC encryption query step: send the XOR of the chaining block `prev` and the next message
block to the function oracle, keep at most `n` bits of the reply as the next chaining block, and
append it to the ciphertext body so far. -/
def cbcBodyStep (n : ℕ) :
    List (List Bool) × List Bool × List Bool →
      FunctionOracleComp Unit (List (List Bool) × List Bool × List Bool)
  | (blocks, prev, acc) =>
    (fun c => (blocks.tail, c, acc ++ c)) <$>
      (List.take n <$>
        ProbOracleComp.query ((), List.zipWith xor prev (blocks.headD [])))

/-- The CBC ciphertext body of `msg` from initial value `iv`, computed with one query to the
function oracle per `n`-bit block. -/
def cbcBodyQueries (n : ℕ) (iv msg : List Bool) : FunctionOracleComp Unit (List Bool) :=
  let blocks := BitString.listRows (msg.length / n) n msg
  (fun (_, _, acc) => acc) <$> OracleComp.iterate blocks.length (cbcBodyStep n) (blocks, iv, [])

/-- The width-parameterized function-oracle distinguisher built from a left-or-right CPA adversary
against random-IV CBC mode: run the adversary and answer each admissible whole-block pair
`(m₀, m₁)` by drawing a uniform `n`-bit initial value `iv` and computing the CBC ciphertext body of
the selected message via `cbcBodyQueries`; inadmissible requests are answered with `[]` and no
query. -/
private noncomputable abbrev cbcToPrfDistinguisher (adversary : OracleDistinguisher) (bit : Bool) :
    OracleDistinguisher :=
  ivModeToPrfDistinguisher cbcBodyQueries adversary bit

/-- Answered by any deterministic oracle `g`, `cbcBodyQueries` computes `cbcWordBody` for `g`. -/
theorem run_cbcBodyQueries {n : ℕ} (g : List Bool → List Bool) (iv msg : List Bool) :
    (cbcBodyQueries n iv msg).run (fun request => pure (g request.2)) =
      pure (cbcWordBody (fun _ x => g x) n [] iv msg) := by
  have hloop (xs : List (List Bool)) (prev acc : List Bool) :
      ProbOracleComp.run (OracleComp.iterate xs.length (cbcBodyStep n) (xs, prev, acc))
        (fun request => pure (g request.2)) =
      pure ([], xs.foldl
        (fun (p, a) block =>
          let c := (g (List.zipWith xor p block)).take n
          (c, a ++ c))
        (prev, acc)) := by
    induction xs generalizing prev acc with
    | nil => rfl
    | cons m xs ih =>
      simp only [List.length_cons, OracleComp.iterate_succ_bind, ProbOracleComp.run_bind,
        cbcBodyStep, List.headD_cons, List.tail_cons, ProbOracleComp.run_map,
        ProbOracleComp.run_query, map_pure, pure_bind, List.foldl_cons]
      exact ih _ _
  rw [cbcBodyQueries, ProbOracleComp.run_map, hloop, map_pure, cbcWordBody]

/-- `cbcBodyQueries n iv msg` makes at most `msg.length / n` queries to its function oracle. -/
theorem isQueryBounded_cbcBodyQueries (n : ℕ) (iv msg : List Bool) :
    (cbcBodyQueries n iv msg).IsQueryBounded (msg.length / n) := by
  unfold cbcBodyQueries
  refine (OracleComp.isCostBounded_map_iff _ _ _).mpr ?_
  have h := OracleComp.IsCostBounded.iterate (step := cbcBodyStep n)
    (fun st => by
      unfold cbcBodyStep
      exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)))
    (BitString.listRows (msg.length / n) n msg).length
    (BitString.listRows (msg.length / n) n msg, iv, [])
  simpa only [BitString.length_listRows, Nat.mul_one] using h

private theorem cbcChainWords_congr_of_length {g₁ g₂ : List Bool → List Bool} {n : ℕ}
    (hg₁ : ∀ x : List Bool, x.length = n → (g₁ x).length = n)
    (heq : ∀ x : List Bool, x.length = n → g₁ x = g₂ x)
    {prev : List Bool} (hprev : prev.length = n) {ms : List (List Bool)}
    (hms : ∀ m ∈ ms, m.length = n) :
    cbcChainWords g₁ n prev ms = cbcChainWords g₂ n prev ms := by
  induction ms generalizing prev with
  | nil => rfl
  | cons m ms ih =>
    have hm : m.length = n := hms m List.mem_cons_self
    have hxor : (List.zipWith xor prev m).length = n := by simp [hprev, hm]
    have hgLen : (g₁ (List.zipWith xor prev m)).length = n := hg₁ _ hxor
    simp only [cbcChainWords, heq _ hxor]
    congr 1
    exact ih (by simp [← heq _ hxor, hgLen]) fun b hb => hms b (List.mem_cons_of_mem _ hb)

/-- Input `(width, iv, msg)` for `cbcBodyQueries`. -/
private structure CBCQueryInput where
  /-- Block width in bits (`encUnary`). -/
  width : ℕ
  /-- Initial value bits (`encBits`). -/
  iv : List Bool
  /-- Message bits (`encBits`). -/
  msg : List Bool

/-- Bit-for-bit encoding of `CBCQueryInput` matching `encProd encUnary (encProd encBits encBits)`:
framed unary `width`, framed `encBits` `iv`, then `encBits` `msg`. -/
private enc_structure encCBCQueryInput : CBCQueryInput where
  width : encUnary,
  iv : encBits,
  msg : encBits

private def cbcBodyStepWith (post : ℕ → List Bool → List Bool) (n : ℕ) :
    List (List Bool) × List Bool × List Bool →
      FunctionOracleComp Unit (List (List Bool) × List Bool × List Bool)
  | (blocks, prev, acc) =>
    (fun raw => let c := post n raw; (blocks.tail, c, acc ++ c)) <$>
      (List.take n <$>
        ProbOracleComp.query ((), List.zipWith xor prev (blocks.headD [])))

private def cbcBodyQueriesWith (post : ℕ → List Bool → List Bool) (n : ℕ)
    (iv msg : List Bool) : FunctionOracleComp Unit (List Bool) :=
  let blocks := BitString.listRows (msg.length / n) n msg
  (fun (_, _, acc) => acc) <$>
    OracleComp.iterate blocks.length (cbcBodyStepWith post n) (blocks, iv, [])

private theorem isOraclePPTOn_cbcBodyQueriesWith (post : ℕ → List Bool → List Bool)
    (hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hpostLen : ∀ n r, r.length ≤ n → (post n r).length ≤ n) :
    IsOraclePPTOn (Operation := Unit) (encProd encUnary (encProd encBits encBits)) encBits
      (fun ((n, iv, msg) : ℕ × List Bool × List Bool) => cbcBodyQueriesWith post n iv msg) := by
  let EState := encProd (encList encBits) (encProd encBits encBits)
  have hstruct : IsOraclePPTOn (Operation := Unit) encCBCQueryInput encBits
      (fun a : CBCQueryInput => cbcBodyQueriesWith post a.width a.iv a.msg) := by
    have hloop := IsOraclePPTOn.iterateWith_of_bounded_growth
      (stateEncoding := EState)
      (initial := fun a : CBCQueryInput =>
        (BitString.listRows (a.msg.length / a.width) a.width a.msg, a.iv, ([] : List Bool)))
      (count := fun a => (BitString.listRows (a.msg.length / a.width) a.width a.msg).length)
      (step := fun a state => cbcBodyStepWith post a.width state)
      (by realize_ppt) (by realize_ppt) (by realize_ppt [cbcBodyStepWith])
      (growth := fun a => 3 * a.width)
      (by realize_ppt : ComputableInPolyTime
        (fun a : CBCQueryInput => 3 * a.width) encCBCQueryInput encUnary).polyBounded
      (fun a (blocks, prev, acc) next hnext => by
        supp_cases hnext [cbcBodyStepWith] with ⟨raw, ⟨reply, -, rfl⟩, rfl⟩
        have htailLen : (encList encBits blocks.tail).length ≤ (encList encBits blocks).length :=
          ((List.tail_sublist blocks).flatMap (delimit ∘ encBits)).length_le
        have hlen := hpostLen a.width (reply.take a.width) (List.length_take_le a.width reply)
        simp only [EState, length_encProd, encBits_apply, List.length_append]
        omega)
    realize_ppt [cbcBodyQueriesWith]
  exact hstruct.preprocess
    (prepare := fun ((n, iv, msg) : ℕ × List Bool × List Bool) => ⟨n, iv, msg⟩)
    (ComputableInPolyTime.of_eq
      (encIn := encProd encUnary (encProd encBits encBits))
      (encOut := encCBCQueryInput)
      fun (_, _, _) => rfl)

/-- `cbcBodyQueries` is strict oracle PPT on `(1ⁿ, iv, msg)`: each step makes one `n`-truncated
oracle query and grows the encoded state by at most `3 n` bits. -/
private theorem isOraclePPTOn_cbcBodyQueries :
    IsOraclePPTOn (Operation := Unit) (encProd encUnary (encProd encBits encBits)) encBits
      (fun ((n, iv, msg) : ℕ × List Bool × List Bool) => cbcBodyQueries n iv msg) :=
  isOraclePPTOn_cbcBodyQueriesWith (fun _ c => c) (by realize_ppt) fun _ _ h => h

/-! ### Ideal games and concrete CPA bounds -/

private theorem cbcChainWords_randomFunction_map_ofFn {n : ℕ} (f : BitString n → BitString n)
    (iv : BitString n) (ms : List (BitString n)) :
    cbcChainWords (randomFunctionOracle n f) n (List.ofFn iv) (ms.map List.ofFn) =
      (cbcEncryptBlocks f iv ms).map List.ofFn := by
  induction ms generalizing iv with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, cbcChainWords, ← BitString.ofFn_add iv m,
      take_randomFunctionOracle_ofFn, cbcEncryptBlocks_cons, ih]

private theorem cbcWordBody_randomFunction_ofFn {n : ℕ} (f : BitString n → BitString n)
    (iv : BitString n) (m : List Bool) :
    cbcWordBody (fun _ x => randomFunctionOracle n f x) n [] (List.ofFn iv) m =
      (cbcEncryptBlocks f iv (BitString.toBlocks n m)).flatMap List.ofFn := by
  rw [cbcWordBody_eq_flatten_cbcChainWords, BitString.listRows_eq_map_ofFn_toBlocks,
    cbcChainWords_randomFunction_map_ofFn, ← List.flatMap_def]

/-- The block-cipher distinguisher built from a left-or-right CPA adversary against `E.cbcEncrypt`
([BonehShoup2023], proof of Theorem 5.4, adversary `B`): run `ivModeToPrfDistinguisher
cbcBodyQueries` at block width `E.blockLen n` on `adversary n []`. -/
noncomputable def BlockCipher.cbcToPrpDistinguisher (E : BlockCipher)
    (adversary : OracleDistinguisher) (bit : Bool) : OracleDistinguisher :=
  fun n aux => cbcToPrfDistinguisher (fun _ _ => adversary n []) bit (E.blockLen n) aux

/-- **Efficiency of the block-cipher reduction.** For every `BlockCipher` `E` and every uniform
strict oracle-PPT adversary, `E.cbcToPrpDistinguisher adversary bit` is uniform strict oracle
PPT. -/
theorem BlockCipher.isOraclePPT_cbcToPrpDistinguisher (E : BlockCipher)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsOraclePPT encBool (E.cbcToPrpDistinguisher adversary bit) :=
  isOraclePPT_ivModeToPrfDistinguisher_blockLen E.blockLen_polyTime isOraclePPTOn_cbcBodyQueries
    hadversary bit

/-- **Query-count certificate for `BlockCipher.cbcToPrpDistinguisher`**: if `(adversary n [])`
makes at most `Q` encryption-oracle queries and each request has encoded length at most `L`, then
`E.cbcToPrpDistinguisher adversary bit n []` makes at most `Q * (L / E.blockLen n)` PRP oracle
queries. -/
theorem BlockCipher.isQueryBounded_cbcToPrpDistinguisher (E : BlockCipher)
    (adversary : OracleDistinguisher) (bit : Bool) {n Q L : ℕ}
    (hQ : (adversary n []).IsQueryBounded Q)
    (hL : (adversary n []).QueriesSatisfy fun request => request.2.length ≤ L) :
    ((E.cbcToPrpDistinguisher adversary bit) n []).IsQueryBounded (Q * (L / E.blockLen n)) := by
  rw [BlockCipher.cbcToPrpDistinguisher]
  exact isQueryBounded_ivModeToPrfDistinguisher (K := id)
    (isQueryBounded_cbcBodyQueries (E.blockLen n)) bit [] hQ
    (hL.mono fun _ h _ => Nat.div_le_div_right ((length_undelimit_le _).trans h))

/-- **Real block-cipher game.** Against `E.prpRealGame`, `E.cbcToPrpDistinguisher adversary bit` has
the exact output law of `adversary` in the random-IV CBC CPA game for `E.cbcEncrypt` with challenge
bit `bit`. -/
theorem BlockCipher.eval_prpRealGame_cbcToPrpDistinguisher (E : BlockCipher)
    (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ) :
    ProbComp.eval (E.prpRealGame (E.cbcToPrpDistinguisher adversary bit) n) =
      ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt adversary bit n) := by
  simp only [BlockCipher.prpRealGame, symmetricCPAGameOn, ProbComp.eval_bind,
    BitString.eval_sampleList]
  peel_binds k
  have hkLen : k.length = E.keyLen n := BitString.length_of_mem_support_uniformList k_mem
  let w := E.blockLen n
  let constFamily : List Bool → List Bool → List Bool := fun _ query => E.prpOracle n k query
  have horacle (k' query : List Bool) :
      prfOracle constFamily w k' query = E.prpOracle n k query := by
    by_cases hq : query.length = w <;> simp [prfOracle, BlockCipher.prpOracle, constFamily, w, hq]
  have hreal := eval_prfRealGame_ivModeToPrfDistinguisher
    (bodyQueries := cbcBodyQueries)
    (body := fun m _ iv msg => cbcWordBody (E.encrypt n) m k iv msg)
    (family := constFamily) (n := w)
    (fun k' _ iv hiv msg _ => by
      simp only [horacle]
      rw [run_cbcBodyQueries, cbcWordBody_eq_flatten_cbcChainWords,
        cbcWordBody_eq_flatten_cbcChainWords]
      congr 2
      exact cbcChainWords_congr_of_length
        (fun x hx => by
          simpa [BlockCipher.prpOracle, w, hx] using E.length_encrypt n k x hkLen hx)
        (fun x hx => by simp [BlockCipher.prpOracle, w, hx])
        hiv (fun _ hm => BitString.length_of_mem_listRows hm))
    (fun _ _ => adversary n []) bit
  have hreply_indep (k' : List Bool) :
      symmetricCPAReplyOn blockPairValid
          (ivModeEncrypt fun m _ iv msg => cbcWordBody (E.encrypt n) m k iv msg) w k' bit =
        symmetricCPAReplyOn (fun m => blockPairValid (E.blockLen m)) E.cbcEncrypt n k bit := rfl
  simp only [prfRealGame, id_eq, horacle, symmetricCPAGameOn, hreply_indep, ProbComp.eval_bind,
    BitString.eval_sampleList, PMF.bind_const] at hreal
  exact hreal

/-- Against the random-function oracle of any table `f` on `(E.blockLen n)`-bit blocks,
`E.cbcToPrpDistinguisher adversary bit` has the law of `cbcReduction L bit` on
`blockModeWordAdversary (fun _ _ => adversary n []) (E.blockLen n)` run against `f`, when
requests have at most `L` bits. This identity covers both `prpIdealGame` (uniform permutation `⇑π`)
and `E.prpRealGame` via `BlockCipher.prpOracle_eq_randomPermOracle`. -/
private theorem BlockCipher.eval_run_cbcToPrpDistinguisher (E : BlockCipher)
    (adversary : OracleDistinguisher) (bit : Bool) {n L : ℕ}
    (hL : (adversary n []).QueriesSatisfy fun request => request.2.length ≤ L)
    (f : BitString (E.blockLen n) → BitString (E.blockLen n)) :
    ProbComp.eval (((E.cbcToPrpDistinguisher adversary bit) n []).run
        fun request => pure (randomFunctionOracle (E.blockLen n) f request.2)) =
      ProbComp.eval ((cbcReduction L bit
          (blockModeWordAdversary (fun _ _ => adversary n []) (E.blockLen n))).run
        fun x => pure (f x)) :=
  eval_run_ivModeToPrfDistinguisher
    (bodyBlocks := cbcEncryptBlocks f)
    (fun q => by
      simp only [cbcQueryProgram, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        run_cbcChainQueries, pure_bind, ProbOracleComp.run_pure, blockModeOracle])
    (fun iv m _ => by
      rw [run_cbcBodyQueries, cbcWordBody_randomFunction_ofFn])
    (fun _ _ => adversary n [])
    (hL.mono fun _ h => (Nat.div_le_self _ _).trans ((length_undelimit_le _).trans h))

/-- Against a uniform random permutation, `E.cbcToPrpDistinguisher adversary bit` has the output
law of `cbcReduction L bit` against a uniform random permutation. -/
private theorem BlockCipher.eval_prpIdealGame_cbcToPrpDistinguisher (E : BlockCipher)
    (adversary : OracleDistinguisher) (bit : Bool) {n L : ℕ}
    (hL : (adversary n []).QueriesSatisfy fun request => request.2.length ≤ L) :
    ProbComp.eval (prpIdealGame E.blockLen (E.cbcToPrpDistinguisher adversary bit) n) =
      cbcCpaGame (fun π : Equiv.Perm (BitString (E.blockLen n)) => ⇑π) L bit
        (blockModeWordAdversary (fun _ _ => adversary n []) (E.blockLen n)) := by
  rw [cbcCpaGame_eq_realExperiment]
  simp only [prpIdealGame, randomPermOracle, PRF.realExperiment, ProbComp.eval_bind]
  exact congrArg _ (funext fun π => E.eval_run_cbcToPrpDistinguisher adversary bit hL ⇑π)

/-- **Concrete word-level CPA bound for random-IV CBC mode**, after [BonehShoup2023], Theorem 5.4,
(5.22). For any `BlockCipher` `E`, an adversary at parameter `n` making at most `Q` requests of at
most `L` bits has CPA advantage against `E.cbcEncrypt` at most the PRP advantages of
`E.cbcToPrpDistinguisher adversary false` and `E.cbcToPrpDistinguisher adversary true` plus
`4 * ((Q * L).choose 2 / 2 ^ E.blockLen n)`. Requests of `L` bits ask for at most `L` blocks, so
`Q * L` bounds the blocks encrypted in total. This is not the bound (5.22), which has one
distinguisher with a factor `2` and the collision term `2 Q ^ 2 ℓ ^ 2 / N` for `ℓ` blocks per
request; see the module's deviations. -/
theorem BlockCipher.advantage_cbcEncrypt_le (E : BlockCipher) (adversary : OracleDistinguisher)
    {n Q L : ℕ} (hQ : (adversary n []).IsQueryBounded Q)
    (hL : (adversary n []).QueriesSatisfy fun request => request.2.length ≤ L) :
    (Game.advantage
      (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt adversary false n))
      (ProbComp.eval (symmetricCPAGameOn (fun m => blockPairValid (E.blockLen m))
        (fun m => BitString.sampleList (E.keyLen m)) E.cbcEncrypt adversary true n)) : ℝ) ≤
      (Game.advantage
        (ProbComp.eval (E.prpRealGame (E.cbcToPrpDistinguisher adversary false) n))
        (ProbComp.eval
          (prpIdealGame E.blockLen (E.cbcToPrpDistinguisher adversary false) n)) : ℝ) +
      (Game.advantage
        (ProbComp.eval (E.prpRealGame (E.cbcToPrpDistinguisher adversary true) n))
        (ProbComp.eval
          (prpIdealGame E.blockLen (E.cbcToPrpDistinguisher adversary true) n)) : ℝ) +
      4 * (((Q * L).choose 2 : ℝ) / 2 ^ E.blockLen n) := by
  rw [← E.eval_prpRealGame_cbcToPrpDistinguisher adversary false n,
    ← E.eval_prpRealGame_cbcToPrpDistinguisher adversary true n]
  let A' : OracleDistinguisher := fun _ _ => adversary n []
  have hperm := advantage_cbcCpaGame_randomPermutation_le L
    (isCostBounded_blockModeWordAdversary (adversary := A') (n := E.blockLen n) hQ L)
  rw [← E.eval_prpIdealGame_cbcToPrpDistinguisher adversary false hL,
    ← E.eval_prpIdealGame_cbcToPrpDistinguisher adversary true hL] at hperm
  game_trans using [le_rfl, hperm, le_rfl]

/-! ### Asymptotic CPA security (Theorem 5.4) -/

private abbrev cbcBodyStepPad (n : ℕ) :=
  cbcBodyStepWith (fun n r => BitString.listRow n 0 r) n

private abbrev cbcBodyQueriesPad (n : ℕ) (iv msg : List Bool) :=
  cbcBodyQueriesWith (fun n r => BitString.listRow n 0 r) n iv msg

private theorem isOraclePPTOn_cbcBodyQueriesPad :
    IsOraclePPTOn (Operation := Unit) (encProd encUnary (encProd encBits encBits)) encBits
      (fun ((n, iv, msg) : ℕ × List Bool × List Bool) => cbcBodyQueriesPad n iv msg) :=
  isOraclePPTOn_cbcBodyQueriesWith (fun n r => BitString.listRow n 0 r) (by realize_ppt)
    fun n r _ => (BitString.length_listRow n 0 r).le

private theorem runWith_cbcChainQueries_eq_pad {n : ℕ} {State : Type}
    (oracle : Unit × List Bool → StateT State PMF (List Bool)) :
    ∀ (ms : List (BitString n)) (prev : BitString n) (acc : List Bool) (state : State),
      ProbOracleComp.runWith oracle
          ((fun cs => acc ++ cs.flatMap List.ofFn) <$>
            ProbOracleComp.simulate
              (fun x : BitString n => BitString.ofList n <$> ProbOracleComp.query ((), List.ofFn x))
              (cbcChainQueries prev ms)) state =
        ProbOracleComp.runWith oracle
          ((fun (_, _, out) => out) <$>
            OracleComp.iterate ms.length (cbcBodyStepPad n)
              (ms.map List.ofFn, List.ofFn prev, acc)) state
  | [], prev, acc, state => by simp [cbcChainQueries, ProbOracleComp.runWith_pure]
  | m :: ms, prev, acc, state => by
    simp only [List.length_cons, List.map_cons, cbcChainQueries, OracleComp.iterate_succ_bind,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query, ProbOracleComp.simulate_pure,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      cbcBodyStepPad, cbcBodyStepWith, List.headD_cons, List.tail_cons, PMF.map_bind, PMF.bind_map,
      Function.comp_def, ← BitString.ofFn_add]
    refine congrArg ((oracle ((), List.ofFn (prev + m)) state).bind ·) (funext fun ⟨y, s⟩ => ?_)
    dsimp only [Prod.map_apply, id_eq]
    rw [BitString.listRow_zero, BitString.ofList_take]
    have ih := runWith_cbcChainQueries_eq_pad oracle ms (BitString.ofList n y)
      (acc ++ List.ofFn (BitString.ofList n y)) s
    simpa only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map, PMF.map, PMF.pure_bind, Prod.map,
      id_eq, List.flatMap_cons, List.append_assoc, Function.comp_def] using ih

private theorem isOraclePPT_cbcReduction {blockLen L : ℕ → ℕ}
    (hblock : ComputableInPolyTime blockLen encUnary encUnary)
    (hL : ComputableInPolyTime L encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsOraclePPT encBool fun n _ =>
      ProbOracleComp.simulate
        (fun x : BitString (blockLen n) =>
          BitString.ofList (blockLen n) <$> ProbOracleComp.query ((), List.ofFn x))
        (cbcReduction (L n) bit
          (blockModeWordAdversary (fun _ _ => adversary n []) (blockLen n))) := by
  have hpad : IsOraclePPT encBool fun n _ =>
      ProbOracleComp.simulate (fun request =>
        let m0 := undelimit request.2
        let m1 := dropDelimited request.2
        if blockPairValid (blockLen n) m0 m1 then do
          let iv ← ProbOracleComp.sample (BitString.sampleList (blockLen n))
          if m0.length / blockLen n ≤ L n then
            (iv ++ ·) <$> cbcBodyQueriesPad (blockLen n) iv (if bit then m1 else m0)
          else pure iv
        else pure []) (adversary n []) := by
    have _ := isOraclePPTOn_cbcBodyQueriesPad
    cases bit <;> realize_oracle_ppt [blockPairValid]
  refine hpad.congr fun n _ _ oracle state => ?_
  simp only [cbcReduction, blockModeWordAdversary, ProbOracleComp.runWith_simulate]
  congr 2 with request s : 2
  unfold blockModeWordQuery
  dsimp only
  by_cases hvalid : blockPairValid (blockLen n) (undelimit request.2) (dropDelimited request.2) =
      true
  · simp only [hvalid, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      cbcQueryProgram, ProbOracleComp.runWith_sample_bind, BitString.eval_sampleList,
      BitString.uniformList, ProbComp.eval_uniform, PMF.map_bind, PMF.bind_map, Function.comp_def]
    refine congrArg ((PMF.uniformOfFintype (BitString (blockLen n))).bind ·) (funext fun iv => ?_)
    by_cases hcap : (undelimit request.2).length / blockLen n ≤ L n
    · have hsel := blockModeSelect_toBlocks bit hvalid hcap
      simp only [hcap, ↓reduceIte, hsel, cbcBodyQueriesPad, cbcBodyQueriesWith,
        BitString.listRows_eq_map_ofFn_toBlocks,
        List.length_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
      have hchain := congrArg (PMF.map fun p => (List.ofFn iv ++ p.1, p.2))
        (runWith_cbcChainQueries_eq_pad oracle
          (BitString.toBlocks (blockLen n)
            (if bit then dropDelimited request.2 else undelimit request.2))
          iv [] s)
      simpa only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulate, PMF.map_comp,
        PMF.map, PMF.bind_bind, PMF.pure_bind, Prod.map, id_eq, Function.comp_def,
        List.nil_append] using hchain.symm
    · simp [hcap, blockModeSelect, BitString.length_toBlocks, cbcChainQueries,
        ProbOracleComp.runWith_pure]
  · simp [hvalid]

open scoped NNReal in
/-- **Random-IV CBC mode is CPA-secure for a pseudorandom permutation** ([BonehShoup2023],
Section 5.4.3, Theorem 5.4, printed pp. 195–199): for any uniform `BlockCipher` `E` with `E.PRP`
and super-polynomial block space `Negligible fun n => ((2 : ℝ≥0) ^ E.blockLen n)⁻¹`, random-IV CBC
mode `E.cbcEncrypt` has negligible many-query left-or-right CPA advantage on equal-length pairs of
whole `E.blockLen n`-bit blocks under uniform `E.keyLen n`-bit keys, against every uniform strict
oracle-PPT adversary. -/
theorem BlockCipher.PRP.indcpa_cbcEncrypt {E : BlockCipher} (hprp : E.PRP)
    (hneg : Negligible fun n => ((2 : ℝ≥0) ^ E.blockLen n)⁻¹) :
    SymmetricINDCPAOn (fun n => blockPairValid (E.blockLen n))
      (fun n => BitString.sampleList (E.keyLen n)) E.cbcEncrypt := by
  intro adversary hadversary
  obtain ⟨c, d, hbounds⟩ := hadversary.query_bounds
  let L : ℕ → ℕ := fun n => c * (n + 2) ^ d
  have hLpoly : ComputableInPolyTime L encUnary encUnary := by realize_ppt
  have hQ (n : ℕ) : (adversary n []).IsQueryBounded (L n) := by
    simpa only [L, List.length_nil, Nat.add_zero] using (hbounds n []).1
  have hL (n : ℕ) : (adversary n []).QueriesSatisfy fun request => request.2.length ≤ L n := by
    simpa only [L, List.length_nil, Nat.add_zero] using (hbounds n []).2
  have hprpBit (bit : Bool) : Negligible fun n =>
      Game.advantage
        (ProbComp.eval (E.prpRealGame (E.cbcToPrpDistinguisher adversary bit) n))
        (ProbComp.eval (prpIdealGame E.blockLen (E.cbcToPrpDistinguisher adversary bit) n)) := by
    let D : OracleDistinguisher := fun n _ =>
      ProbOracleComp.simulate
        (fun x : BitString (E.blockLen n) =>
          BitString.ofList (E.blockLen n) <$> ProbOracleComp.query ((), List.ofFn x))
        (cbcReduction (L n) bit
          (blockModeWordAdversary (fun _ _ => adversary n []) (E.blockLen n)))
    have hD := hprp D (isOraclePPT_cbcReduction E.blockLen_polyTime hLpoly hadversary bit)
    have hEq (n : ℕ) :
        ProbComp.eval (E.prpRealGame (E.cbcToPrpDistinguisher adversary bit) n) =
          ProbComp.eval (E.prpRealGame D n) ∧
        ProbComp.eval (prpIdealGame E.blockLen (E.cbcToPrpDistinguisher adversary bit) n) =
          ProbComp.eval (prpIdealGame E.blockLen D n) := by
      have hsim (f : BitString (E.blockLen n) → BitString (E.blockLen n)) :
          ProbComp.eval ((D n []).run fun req =>
              pure (randomFunctionOracle (E.blockLen n) f req.2)) =
            ProbComp.eval ((cbcReduction (L n) bit
              (blockModeWordAdversary (fun _ _ => adversary n []) (E.blockLen n))).run
              fun x => pure (f x)) := by
        simp only [D, ProbOracleComp.run_simulate, ProbOracleComp.run_map, ProbOracleComp.run_query,
          map_pure, randomFunctionOracle, List.length_ofFn, ↓reduceIte, BitString.ofList_ofFn]
      constructor
      · simp only [BlockCipher.prpRealGame, ProbComp.eval_bind, BitString.eval_sampleList]
        refine PMF.bind_congr_on_support _ _ _ fun key hkey => ?_
        have hkl := BitString.length_of_mem_support_uniformList hkey
        simp_rw [E.prpOracle_eq_randomPermOracle hkl, randomPermOracle]
        exact (E.eval_run_cbcToPrpDistinguisher adversary bit (hL n) _).trans (hsim _).symm
      · simp only [prpIdealGame, randomPermOracle, ProbComp.eval_bind]
        exact congrArg _ (funext fun π =>
          (E.eval_run_cbcToPrpDistinguisher adversary bit (hL n) ⇑π).trans (hsim ⇑π).symm)
    simpa only [fun n => (hEq n).1, fun n => (hEq n).2] using hD
  have hprp₀ := hprpBit false
  have hprp₁ := hprpBit true
  negligible using fun n => E.advantage_cbcEncrypt_le adversary (hQ n) (hL n)

end Cslib.Crypto
