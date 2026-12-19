/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Probabilistic.UniformNat
public import CslibFrontier.Crypto.Computational.Encryption.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindCompare
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Multi-bit chosen-plaintext security of bitwise public-key encryption

Library infrastructure for bitwise multi-bit public-key encryption (`bitwiseEncrypt`,
`bitwiseDecrypt`) and its single-challenge coordinate hybrid reduction step (after
[KatzLindell2020], Section 12.2.2, locator not verified, rather than Theorem 12.6's
multi-encryption oracle endpoint; cf. [BonehShoup2023], Section 11.3.2, Attack Game 11.2 and
Theorem 11.1, pp. 438–440, which instead lifts single-challenge to multi-challenge CPA security
over the same message space `M` as in `Cslib.Crypto.Encryption.LoRCPA.FromSingle`, rather than
1-bit-to-multi-bit bitwise encryption `{0, 1} → {0, 1}^ℓ`). Encrypting each bit of a message word
independently under a single-bit public-key scheme yields a bit-word encryption scheme. Any
chosen-message adversary against equal-length challenge words of length at most `maxLen n` reduces
to a single-bit chosen-message adversary (`bitwiseToSingle`) by a hybrid argument across the
coordinates: the reduction chooses its challenge pair first, samples an index `split` from
`Fin (dyadicSize (maxLen n))` via `ProbComp.sampleDyadicIndex (maxLen n)` so that sampling runs in
strict fair-coin polynomial time with zero approximation error, submits `(m₀[split], m₁[split])` to
the single-bit challenger, and encrypts the prefix `m₁.take split` and suffix `m₀.drop (split + 1)`
itself using the public key.

Because all bits of the challenge word are chosen before any ciphertext is produced, the prefix and
suffix ciphertexts are sampled non-adaptively with `List.mapM`, so `isPPT_bitwiseToSingle` needs
only `hvalid`, `hencrypt`, and `hmax` (with no ciphertext-length hypothesis beyond `hencrypt`).

For unrestricted equal-length challenges (`WordINDCPA`), the length of the adversary's chosen words
is bounded by a polynomial in `n` plus the public-key length (`IsPPTOn.length_le`). Whenever the
honest key generator produces public keys of polynomially bounded length—in particular whenever key
generation is uniform strict PPT—every strict-PPT word adversary's challenge words satisfy a
uniform unary polynomial-time length schedule `maxLen`, so single-bit `INDCPA` implies
`WordINDCPA`. Without a polynomial bound on public-key length, a single-bit `INDCPA` scheme with
exponentially long public keys and `2⁻ⁿ` per-bit leakage fails `WordINDCPA`.

## Main definitions

* `Cslib.Crypto.Encryption.bitwiseEncrypt`, `Cslib.Crypto.Encryption.bitwiseDecrypt`,
  `Cslib.Crypto.Encryption.bitwiseReEncrypt`: framed bit-by-bit encryption, decryption, and
  re-encryption of bit words from a single-bit scheme.
* `Cslib.Crypto.Encryption.validBoundedWords`: equal-length challenge admissibility with an explicit
  upper bound `maxLen n`.
* `Cslib.Crypto.Encryption.bitwiseToSingleAt`, `Cslib.Crypto.Encryption.bitwiseToSingle`:
  single-bit chosen-message adversaries at a fixed coordinate and at a dyadically sampled
  coordinate.
* `Cslib.Crypto.Encryption.bitwiseHybridGameOn`: coordinate hybrid experiment encrypting
  `m₁.take split ++ m₀.drop split`.

## Main results

* `Cslib.Crypto.Encryption.isPPTOn_bitwiseEncrypt`,
  `Cslib.Crypto.Encryption.computableInPolyTime_bitwiseDecrypt`,
  `Cslib.Crypto.Encryption.computableInPolyTime_bitwiseReEncrypt`,
  `Cslib.Crypto.Encryption.bitwiseDecrypt_bitwiseEncrypt`,
  `Cslib.Crypto.Encryption.bitwiseDecrypt_bitwiseReEncrypt_bitwiseEncrypt`,
  `Cslib.Crypto.Encryption.toOuterMeasure_bitwiseDecrypt_bitwiseEncrypt_ne_le`: efficiency,
  support-level round-trip correctness, and bitwise decryption-error union bound for
  `bitwiseEncrypt`, `bitwiseDecrypt`, and `bitwiseReEncrypt`.
* `Cslib.Crypto.Encryption.computableInPolyTime_validBoundedWords`: polynomial-time evaluation of
  `validBoundedWords maxLen` for unary polynomial-time `maxLen`.
* `Cslib.Crypto.Encryption.isPPT_bitwiseToSingleAt`,
  `Cslib.Crypto.Encryption.isPPT_bitwiseToSingle`,
  `Cslib.Crypto.Encryption.exists_bitwiseToSingleAt_choose_decomp`,
  `Cslib.Crypto.Encryption.exists_bitwiseToSingle_guess_decomp`: uniform strict-PPT certificates
  and stage decompositions for the coordinate hybrid reductions.
* `Cslib.Crypto.Encryption.bitwiseHybridGameOn_step_gap`,
  `Cslib.Crypto.Encryption.eval_game_bitwiseToSingleAt_of_le`,
  `Cslib.Crypto.Encryption.eval_game_bitwiseToSingle`,
  `Cslib.Crypto.Encryption.advantage_bitwiseEncrypt_eq`: single-step hybrid identity, out-of-range
  rejection law, mixture decomposition, and exact strict-PPT advantage identity with factor
  `dyadicSize (maxLen n)`.
* `Cslib.Crypto.Encryption.INDCPA.indcpaOn_bitwiseEncrypt`,
  `Cslib.Crypto.Encryption.INDCPA.wordINDCPA_bitwiseEncrypt_of_publicKey_length_le`,
  `Cslib.Crypto.Encryption.INDCPA.wordINDCPA_bitwiseEncrypt`: asymptotic single-bit-to-multi-bit
  chosen-plaintext security for bounded challenge predicates, public-key-bounded schemes, and
  uniform strict-PPT key generators.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 12.2.2 (locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.2 (Attack Game 11.1, p. 436) and Section 11.3.2
  (Attack Game 11.2 and Theorem 11.1, pp. 438–440; multi-challenge hybrid over a fixed message
  space `M`).
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Bitwise word encryption, decryption, and bounded-word admissibility -/

/-- Encrypt each bit of `bits` independently with `encrypt n pk` and frame with
`encList encBits`. -/
@[expose]
noncomputable def bitwiseEncrypt (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (n : ℕ) (pk bits : List Bool) : ProbComp (List Bool) :=
  encList encBits <$> bits.mapM (encrypt n pk)

/-- Split `ct` into its framed bit ciphertexts via `frames` and decrypt each with `decrypt sk`. -/
@[expose]
def bitwiseDecrypt (decrypt : List Bool → List Bool → Bool) (sk ct : List Bool) : List Bool :=
  (frames ct).map (decrypt sk)

/-- Split `ct` into framed bit ciphertexts, map `reEnc rk`, and re-frame with `encList encBits`. -/
@[expose]
def bitwiseReEncrypt (reEnc : List Bool → List Bool → List Bool)
    (rk ct : List Bool) : List Bool :=
  encList encBits ((frames ct).map (reEnc rk))

/-- `bitwiseEncrypt encrypt` is uniformly strict PPT whenever `encrypt` is. -/
@[program_certificate]
theorem isPPTOn_bitwiseEncrypt {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, b⟩ => encrypt n pk b)) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨n, pk, bits⟩ => bitwiseEncrypt encrypt n pk bits) := by
  have _ : IsPPTOn (encKeyedInput encBits) (encList encBits)
      (fun x : ℕ × List Bool × List Bool => x.2.2.mapM (encrypt x.1 x.2.1)) :=
    IsPPTOn.mapMWith (element := encBool) (by realize_ppt)
      (ComputableInPolyTime.bitsToList.comp (by realize_ppt))
  realize_ppt [bitwiseEncrypt]

/-- `bitwiseDecrypt decrypt` is computable in polynomial time whenever `decrypt` is. -/
theorem computableInPolyTime_bitwiseDecrypt {decrypt : List Bool → List Bool → Bool}
    (hdecrypt : ComputableInPolyTime (fun ⟨sk, ct⟩ => decrypt sk ct)
      (encProd encBits encBits) encBool) :
    ComputableInPolyTime (fun ⟨sk, ct⟩ => bitwiseDecrypt decrypt sk ct)
      (encProd encBits encBits) encBits := by
  realize_ppt [bitwiseDecrypt]

/-- `bitwiseDecrypt decrypt sk` on a framed list of bit ciphertexts maps `decrypt sk` across it. -/
@[simp]
theorem bitwiseDecrypt_encList (decrypt : List Bool → List Bool → Bool) (sk : List Bool)
    (cts : List (List Bool)) :
    bitwiseDecrypt decrypt sk (encList encBits cts) = cts.map (decrypt sk) := by
  simp only [bitwiseDecrypt, frames_encList, List.map_map, Function.comp_def, encBits_apply]

/-- `bitwiseReEncrypt reEnc` is computable in polynomial time whenever `reEnc` is. -/
theorem computableInPolyTime_bitwiseReEncrypt {reEnc : List Bool → List Bool → List Bool}
    (hre : ComputableInPolyTime (fun ⟨rk, ct⟩ => reEnc rk ct)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun ⟨rk, ct⟩ => bitwiseReEncrypt reEnc rk ct)
      (encProd encBits encBits) encBits :=
  (ComputableInPolyTime.mapWithInput
    (f := fun (p : List Bool × List Bool) ct => reEnc p.1 ct)
    (by have := computableInPolyTime_frames; polytime)
    (by have := hre; polytime)).encoding_comp

/-- `bitwiseReEncrypt reEnc rk` on a framed list maps `reEnc rk` across it. -/
@[simp]
theorem bitwiseReEncrypt_encList (reEnc : List Bool → List Bool → List Bool)
    (rk : List Bool) (cts : List (List Bool)) :
    bitwiseReEncrypt reEnc rk (encList encBits cts) = encList encBits (cts.map (reEnc rk)) := by
  simp only [bitwiseReEncrypt, frames_encList, List.map_map, Function.comp_def, encBits_apply]

/-- Support-level round-trip correctness of `bitwiseEncrypt` and `bitwiseDecrypt`. -/
theorem bitwiseDecrypt_bitwiseEncrypt {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {decrypt : List Bool → List Bool → Bool} {n : ℕ} {pk sk : List Bool}
    (hcorrect : ∀ b ct, ct ∈ (ProbComp.eval (encrypt n pk b)).support → decrypt sk ct = b)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bitwiseEncrypt encrypt n pk bits)).support) :
    bitwiseDecrypt decrypt sk ct = bits := by
  simp only [bitwiseEncrypt, ProbComp.eval_map, PMF.mem_support_map_iff,
    ProbComp.mem_support_mapM_iff] at hct
  obtain ⟨cts, hcts, rfl⟩ := hct
  rw [bitwiseDecrypt_encList]
  induction hcts with
  | nil => rfl
  | cons hhead _ ih => simp only [List.map_cons, hcorrect _ _ hhead, ih]

/-- Support-level re-encryption correctness for bitwise schemes. -/
theorem bitwiseDecrypt_bitwiseReEncrypt_bitwiseEncrypt
    {encrypt₁ : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {reEnc : List Bool → List Bool → List Bool}
    {decrypt₂ : List Bool → List Bool → Bool} {n : ℕ} {pk₁ rk sk₂ : List Bool}
    (hstep : ∀ b ct, ct ∈ (ProbComp.eval (encrypt₁ n pk₁ b)).support →
      decrypt₂ sk₂ (reEnc rk ct) = b)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (bitwiseEncrypt encrypt₁ n pk₁ bits)).support) :
    bitwiseDecrypt decrypt₂ sk₂ (bitwiseReEncrypt reEnc rk ct) = bits := by
  have hrew : bitwiseDecrypt decrypt₂ sk₂ (bitwiseReEncrypt reEnc rk ct) =
      bitwiseDecrypt (fun _ c => decrypt₂ sk₂ (reEnc rk c)) sk₂ ct := by
    simp only [bitwiseDecrypt, bitwiseReEncrypt, frames_encList, List.map_map, Function.comp_def,
      encBits_apply]
  exact hrew.trans (bitwiseDecrypt_bitwiseEncrypt hstep bits hct)

private theorem toOuterMeasure_mapM_decrypt_ne_le
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {decrypt : List Bool → List Bool → Bool} {n : ℕ} {pk sk : List Bool} {ε : ℝ≥0∞}
    (herr : ∀ b : Bool,
      (ProbComp.eval (encrypt n pk b)).toOuterMeasure {ct | decrypt sk ct ≠ b} ≤ ε)
    (bits : List Bool) :
    (ProbComp.eval (bits.mapM (encrypt n pk))).toOuterMeasure
        {cts | cts.map (decrypt sk) ≠ bits} ≤ (bits.length : ℝ≥0∞) * ε := by
  induction bits with
  | nil =>
    simp only [List.mapM_nil, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply, Set.mem_ofPred_eq,
      List.map_nil, ne_eq, not_true_eq_false, ↓reduceIte, zero_le]
  | cons b bs ih =>
    have hrew : ProbComp.eval ((b :: bs).mapM (encrypt n pk)) =
        (ProbComp.eval (encrypt n pk b)).bind fun c₀ =>
          (ProbComp.eval (bs.mapM (encrypt n pk))).map (c₀ :: ·) := by
      simp only [List.mapM_cons, pmf_norm, PMF.map, Function.comp_def]
    rw [hrew]
    refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {c₀ | decrypt sk c₀ ≠ b}
      {cts : List (List Bool) | cts.map (decrypt sk) ≠ b :: bs} ((bs.length : ℝ≥0∞) * ε)
      fun c₀ _ hc₀ => ?_).trans ?_
    · rw [PMF.toOuterMeasure_map_apply]
      simpa only [Set.preimage_ofPred_eq, List.map_cons, not_not.mp hc₀, ne_eq, List.cons.injEq,
        true_and] using ih
    · refine (add_le_add (herr b) le_rfl).trans_eq ?_
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Union bound for bitwise decryption error: single-bit failure probability at most `ε` implies
word failure probability at most `bits.length * ε`. -/
theorem toOuterMeasure_bitwiseDecrypt_bitwiseEncrypt_ne_le
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {decrypt : List Bool → List Bool → Bool} {n : ℕ} {pk sk : List Bool} {ε : ℝ≥0∞}
    (herr : ∀ b : Bool,
      (ProbComp.eval (encrypt n pk b)).toOuterMeasure {ct | decrypt sk ct ≠ b} ≤ ε)
    (bits : List Bool) :
    (ProbComp.eval (bitwiseEncrypt encrypt n pk bits)).toOuterMeasure
        {ct | bitwiseDecrypt decrypt sk ct ≠ bits} ≤ (bits.length : ℝ≥0∞) * ε := by
  simp only [bitwiseEncrypt, ProbComp.eval_map, PMF.toOuterMeasure_map_apply,
    Set.preimage_ofPred_eq, bitwiseDecrypt_encList]
  exact toOuterMeasure_mapM_decrypt_ne_le herr bits

/-- Admissibility predicate for equal-length bit-word challenges of length at most `maxLen n`. -/
@[expose]
def validBoundedWords (maxLen : ℕ → ℕ) (n : ℕ) (_pk m₀ m₁ : List Bool) : Bool :=
  (m₀.length == m₁.length) && decide (m₀.length ≤ maxLen n)

/-- `validBoundedWords maxLen` is computable in polynomial time when `maxLen` is unary
polynomial-time computable. -/
theorem computableInPolyTime_validBoundedWords {maxLen : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    ComputableInPolyTime (fun ⟨n, pk, m₀, m₁⟩ => validBoundedWords maxLen n pk m₀ m₁)
      (encChallengePairInput encBits) encBool := by
  realize_ppt [validBoundedWords]

/-! ### Saved state and coordinate hybrid reduction -/

/-- Saved state passed from `choose` to `guess` in `bitwiseToSingleAt` and `bitwiseToSingle`. -/
private structure BitwiseToSingleState where
  active : Bool
  pk : List Bool
  front : List Bool
  back : List Bool
  stateA : List Bool

/-- Framing encoding of `BitwiseToSingleState`. -/
private dec_structure encBitwiseToSingleState bitwiseToSingleStateDecoder :
    BitwiseToSingleState where
  active : Decoder.bool, pk : Decoder.bits, front : Decoder.bits, back : Decoder.bits,
  stateA : Decoder.bits

/-- Encoded inactive state returned when `valid` fails or `split` is out of range. -/
private def rejectBitwiseToSingleState : List Bool :=
  encBitwiseToSingleState ⟨false, [], [], [], []⟩

private theorem decode_rejectBitwiseToSingleState :
    bitwiseToSingleStateDecoder.decode rejectBitwiseToSingleState = ⟨false, [], [], [], []⟩ :=
  bitwiseToSingleStateDecoder.decode_enc ⟨false, [], [], [], []⟩

section BitwiseToSingle

variable (valid : ℕ → List Bool → List Bool → List Bool → Bool)
  (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
  (maxLen : ℕ → ℕ) (adversary : WordAdversary)

/-- Single-bit chosen-message adversary wrapping `adversary : WordAdversary` at a fixed coordinate
`split : ℕ`. -/
noncomputable def bitwiseToSingleAt (split : ℕ) : Adversary where
  choose n pk := do
    let choice ← adversary.choose n pk
    let m₀ := choice.msg₀
    let m₁ := choice.msg₁
    if valid n pk m₀ m₁ && decide (split < m₀.length) && decide (split < maxLen n) then
      return
        { msg₀ := m₀.getD split false, msg₁ := m₁.getD split false,
          state := encBitwiseToSingleState ⟨true, pk, m₁.take split, m₀.drop (split + 1),
            choice.state⟩ }
    else
      return { msg₀ := false, msg₁ := false, state := rejectBitwiseToSingleState }
  guess n state ct :=
    let decoded := bitwiseToSingleStateDecoder.decode state
    if decoded.active then do
      let front ← decoded.front.mapM (encrypt n decoded.pk)
      let back ← decoded.back.mapM (encrypt n decoded.pk)
      adversary.guess n decoded.stateA (encList encBits (front ++ ct :: back))
    else
      pure false

/-- Uniform strict-PPT single-bit chosen-message adversary wrapping `adversary : WordAdversary`,
sampling the coordinate `split` via `ProbComp.sampleDyadicIndex (maxLen n)`. -/
noncomputable def bitwiseToSingle : Adversary where
  choose n pk := do
    let split ← ProbComp.sampleDyadicIndex (maxLen n)
    (bitwiseToSingleAt valid encrypt maxLen adversary split).choose n pk
  guess n state ct :=
    (bitwiseToSingleAt valid encrypt maxLen adversary 0).guess n state ct

/-- `bitwiseToSingle`'s `choose` stage draws `split ← sampleDyadicIndex (maxLen n)` and invokes
`(bitwiseToSingleAt ... split).choose`. -/
theorem eval_bitwiseToSingle_choose (n : ℕ) (pk : List Bool) :
    ProbComp.eval ((bitwiseToSingle valid encrypt maxLen adversary).choose n pk) =
      ProbComp.eval (do
        let split ← ProbComp.sampleDyadicIndex (maxLen n)
        (bitwiseToSingleAt valid encrypt maxLen adversary split).choose n pk) := by
  rfl

/-- `bitwiseToSingle`'s `guess` stage agrees with `bitwiseToSingleAt`'s at any `split`. -/
theorem bitwiseToSingle_guess_eq_at (split : ℕ) :
    (bitwiseToSingle valid encrypt maxLen adversary).guess =
      (bitwiseToSingleAt valid encrypt maxLen adversary split).guess := by
  rfl

end BitwiseToSingle

/-! ### Uniform strict PPT certificates -/

private theorem isPPTOn_bitwiseToSingleAt_choose
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {maxLen : ℕ → ℕ} {adversary : WordAdversary}
    (hvalid : ComputableInPolyTime (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hadversary : adversary.IsPPT) :
    IsPPTOn (encProd (encProd encUnary encBits) encUnary) (encChoiceOut encBool)
      (fun p => (bitwiseToSingleAt valid encrypt maxLen adversary p.2).choose p.1.1 p.1.2) := by
  realize_ppt [bitwiseToSingleAt]

/-- Decomposes `(bitwiseToSingleAt valid encrypt maxLen adversary split).choose` into
`adversary.choose` followed by a fixed polynomial-time post-processor. -/
theorem exists_bitwiseToSingleAt_choose_decomp
    {valid : ℕ → List Bool → List Bool → List Bool → Bool} {maxLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    ∃ post : ((ℕ × List Bool) × ℕ) × ChoiceOut (List Bool) → ChoiceOut Bool,
      ComputableInPolyTime post
        (encProd (encProd (encProd encUnary encBits) encUnary) (encChoiceOut encBits))
        (encChoiceOut encBool) ∧
      ∀ (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
        (adversary : WordAdversary) (split n : ℕ) (pk : List Bool),
        ProbComp.eval ((bitwiseToSingleAt valid encrypt maxLen adversary split).choose n pk) =
          ProbComp.eval (do
            let choice ← adversary.choose n pk
            return post (((n, pk), split), choice)) := by
  refine ⟨fun ⟨⟨⟨n, pk⟩, split⟩, choice⟩ =>
    if valid n pk choice.msg₀ choice.msg₁ && decide (split < choice.msg₀.length) &&
        decide (split < maxLen n) then
      { msg₀ := choice.msg₀.getD split false, msg₁ := choice.msg₁.getD split false,
        state := encBitwiseToSingleState
          ⟨true, pk, choice.msg₁.take split, choice.msg₀.drop (split + 1), choice.state⟩ }
    else
      { msg₀ := false, msg₁ := false, state := rejectBitwiseToSingleState },
    by realize_ppt [rejectBitwiseToSingleState], fun _ _ _ _ _ => ?_⟩
  simp only [bitwiseToSingleAt, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  split_ifs <;> rfl

/-- Decomposes `(bitwiseToSingle valid encrypt maxLen adversary).guess` into a fixed strict-PPT
prefix/suffix encryption sampler, polynomial-time input preparation, and output masking. -/
theorem exists_bitwiseToSingle_guess_decomp
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, b⟩ => encrypt n k b)) :
    ∃ (samp : ℕ × List Bool × List Bool → ProbComp (List (List Bool) × List (List Bool)))
      (prep : (ℕ × List Bool × List Bool) × (List (List Bool) × List (List Bool)) →
        ℕ × List Bool × List Bool)
      (post : ((ℕ × List Bool × List Bool) × (List (List Bool) × List (List Bool))) ×
        Bool → Bool),
      IsPPTOn encGuessInput (encProd (encList encBits) (encList encBits)) samp ∧
      ComputableInPolyTime prep
        (encProd encGuessInput (encProd (encList encBits) (encList encBits))) encGuessInput ∧
      ComputableInPolyTime post
        (encProd (encProd encGuessInput (encProd (encList encBits) (encList encBits))) encBool)
        encBool ∧
      ∀ (valid : ℕ → List Bool → List Bool → List Bool → Bool) (maxLen : ℕ → ℕ)
        (adversary : WordAdversary) (n : ℕ) (state ct : List Bool),
        ProbComp.eval ((bitwiseToSingle valid encrypt maxLen adversary).guess n state ct) =
          ProbComp.eval (do
            let pair ← samp (n, state, ct)
            let ⟨n', st', ct'⟩ := prep ((n, state, ct), pair)
            let b ← adversary.guess n' st' ct'
            return post (((n, state, ct), pair), b)) := by
  refine ⟨fun ⟨n, state, _⟩ => do
      let decoded := bitwiseToSingleStateDecoder.decode state
      let front ← decoded.front.mapM (encrypt n decoded.pk)
      let back ← decoded.back.mapM (encrypt n decoded.pk)
      return (front, back),
    fun ⟨⟨n, state, ct⟩, ⟨front, back⟩⟩ =>
      (n, (bitwiseToSingleStateDecoder.decode state).stateA,
        encList encBits (front ++ ct :: back)),
    fun ⟨⟨⟨_, state, _⟩, _⟩, b⟩ =>
      if (bitwiseToSingleStateDecoder.decode state).active then b else false,
    ?_, by realize_ppt, by realize_ppt, fun _ _ _ _ state _ => ?_⟩
  · have _ : IsPPTOn encGuessInput (encList encBits)
        (fun ⟨n, state, _⟩ =>
          (bitwiseToSingleStateDecoder.decode state).front.mapM
            (encrypt n (bitwiseToSingleStateDecoder.decode state).pk)) :=
      IsPPTOn.mapMWith (element := encBool) (by realize_ppt)
        (ComputableInPolyTime.bitsToList.comp (by realize_ppt))
    have _ : IsPPTOn (encProd encGuessInput (encList encBits)) (encList encBits)
        (fun ⟨⟨n, state, _⟩, _⟩ =>
          (bitwiseToSingleStateDecoder.decode state).back.mapM
            (encrypt n (bitwiseToSingleStateDecoder.decode state).pk)) :=
      IsPPTOn.mapMWith (element := encBool) (by realize_ppt)
        (ComputableInPolyTime.bitsToList.comp (by realize_ppt))
    realize_ppt
  · dsimp only [bitwiseToSingle, bitwiseToSingleAt]
    by_cases hact : (bitwiseToSingleStateDecoder.decode state).active = true
    · simp [hact, pmf_norm]
    · simp [Bool.eq_false_iff.mpr hact, pmf_norm, PMF.map, Function.comp_def, PMF.bind_const]

section BitwisePPT

variable {valid : ℕ → List Bool → List Bool → List Bool → Bool}
  {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
  {maxLen : ℕ → ℕ} {adversary : WordAdversary}

/-- The `guess` stage of `bitwiseToSingle` is uniform strict PPT whenever `encrypt` and
`adversary.guess` are. -/
theorem isPPTOn_bitwiseToSingle_guess
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, b⟩ => encrypt n k b))
    (hguess : IsPPTOn encGuessInput encBool
      (fun ⟨n, state, ct⟩ => adversary.guess n state ct)) :
    IsPPTOn encGuessInput encBool
      (fun ⟨n, state, ct⟩ =>
        (bitwiseToSingle valid encrypt maxLen adversary).guess n state ct) := by
  obtain ⟨samp, prep, post, hsamp, hprep, hpost, hdecomp⟩ :=
    exists_bitwiseToSingle_guess_decomp hencrypt
  have hrun : IsPPTOn encGuessInput encBool
      (fun x => do
        let pair ← samp x
        let b ← adversary.guess (prep (x, pair)).1 (prep (x, pair)).2.1 (prep (x, pair)).2.2
        return post ((x, pair), b)) := by realize_ppt
  exact hrun.congr fun ⟨n, state, ct⟩ => (hdecomp valid maxLen adversary n state ct).symm

/-- `bitwiseToSingleAt` is uniformly strict PPT whenever `valid`, `maxLen`, `encrypt`, and
`adversary` are. -/
theorem isPPT_bitwiseToSingleAt
    (hvalid : ComputableInPolyTime (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, b⟩ => encrypt n k b))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hadversary : adversary.IsPPT) (split : ℕ) :
    (bitwiseToSingleAt valid encrypt maxLen adversary split).IsPPT where
  choose := by
    have _ := isPPTOn_bitwiseToSingleAt_choose (encrypt := encrypt) hvalid hmax hadversary
    realize_ppt
  guess :=
    isPPTOn_bitwiseToSingle_guess (valid := valid) (maxLen := maxLen) hencrypt hadversary.guess

/-- `bitwiseToSingle` is uniformly strict PPT whenever `valid`, `maxLen`, `encrypt`, and
`adversary` are. -/
theorem isPPT_bitwiseToSingle
    (hvalid : ComputableInPolyTime (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, b⟩ => encrypt n k b))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hadversary : adversary.IsPPT) :
    (bitwiseToSingle valid encrypt maxLen adversary).IsPPT where
  choose := by
    have _ := isPPTOn_bitwiseToSingleAt_choose (encrypt := encrypt) hvalid hmax hadversary
    realize_ppt [bitwiseToSingle]
  guess := isPPTOn_bitwiseToSingle_guess hencrypt hadversary.guess

end BitwisePPT

/-- The `choose` stage of `bitwiseToSingle` at `(n, pk)` depends only on `valid n`, `maxLen n`,
and `adversary.choose n pk`. -/
theorem bitwiseToSingle_choose_congr
    {valid₁ valid₂ : ℕ → List Bool → List Bool → List Bool → Bool}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {maxLen₁ maxLen₂ : ℕ → ℕ} {A₁ A₂ : WordAdversary} {n : ℕ} {pk : List Bool}
    (hv : valid₁ n = valid₂ n) (hm : maxLen₁ n = maxLen₂ n)
    (hc : A₁.choose n pk = A₂.choose n pk) :
    (bitwiseToSingle valid₁ encrypt maxLen₁ A₁).choose n pk =
      (bitwiseToSingle valid₂ encrypt maxLen₂ A₂).choose n pk := by
  simp only [bitwiseToSingle, bitwiseToSingleAt, hv, hm, hc]

/-- The `guess` stage of `bitwiseToSingle` depends only on `encrypt` and `adversary.guess`. -/
theorem bitwiseToSingle_guess_congr
    {valid₁ valid₂ : ℕ → List Bool → List Bool → List Bool → Bool}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {maxLen₁ maxLen₂ : ℕ → ℕ} {A₁ A₂ : WordAdversary} (hg : A₁.guess = A₂.guess) :
    (bitwiseToSingle valid₁ encrypt maxLen₁ A₁).guess =
      (bitwiseToSingle valid₂ encrypt maxLen₂ A₂).guess := by
  simp only [bitwiseToSingle, bitwiseToSingleAt, hg]

/-- The advised `choose` stage of `bitwiseToSingle` is uniform strict PPT whenever `valid`,
`maxLen`, and `choose` are. -/
theorem isPPTOn_bitwiseToSingle_choose_advised
    {valid : ℕ → List Bool → List Bool → List Bool → List Bool → Bool}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {maxLen : ℕ → List Bool → ℕ}
    {choose : (ℕ × List Bool) × List Bool → ProbComp (ChoiceOut (List Bool))}
    {guess : ℕ → List Bool → List Bool → ProbComp Bool}
    (hvalid : ComputableInPolyTime (fun ⟨⟨n, a⟩, pk, m₀, m₁⟩ => valid n a pk m₀ m₁)
      (encProd (encProd encUnary encBits) (encProd encBits (encProd encBits encBits))) encBool)
    (hmax : ComputableInPolyTime (fun ⟨n, a⟩ => maxLen n a) (encProd encUnary encBits) encUnary)
    (hchoose : IsPPTOn (encProd (encProd encUnary encBits) encBits)
      (encChoiceOut encBits) choose) :
    IsPPTOn (encProd (encProd encUnary encBits) encBits) (encChoiceOut encBool)
      (fun ⟨⟨n, a⟩, pk⟩ =>
        (bitwiseToSingle (fun k => valid k a) encrypt (fun k => maxLen k a)
          ⟨fun k pk' => choose ((k, a), pk'), guess⟩).choose n pk) := by
  have _ : IsPPTOn (encProd (encProd (encProd encUnary encBits) encBits) encUnary)
      (encChoiceOut encBool)
      (fun ⟨⟨⟨n, a⟩, pk⟩, split⟩ =>
        (bitwiseToSingleAt (fun k => valid k a) encrypt (fun k => maxLen k a)
          ⟨fun k pk' => choose ((k, a), pk'), guess⟩ split).choose n pk) := by
    realize_ppt [bitwiseToSingleAt]
  realize_ppt [bitwiseToSingle]

/-! ### Coordinate hybrid games and exact advantage identity -/

section BitwiseHybrid

variable (valid : ℕ → List Bool → List Bool → List Bool → Bool)
  (keyGen : ℕ → ProbComp (List Bool × List Bool))
  (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
  (maxLen : ℕ → ℕ) (adversary : WordAdversary)

/-- Coordinate hybrid experiment at `split : ℕ`: on admissible challenges `(m₀, m₁)`, encrypt the
mixed word `m₁.take split ++ m₀.drop split` with `bitwiseEncrypt encrypt`. -/
noncomputable def bitwiseHybridGameOn (split n : ℕ) : ProbComp Bool := do
  let keys ← keyGen n
  let choice ← adversary.choose n keys.1
  if valid n keys.1 choice.msg₀ choice.msg₁ then
    let ct ← bitwiseEncrypt encrypt n keys.1 (choice.msg₁.take split ++ choice.msg₀.drop split)
    adversary.guess n choice.state ct
  else
    return false

/-- At `split = 0`, `bitwiseHybridGameOn` is the `false` side of `gameOn`. -/
@[simp]
theorem eval_bitwiseHybridGameOn_zero (n : ℕ) :
    ProbComp.eval (bitwiseHybridGameOn valid keyGen encrypt adversary 0 n) =
      ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) adversary false n) := by
  simp only [bitwiseHybridGameOn, gameOn, List.take_zero, List.drop_zero, List.nil_append,
    Bool.false_eq_true, ↓reduceIte]

/-- When admissible challenges on supported keys have equal lengths at most `split`,
`bitwiseHybridGameOn` at `split` is the `true` side of `gameOn`. -/
theorem eval_bitwiseHybridGameOn_of_le {split n : ℕ}
    (hlen : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length ∧ m₀.length ≤ split) :
    ProbComp.eval (bitwiseHybridGameOn valid keyGen encrypt adversary split n) =
      ProbComp.eval (gameOn valid keyGen (bitwiseEncrypt encrypt) adversary true n) := by
  simp only [bitwiseHybridGameOn, gameOn, pmf_norm, ↓reduceIte]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys =>
    congrArg (PMF.bind _) (funext fun choice => ?_)
  by_cases hv : valid n keys.1 choice.msg₀ choice.msg₁ = true
  · obtain ⟨heq, hle⟩ := hlen keys hkeys _ _ hv
    simp only [hv, ↓reduceIte, List.take_of_length_le (heq ▸ hle), List.drop_eq_nil_of_le hle,
      List.append_nil]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- Single-coordinate hybrid step for `bitwiseHybridGameOn`. -/
theorem bitwiseHybridGameOn_step_gap {split n : ℕ} (hlt : split < maxLen n)
    (heqLen : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length) :
    (Game.succProbability
        (ProbComp.eval (bitwiseHybridGameOn valid keyGen encrypt adversary split n)) : ℝ) -
      Game.succProbability
        (ProbComp.eval (bitwiseHybridGameOn valid keyGen encrypt adversary (split + 1) n)) =
      (Game.succProbability
        (ProbComp.eval
          (game keyGen encrypt
            (bitwiseToSingleAt valid encrypt maxLen adversary split) false n)) : ℝ) -
      Game.succProbability
        (ProbComp.eval
          (game keyGen encrypt
            (bitwiseToSingleAt valid encrypt maxLen adversary split) true n)) := by
  refine Game.succProbability_sub_eq_of_add_eq ?_
  simp only [bitwiseHybridGameOn, game, gameOn, bitwiseToSingleAt, decide_eq_true hlt,
    Bool.and_true, pmf_norm, ↓reduceIte, Bool.false_eq_true, apply_ite ProbComp.eval]
  refine PMF.bind_apply_add_eq_on_support fun keys hkeys =>
    PMF.bind_apply_add_eq_on_support fun choice _ => ?_
  by_cases hv : valid n keys.1 choice.msg₀ choice.msg₁ = true
  · have hlenEq := heqLen keys hkeys _ _ hv
    by_cases hs : split < choice.msg₀.length
    · simp only [hv, decide_eq_true hs, Bool.and_self, ↓reduceIte, PMF.pure_bind,
        bitwiseToSingleStateDecoder.decode_enc]
      have hsplice (b : Bool) :
          (ProbComp.eval (encrypt n keys.1 b)).bind (fun ct =>
            (ProbComp.eval ((choice.msg₁.take split).mapM (encrypt n keys.1))).bind fun front =>
              (ProbComp.eval ((choice.msg₀.drop (split + 1)).mapM (encrypt n keys.1))).bind
                fun back => ProbComp.eval (adversary.guess n choice.state
                  (encList encBits (front ++ ct :: back)))) =
            (ProbComp.eval (bitwiseEncrypt encrypt n keys.1
              (choice.msg₁.take split ++ b :: choice.msg₀.drop (split + 1)))).bind
              (fun ct => ProbComp.eval (adversary.guess n choice.state ct)) := by
        simpa only [pmf_norm, bitwiseEncrypt, ProbComp.eval_map, PMF.bind_map,
          Function.comp_def] using
          congrArg (fun p : PMF (List (List Bool)) =>
            p.bind fun cts => ProbComp.eval (adversary.guess n choice.state (encList encBits cts)))
            (ProbComp.eval_mapM_splice (encrypt n keys.1) (choice.msg₁.take split) b
              (choice.msg₀.drop (split + 1)))
      rw [hsplice, hsplice, List.getD_eq_getElem _ _ hs, List.getElem_cons_drop,
        List.getD_eq_getElem _ _ (hlenEq ▸ hs), ← List.singleton_append, ← List.append_assoc,
        List.take_append_getElem, add_comm]
    · have hle₀ : choice.msg₀.length ≤ split := Nat.le_of_not_lt hs
      have hle₁ : choice.msg₁.length ≤ split := hlenEq ▸ hle₀
      simp only [hv, decide_eq_false hs, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
        PMF.pure_bind, decode_rejectBitwiseToSingleState, PMF.bind_const,
        List.take_of_length_le hle₁, List.take_of_length_le (hle₁.trans (Nat.le_succ _)),
        List.drop_eq_nil_of_le hle₀, List.drop_eq_nil_of_le (hle₀.trans (Nat.le_succ _))]
  · simp only [hv, Bool.false_and, Bool.false_eq_true, ↓reduceIte, PMF.pure_bind,
      decode_rejectBitwiseToSingleState, PMF.bind_const]

/-- Whenever `maxLen n ≤ split`, `bitwiseToSingleAt ... split` always evaluates to
`PMF.pure false`. -/
theorem eval_game_bitwiseToSingleAt_of_le {split : ℕ} (bit : Bool) {n : ℕ}
    (hle : maxLen n ≤ split) :
    ProbComp.eval
      (game keyGen encrypt (bitwiseToSingleAt valid encrypt maxLen adversary split) bit n) =
      PMF.pure false := by
  simp only [game, gameOn, bitwiseToSingleAt, decide_eq_false (Nat.not_lt.mpr hle),
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, pmf_norm,
    decode_rejectBitwiseToSingleState, PMF.bind_const]

/-- Running `bitwiseToSingle` averages `bitwiseToSingleAt` uniformly over
`Fin (dyadicSize (maxLen n))`, padding out-of-range indices with `PMF.pure false`. -/
theorem eval_game_bitwiseToSingle (bit : Bool) (n : ℕ) :
    ProbComp.eval (game keyGen encrypt (bitwiseToSingle valid encrypt maxLen adversary) bit n) =
      (PMF.uniformOfFintype (Fin (dyadicSize (maxLen n)))).bind fun i =>
        if i.val < maxLen n then
          ProbComp.eval
            (game keyGen encrypt (bitwiseToSingleAt valid encrypt maxLen adversary i.val) bit n)
        else PMF.pure false := by
  simp only [game, gameOn, bitwiseToSingle, ProbComp.eval_sampleDyadicIndex, pmf_norm, ↓reduceIte]
  pmf_swap with i
  by_cases hi : i.val < maxLen n
  · exact (ite_eq_left hi).symm
  · simpa only [ite_eq_right hi, game, gameOn, ↓reduceIte, ProbComp.eval_bind,
        bitwiseToSingleAt] using
      eval_game_bitwiseToSingleAt_of_le valid keyGen encrypt maxLen adversary bit
        (Nat.le_of_not_lt hi)

/-- Exact coordinate-hybrid advantage identity for `bitwiseEncrypt` with factor
`dyadicSize (maxLen n)`. -/
theorem advantage_bitwiseEncrypt_eq (n : ℕ)
    (hlen : ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length ∧ m₀.length ≤ maxLen n) :
    advantage (gameOn valid keyGen (bitwiseEncrypt encrypt) adversary) n =
      dyadicSize (maxLen n) *
        advantage (game keyGen encrypt (bitwiseToSingle valid encrypt maxLen adversary)) n := by
  have hred := Game.succProbability_hybrid_reduction
    (games := fun split =>
      ProbComp.eval (bitwiseHybridGameOn valid keyGen encrypt adversary split n))
    (game1 := fun split => ProbComp.eval
      (game keyGen encrypt (bitwiseToSingleAt valid encrypt maxLen adversary split) false n))
    (game2 := fun split => ProbComp.eval
      (game keyGen encrypt (bitwiseToSingleAt valid encrypt maxLen adversary split) true n))
    (maxLen n) (dyadicSize (maxLen n)) (lt_dyadicSize (maxLen n)).le 1
    (fun split hs => by
      simpa only [one_mul] using bitwiseHybridGameOn_step_gap valid keyGen encrypt maxLen adversary
        hs fun keys hkeys m₀ m₁ hv => (hlen keys hkeys m₀ m₁ hv).1)
  rw [eval_bitwiseHybridGameOn_zero, eval_bitwiseHybridGameOn_of_le valid keyGen encrypt adversary
    hlen, mul_one] at hred
  simp only [advantage, eval_game_bitwiseToSingle]
  exact NNReal.eq <| by
    rw [NNReal.coe_mul, Game.coe_advantage, Game.coe_advantage, NNReal.coe_natCast, hred,
      abs_mul, Nat.abs_cast]

end BitwiseHybrid

/-! ### Asymptotic 1-bit-to-multi-bit chosen-plaintext security -/

/-- Bounded-length bitwise hybrid step: single-bit `INDCPA keyGen encrypt` and strict-PPT
`encrypt` imply `INDCPAOn valid encBits keyGen (bitwiseEncrypt encrypt)`. -/
theorem INDCPA.indcpaOn_bitwiseEncrypt
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {maxLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime (fun ⟨n, k, m₀, m₁⟩ => valid n k m₀ m₁)
      (encChallengePairInput encBits) encBool)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, b⟩ => encrypt n k b))
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    (hlen : ∀ n, ∀ keys ∈ (ProbComp.eval (keyGen n)).support, ∀ m₀ m₁,
      valid n keys.1 m₀ m₁ = true → m₀.length = m₁.length ∧ m₀.length ≤ maxLen n)
    (h : INDCPA keyGen encrypt) :
    INDCPAOn valid encBits keyGen (bitwiseEncrypt encrypt) := by
  intro adversary hadversary
  have hsingle := h (bitwiseToSingle valid encrypt maxLen adversary)
    (isPPT_bitwiseToSingle hvalid hencrypt hmax hadversary)
  negligible using fun n =>
    (advantage_bitwiseEncrypt_eq valid keyGen encrypt maxLen adversary n (hlen n)).le

/-- Chosen-plaintext security on `validBoundedWords maxLen` for every unary polynomial-time
length cap `maxLen` implies full `WordINDCPA` whenever supported public keys have polynomially
bounded bit-length. -/
theorem wordINDCPA_of_indcpaOn_validBoundedWords
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encWord : ℕ → List Bool → List Bool → ProbComp (List Bool)}
    {pkBound : ℕ → ℕ}
    (hpkBound : Cslib.PolynomiallyBounded pkBound)
    (hpkLen : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support → keys.1.length ≤ pkBound n)
    (hbounded : ∀ (maxLen : ℕ → ℕ), ComputableInPolyTime maxLen encUnary encUnary →
      INDCPAOn (validBoundedWords maxLen) encBits keyGen encWord) :
    WordINDCPA keyGen encWord := by
  intro adversary hadversary
  obtain ⟨ck, dk, hpkPoly⟩ := Cslib.polynomiallyBounded_iff_le.mp hpkBound
  obtain ⟨ca, da, hchooseLen⟩ := hadversary.choose.on.length_le
  let maxLen (n : ℕ) : ℕ := ca * (2 * n + 2 * (ck * (n + 1) ^ dk) + 4) ^ da
  have hmax : ComputableInPolyTime maxLen encUnary encUnary := by
    dsimp only [maxLen]
    fun_prop
  have heqGame (bit : Bool) (n : ℕ) :
      ProbComp.eval (gameOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) keyGen
        encWord adversary bit n) =
      ProbComp.eval (gameOn (validBoundedWords maxLen) keyGen encWord adversary bit n) := by
    simp only [gameOn, pmf_norm, apply_ite ProbComp.eval]
    refine PMF.bind_congr_on_support _ _ _ fun keys hkeys =>
      PMF.bind_congr_on_support _ _ _ fun choice hchoice => ?_
    have hk : keys.1.length ≤ ck * (n + 1) ^ dk := (hpkLen n keys hkeys).trans (hpkPoly n)
    have hin : (encProd encUnary encBits (n, keys.1)).length + 1 ≤
        2 * n + 2 * (ck * (n + 1) ^ dk) + 4 := by enc_len
    have hm₀ : choice.msg₀.length ≤ (encChoiceOut encBits choice).length := by
      enc_len [encChoiceOut_apply, encChoiceOutFields, encMessagePair_apply]
    have hmsgLen : choice.msg₀.length ≤ maxLen n :=
      hm₀.trans ((hchooseLen (n, keys.1) choice hchoice).trans
        (Nat.mul_le_mul_left ca (Nat.pow_le_pow_left hin da)))
    simp only [validBoundedWords, decide_eq_true hmsgLen, Bool.and_true]
  simpa only [heqGame] using hbounded maxLen hmax adversary hadversary

/-- Public-key-bounded bitwise hybrid step: single-bit `INDCPA keyGen encrypt` and strict-PPT
`encrypt` imply `WordINDCPA keyGen (bitwiseEncrypt encrypt)`. -/
theorem INDCPA.wordINDCPA_bitwiseEncrypt_of_publicKey_length_le
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    {pkBound : ℕ → ℕ}
    (hpkBound : Cslib.PolynomiallyBounded pkBound)
    (hpkLen : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support → keys.1.length ≤ pkBound n)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, b⟩ => encrypt n k b))
    (h : INDCPA keyGen encrypt) :
    WordINDCPA keyGen (bitwiseEncrypt encrypt) :=
  wordINDCPA_of_indcpaOn_validBoundedWords hpkBound hpkLen fun maxLen hmax =>
    h.indcpaOn_bitwiseEncrypt (computableInPolyTime_validBoundedWords hmax) hencrypt hmax
      fun _ _ _ _ _ hv => by
        simpa only [validBoundedWords, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] using hv

/-- Single-challenge bitwise reduction step (library infrastructure after [KatzLindell2020],
Section 12.2.2, locator not verified, rather than Theorem 12.6's multi-encryption oracle endpoint;
cf. [BonehShoup2023], Section 11.3.2, which lifts single- to multi-challenge CPA security over one
message space `M` rather than `{0, 1} → {0, 1}^ℓ`): when `keyGen` and `encrypt` are uniform strict
PPT, single-bit `INDCPA keyGen encrypt` implies `WordINDCPA keyGen (bitwiseEncrypt encrypt)`. -/
theorem INDCPA.wordINDCPA_bitwiseEncrypt
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Bool → ProbComp (List Bool)}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencrypt : IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, b⟩ => encrypt n k b))
    (h : INDCPA keyGen encrypt) :
    WordINDCPA keyGen (bitwiseEncrypt encrypt) := by
  obtain ⟨c, d, hcap, hbound⟩ := exists_keyLength_bound hkeyGen
  exact h.wordINDCPA_bitwiseEncrypt_of_publicKey_length_le hcap.polynomiallyBounded
    (fun n keys hkeys => (Nat.le_add_right _ _).trans (hbound n keys hkeys)) hencrypt

end Cslib.Crypto.Encryption
