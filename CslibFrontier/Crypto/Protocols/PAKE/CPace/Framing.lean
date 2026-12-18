/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Data.Nat.Log

/-!
# CPace byte-level framing, ordered concatenation, and transcripts

This module formalizes the byte-level framing, string ordering, generator-string padding, and
transcript construction of the CFRG CPace balanced PAKE specification
(`cfrg/draft-irtf-cfrg-cpace`, commit `8fb4056e1b9201927d9f651b9970d9d5660c7892`, rendered Sections
6.3, 7.2, 8.1, 10.2, and Appendices A.1–A.3, B.1) over `List Cslib.Crypto.Byte`:

1. **Unsigned LEB128 (`leb128Encode`, `leb128Decode`):** 7-bit little-endian variable-length
   integer encoding (Section 6.3, Appendix A.1.1) paired with its canonical decoder (rejecting
   truncated inputs and non-canonical zero continuations), proving exact round-trip decoding
   (`leb128Decode_encode_append`, `leb128Decode_eq_some_iff`), prefix-free injectivity
   (`leb128Encode_append_inj`, `leb128Encode_injective`), non-emptiness (`leb128Encode_ne_nil`),
   and the exact encoded byte length `(leb128Encode n).length = Nat.log 128 n + 1`
   (`leb128Encode_length`, `leb128Encode_length_le_iff`).
2. **Length-prefixed framing (`prependLen`, `parsePrependLen`, `lvCat`):** Exact `prepend_len`
   and `lv_cat` functions (Section 6.3, Appendices A.1.1 and A.1.3) with prefix-free parsing and
   injectivity (`parsePrependLen_append`, `prependLen_append_inj`, `lvCat_append_inj`,
   `lvCat_injective`).
3. **Lexicographic ordering and ordered concatenation (`lexGreater`, `oCat`):** Exact byte-string
   comparison (`lexiographically_larger`, Appendix A.3.1) and role-free ordered concatenation
   (`o_cat`, Section 6.3 and Appendix A.3.2), proving strict-total-order axioms
   (`lexGreater_irrefl`, `lexGreater_asymm`, `lexGreater_trans`, `lexGreater_or_eq_or_symm`),
   unconditional commutativity (`oCat_comm`), and unordered-pair recovery on prefix-free inputs
   (`oCat_eq_iff_of_append_inj`).
4. **Protocol transcripts, generator string, and ISK input (`transcriptIR`, `transcriptOC`,
   `zpadLen`, `generatorString`, `iskInput`):** Initiator–responder and symmetric transcripts
   (Section 6.3, Appendices A.3.4 and A.3.6), zero-padded generator input (Section 8.1,
   Appendix A.2), and session-key hash preimage (Section 7.2), proving symmetric commutativity
   (`transcriptOC_comm`), exact unordered-pair and joint injectivity (`transcriptIR_injective`,
   `transcriptOC_eq_iff`, `generatorString_injective`, `iskInput_injective`), and Section 8.1's
   first-block zero-padding length guarantees (`generatorString_prefix_length_ge`,
   `generatorString_prefix_length_eq`, `generatorString_length_eq`).

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.CPace.asciiBytes`, `Cslib.Crypto.Protocols.PAKE.CPace.zeroBytes`:
  ASCII octet conversion and zero-byte padding helper.
* `Cslib.Crypto.Protocols.PAKE.CPace.leb128Encode`,
  `Cslib.Crypto.Protocols.PAKE.CPace.leb128Decode`: unsigned LEB128 encoder and canonical decoder.
* `Cslib.Crypto.Protocols.PAKE.CPace.prependLen`,
  `Cslib.Crypto.Protocols.PAKE.CPace.parsePrependLen`,
  `Cslib.Crypto.Protocols.PAKE.CPace.lvCat`: LEB128 length-value framing and concatenation.
* `Cslib.Crypto.Protocols.PAKE.CPace.lexGreater`,
  `Cslib.Crypto.Protocols.PAKE.CPace.oCat`: byte-string lexicographic comparison and ordered
  concatenation.
* `Cslib.Crypto.Protocols.PAKE.CPace.transcriptIR`,
  `Cslib.Crypto.Protocols.PAKE.CPace.transcriptOC`: initiator–responder and symmetric transcripts.
* `Cslib.Crypto.Protocols.PAKE.CPace.zpadLen`,
  `Cslib.Crypto.Protocols.PAKE.CPace.generatorString`,
  `Cslib.Crypto.Protocols.PAKE.CPace.iskInput`: generator-string padding and `ISK` hash preimage.

## Main results

* `Cslib.Crypto.Protocols.PAKE.CPace.leb128Decode_encode_append`,
  `Cslib.Crypto.Protocols.PAKE.CPace.leb128Decode_eq_some_iff`,
  `Cslib.Crypto.Protocols.PAKE.CPace.leb128Encode_injective`,
  `Cslib.Crypto.Protocols.PAKE.CPace.leb128Encode_ne_nil`,
  `Cslib.Crypto.Protocols.PAKE.CPace.leb128Encode_length`: exact round-trip, injectivity, and
  byte-length characterization of unsigned LEB128.
* `Cslib.Crypto.Protocols.PAKE.CPace.parsePrependLen_append`,
  `Cslib.Crypto.Protocols.PAKE.CPace.prependLen_append_inj`,
  `Cslib.Crypto.Protocols.PAKE.CPace.lvCat_append_inj`,
  `Cslib.Crypto.Protocols.PAKE.CPace.lvCat_injective`: unambiguous parsing and unconditional
  injectivity of `prependLen` and `lvCat`.
* `Cslib.Crypto.Protocols.PAKE.CPace.lexGreater_irrefl`,
  `Cslib.Crypto.Protocols.PAKE.CPace.lexGreater_asymm`,
  `Cslib.Crypto.Protocols.PAKE.CPace.lexGreater_trans`,
  `Cslib.Crypto.Protocols.PAKE.CPace.lexGreater_or_eq_or_symm`,
  `Cslib.Crypto.Protocols.PAKE.CPace.oCat_comm`,
  `Cslib.Crypto.Protocols.PAKE.CPace.oCat_eq_iff_of_append_inj`: strict total order for
  `lexGreater` and commutativity plus unordered-pair recovery for `oCat`.
* `Cslib.Crypto.Protocols.PAKE.CPace.transcriptIR_injective`,
  `Cslib.Crypto.Protocols.PAKE.CPace.transcriptOC_comm`,
  `Cslib.Crypto.Protocols.PAKE.CPace.transcriptOC_eq_iff`,
  `Cslib.Crypto.Protocols.PAKE.CPace.generatorString_prefix_length_ge`,
  `Cslib.Crypto.Protocols.PAKE.CPace.generatorString_prefix_length_eq`,
  `Cslib.Crypto.Protocols.PAKE.CPace.generatorString_injective`,
  `Cslib.Crypto.Protocols.PAKE.CPace.iskInput_injective`: transcript symmetry, first-block
  padding guarantees, and preimage injectivity for CPace hashing.

## References

* M. Abdalla, B. Haase, and J. Hesse, *CPace, a balanced composable PAKE*,
  `cfrg/draft-irtf-cfrg-cpace` (commit `8fb4056e1b9201927d9f651b9970d9d5660c7892`), rendered
  Sections 6.3 ("Notation for string operations"), 7.2 ("CPace protocol instructions"), 8.1
  ("Common function for computing generators"), 10.2 ("Hashing protocol transcripts"), and
  Appendices A.1–A.3 and B.1.
-/

public section

namespace Cslib.Crypto.Protocols.PAKE.CPace

open Cslib.Crypto

/-! ### Basic byte-string helpers -/

/-- Encode an ASCII label string as a list of `Cslib.Crypto.Byte`, taking each character code
modulo `256` (used for CPace ASCII literals such as `b"oc"` and `b"_ISK"`). -/
@[expose] def asciiBytes (s : String) : List Byte :=
  s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

/-- `zero_bytes(n)` (`draft-irtf-cfrg-cpace`, Section 6.3): `n` zero octets. -/
abbrev zeroBytes (n : ℕ) : List Byte :=
  List.replicate n (0 : Byte)

/-! ### Unsigned LEB128 encoding and canonical decoding -/

/-- Structurally recursive fuel-bounded helper for `leb128Encode`. -/
@[expose] def leb128EncodeAux : ℕ → ℕ → List Byte
  | 0, m => [⟨m % 128, by omega⟩]
  | fuel + 1, m =>
    if h : m < 128 then [⟨m, by omega⟩]
    else ⟨m % 128 + 128, by omega⟩ :: leb128EncodeAux fuel (m / 128)

/-- Unsigned LEB128 encoding of a natural number (`draft-irtf-cfrg-cpace`, Section 6.3 and
Appendix A.1.1): emits 7 bits per byte starting from the least-significant bits, setting bit 7
whenever nonzero high bits remain. -/
@[expose] def leb128Encode (n : ℕ) : List Byte :=
  leb128EncodeAux n n

private theorem leb128EncodeAux_eq {f₁ f₂ m : ℕ} (h₁ : m ≤ f₁) (h₂ : m ≤ f₂) :
    leb128EncodeAux f₁ m = leb128EncodeAux f₂ m := by
  induction f₁ generalizing f₂ m with
  | zero =>
    have hm : m = 0 := by omega
    subst hm
    cases f₂ <;> simp [leb128EncodeAux]
  | succ f₁ ih =>
    cases f₂ with
    | zero =>
      have hm : m = 0 := by omega
      subst hm
      simp [leb128EncodeAux]
    | succ f₂ =>
      simp only [leb128EncodeAux]
      by_cases hm : m < 128
      · simp [hm]
      · simp only [hm, ↓reduceDIte, List.cons.injEq, true_and]
        exact ih (by omega) (by omega)

/-- Single-byte equation for `leb128Encode` on values strictly below `128`. -/
@[simp, scoped grind =] theorem leb128Encode_of_lt {n : ℕ} (h : n < 128) :
    leb128Encode n = [⟨n, by omega⟩] := by
  cases n with
  | zero => rfl
  | succ k => simp [leb128Encode, leb128EncodeAux, h]

/-- Recursive step equation for `leb128Encode` on values at least `128`. -/
@[scoped grind =] theorem leb128Encode_of_ge {n : ℕ} (h : 128 ≤ n) :
    leb128Encode n = ⟨n % 128 + 128, by omega⟩ :: leb128Encode (n / 128) := by
  cases n with
  | zero => omega
  | succ k =>
    have hnot : ¬ k + 1 < 128 := by omega
    simp only [leb128Encode, leb128EncodeAux, hnot, ↓reduceDIte, List.cons.injEq, true_and]
    exact leb128EncodeAux_eq (by omega) (le_refl _)

/-- `leb128Encode n` always emits at least one byte (even for `n = 0`). -/
@[simp] theorem leb128Encode_ne_nil (n : ℕ) : leb128Encode n ≠ [] := by
  by_cases h : n < 128
  · simp [leb128Encode_of_lt h]
  · simp [leb128Encode_of_ge (Nat.le_of_not_lt h)]

/-- Every LEB128 encoding has strictly positive length. -/
theorem leb128Encode_length_pos (n : ℕ) : 0 < (leb128Encode n).length :=
  List.length_pos_of_ne_nil (leb128Encode_ne_nil n)

scoped grind_pattern leb128Encode_length_pos => (leb128Encode n).length

/-- Values below `128` encode in exactly one byte under LEB128. -/
@[scoped grind =] theorem leb128Encode_length_of_lt {n : ℕ} (h : n < 128) :
    (leb128Encode n).length = 1 := by
  simp [leb128Encode_of_lt h]

/-- Exact byte-length characterization of unsigned LEB128: `len(LEB128(n)) = ⌊log₁₂₈ n⌋ + 1`
(with `Nat.log 128 0 = 0`, matching the single byte `[0x00]` for `0`). -/
theorem leb128Encode_length (n : ℕ) : (leb128Encode n).length = Nat.log 128 n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 128
    · rw [leb128Encode_length_of_lt h, Nat.log_eq_zero_iff.mpr (.inl h)]
    · have hge : 128 ≤ n := Nat.le_of_not_lt h
      rw [leb128Encode_of_ge hge, List.length_cons, ih (n / 128) (by omega),
        Nat.log_of_one_lt_of_le (by decide : 1 < 128) hge]

/-- For `1 ≤ k`, `leb128Encode n` fits in at most `k` bytes if and only if `n < 128 ^ k`. -/
theorem leb128Encode_length_le_iff {n k : ℕ} (hk : 1 ≤ k) :
    (leb128Encode n).length ≤ k ↔ n < 128 ^ k := by
  rw [leb128Encode_length]
  by_cases hn : n = 0
  · subst hn
    have hpos : 0 < 128 ^ k := Nat.pow_pos (by decide : 0 < 128)
    simp only [Nat.log_zero_right, Nat.zero_add, hpos, iff_true]
    exact hk
  · have hlt : Nat.log 128 n < k ↔ n < 128 ^ k :=
      Nat.log_lt_iff_lt_pow (by decide : 1 < 128) hn
    omega

/-- Canonical unsigned LEB128 decoder returning the decoded natural number and the remaining suffix.
Rejects empty/truncated byte streams and non-canonical zero-padded continuations (where the decoded
high part is `0`), so `leb128Decode` is the exact partial inverse of `leb128Encode`. -/
@[expose] def leb128Decode : List Byte → Option (ℕ × List Byte)
  | [] => none
  | b :: rest =>
    if b.val < 128 then
      some (b.val, rest)
    else
      match leb128Decode rest with
      | none => none
      | some (hi, rem) =>
        if hi = 0 then none else some ((b.val - 128) + 128 * hi, rem)

/-- `leb128Decode` on `[]` fails with `none`. -/
@[simp, scoped grind =] theorem leb128Decode_nil : leb128Decode [] = none := rfl

/-- Exact prefix-free round trip: decoding `leb128Encode n ++ rest` recovers `(n, rest)`. -/
@[simp, scoped grind =] theorem leb128Decode_encode_append (n : ℕ) (rest : List Byte) :
    leb128Decode (leb128Encode n ++ rest) = some (n, rest) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n < 128
    · simp [leb128Decode, h]
    · have hge : 128 ≤ n := Nat.le_of_not_lt h
      have hdiv_pos : n / 128 ≠ 0 := by omega
      have hnotlt : ¬ n % 128 + 128 < 128 := by omega
      rw [leb128Encode_of_ge hge, List.cons_append, leb128Decode]
      simp only [hnotlt, ↓reduceIte, ih (n / 128) (by omega), hdiv_pos, Option.some.injEq,
        Prod.mk.injEq, and_true]
      omega

/-- Exact characterization of canonical LEB128 decoding: `leb128Decode bs = some (n, rest)` if and
only if `bs = leb128Encode n ++ rest`. -/
theorem leb128Decode_eq_some_iff {bs : List Byte} {n : ℕ} {rest : List Byte} :
    leb128Decode bs = some (n, rest) ↔ bs = leb128Encode n ++ rest := by
  constructor
  · intro h
    induction bs generalizing n rest with
    | nil => cases h
    | cons b tail ih =>
      simp only [leb128Decode] at h
      by_cases hb : b.val < 128
      · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [leb128Encode_of_lt hb, List.singleton_append]
      · simp only [hb, ↓reduceIte] at h
        cases htail : leb128Decode tail with
        | none => simp [htail] at h
        | some p =>
          obtain ⟨hi, rem⟩ := p
          simp only [htail] at h
          by_cases hhi : hi = 0
          · simp [hhi] at h
          · simp only [hhi, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hlt256 : b.val < 256 := b.isLt
            have hge : 128 ≤ b.val - 128 + 128 * hi := by omega
            have hmod : (b.val - 128 + 128 * hi) % 128 + 128 = b.val := by omega
            have hdiv : (b.val - 128 + 128 * hi) / 128 = hi := by omega
            rw [leb128Encode_of_ge hge, List.cons_append, hdiv, ← ih htail]
            exact congrArg (· :: tail) (Fin.ext hmod.symm)
  · rintro rfl
    exact leb128Decode_encode_append n rest

/-- `leb128Encode` is prefix-free: equal appended byte streams determine both the integer and the
trailing suffix. -/
theorem leb128Encode_append_inj {n₁ n₂ : ℕ} {r₁ r₂ : List Byte}
    (h : leb128Encode n₁ ++ r₁ = leb128Encode n₂ ++ r₂) :
    n₁ = n₂ ∧ r₁ = r₂ := by
  have hdec := congrArg leb128Decode h
  simp only [leb128Decode_encode_append, Option.some.injEq, Prod.mk.injEq] at hdec
  exact hdec

/-- `leb128Encode` is injective on `ℕ`. -/
theorem leb128Encode_injective : Function.Injective leb128Encode := by
  intro n₁ n₂ h
  exact (leb128Encode_append_inj (r₁ := []) (r₂ := []) (by simpa only [List.append_nil] using h)).1

/-! ### Length-prefixed framing (`prependLen` and `lvCat`) -/

/-- `prepend_len(data)` (`draft-irtf-cfrg-cpace`, Section 6.3 and Appendix A.1.1): prepends the
unsigned LEB128 encoding of `data.length` to `data`. -/
@[expose] def prependLen (data : List Byte) : List Byte :=
  leb128Encode data.length ++ data

/-- `prependLen data` is always non-empty. -/
@[simp] theorem prependLen_ne_nil (data : List Byte) : prependLen data ≠ [] := by
  simp [prependLen]

/-- Byte length of `prependLen data`. -/
@[simp, scoped grind =] theorem prependLen_length (data : List Byte) :
    (prependLen data).length = (leb128Encode data.length).length + data.length :=
  List.length_append

/-- `prependLen data` is strictly longer than `data`. -/
theorem prependLen_length_gt (data : List Byte) : data.length < (prependLen data).length := by
  have hpos := leb128Encode_length_pos data.length
  rw [prependLen_length]
  omega

/-- Parse a single `prependLen`-framed field from the front of `bs`, returning `(data, rest)` on
success or `none` if the LEB128 header is invalid or the payload is truncated. -/
@[expose] def parsePrependLen (bs : List Byte) : Option (List Byte × List Byte) := do
  let (len, rem) ← leb128Decode bs
  if len ≤ rem.length then
    some (rem.take len, rem.drop len)
  else
    none

/-- Exact prefix-free round trip for `prependLen` and `parsePrependLen`. -/
@[simp, scoped grind =] theorem parsePrependLen_append (data rest : List Byte) :
    parsePrependLen (prependLen data ++ rest) = some (data, rest) := by
  have hle : data.length ≤ (data ++ rest).length := by simp
  simp only [parsePrependLen, prependLen, List.append_assoc, Option.bind_eq_bind,
    leb128Decode_encode_append, Option.bind_some, hle, ↓reduceIte, List.take_left, List.drop_left]

/-- Exact characterization of `parsePrependLen`: `parsePrependLen bs = some (data, rest)` if and
only if `bs = prependLen data ++ rest`. -/
theorem parsePrependLen_eq_some_iff {bs data rest : List Byte} :
    parsePrependLen bs = some (data, rest) ↔ bs = prependLen data ++ rest := by
  constructor
  · intro h
    simp only [parsePrependLen, Option.bind_eq_bind] at h
    cases hdec : leb128Decode bs with
    | none => simp [hdec] at h
    | some p =>
      obtain ⟨len, rem⟩ := p
      simp only [hdec, Option.bind_some] at h
      by_cases hle : len ≤ rem.length
      · simp only [hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hlen : (rem.take len).length = len := List.length_take_of_le hle
        rw [leb128Decode_eq_some_iff.mp hdec, prependLen, hlen, List.append_assoc,
          List.take_append_drop]
      · simp [hle] at h
  · rintro rfl
    exact parsePrependLen_append data rest

/-- `prependLen` is prefix-free: equal appended byte streams recover both the payload and the
trailing suffix. -/
theorem prependLen_append_inj {a b r₁ r₂ : List Byte}
    (h : prependLen a ++ r₁ = prependLen b ++ r₂) :
    a = b ∧ r₁ = r₂ := by
  have hdec := congrArg parsePrependLen h
  simp only [parsePrependLen_append, Option.some.injEq, Prod.mk.injEq] at hdec
  exact hdec

/-- `prependLen` is injective on byte strings. -/
theorem prependLen_injective : Function.Injective prependLen := by
  intro a b h
  exact (prependLen_append_inj (r₁ := []) (r₂ := []) (by simpa only [List.append_nil] using h)).1

/-- `lv_cat(a₀, a₁, ...)` (`draft-irtf-cfrg-cpace`, Section 6.3 and Appendix A.1.3): concatenates
the `prependLen` encodings of every field in `fields`. -/
@[expose] def lvCat : List (List Byte) → List Byte
  | [] => []
  | x :: xs => prependLen x ++ lvCat xs

/-- `lvCat` of an empty field list is empty. -/
@[simp, scoped grind =] theorem lvCat_nil : lvCat [] = [] := rfl

/-- `lvCat` prepends `prependLen x` to `lvCat xs`. -/
@[simp, scoped grind =] theorem lvCat_cons (x : List Byte) (xs : List (List Byte)) :
    lvCat (x :: xs) = prependLen x ++ lvCat xs := rfl

/-- `lvCat` distributes over list concatenation. -/
@[simp, scoped grind =] theorem lvCat_append (xs ys : List (List Byte)) :
    lvCat (xs ++ ys) = lvCat xs ++ lvCat ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [lvCat_cons, ih, List.append_assoc]

/-- Prefix-free injectivity of `lvCat` on field lists of equal arity: equal appended byte streams
determine both the field list and the trailing suffix. -/
theorem lvCat_append_inj {xs ys : List (List Byte)} {r₁ r₂ : List Byte}
    (hlen : xs.length = ys.length) (h : lvCat xs ++ r₁ = lvCat ys ++ r₂) :
    xs = ys ∧ r₁ = r₂ := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, h⟩
    | cons _ _ => cases hlen
  | cons x xs ih =>
    cases ys with
    | nil => cases hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [lvCat_cons, List.append_assoc] at h
      obtain ⟨rfl, hrest⟩ := prependLen_append_inj h
      obtain ⟨rfl, rfl⟩ := ih hlen hrest
      exact ⟨rfl, rfl⟩

/-- `lvCat` is unconditionally injective on lists of byte strings (no equal-arity hypothesis is
needed because every `prependLen` field is non-empty and prefix-free). -/
theorem lvCat_injective : Function.Injective lvCat := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [lvCat_nil, lvCat_cons] at h
      exact absurd (List.append_eq_nil_iff.mp h.symm).1 (prependLen_ne_nil y)
  | cons x xs ih =>
    cases ys with
    | nil =>
      simp only [lvCat_cons, lvCat_nil] at h
      exact absurd (List.append_eq_nil_iff.mp h).1 (prependLen_ne_nil x)
    | cons y ys =>
      simp only [lvCat_cons] at h
      obtain ⟨rfl, hrest⟩ := prependLen_append_inj h
      exact congrArg (x :: ·) (ih hrest)

/-- Two-field prefix-free injectivity corollary for `lvCat [a, b] ++ rest`. -/
theorem lvCat_pair_append_inj {a₁ b₁ a₂ b₂ r₁ r₂ : List Byte}
    (h : lvCat [a₁, b₁] ++ r₁ = lvCat [a₂, b₂] ++ r₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = r₂ := by
  obtain ⟨hlist, hr⟩ := lvCat_append_inj (by rfl) h
  simp only [List.cons.injEq, and_true] at hlist
  exact ⟨hlist.1, hlist.2, hr⟩

/-- Three-field prefix-free injectivity corollary for `lvCat [a, b, c] ++ rest`. -/
theorem lvCat_triple_append_inj {a₁ b₁ c₁ a₂ b₂ c₂ r₁ r₂ : List Byte}
    (h : lvCat [a₁, b₁, c₁] ++ r₁ = lvCat [a₂, b₂, c₂] ++ r₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ r₁ = r₂ := by
  obtain ⟨hlist, hr⟩ := lvCat_append_inj (by rfl) h
  simp only [List.cons.injEq, and_true] at hlist
  exact ⟨hlist.1, hlist.2.1, hlist.2.2, hr⟩

/-! ### Lexicographic byte-string ordering and ordered concatenation (`oCat`) -/

/-- `lexiographically_larger(a, b)` (`draft-irtf-cfrg-cpace`, Appendix A.3.1): returns `true` iff
`a` is strictly lexicographically greater than `b` (comparing byte-by-byte at the first differing
position, and by length if one is a prefix of the other). -/
@[expose] def lexGreater : List Byte → List Byte → Bool
  | [], [] => false
  | _ :: _, [] => true
  | [], _ :: _ => false
  | a :: as, b :: bs =>
    if a > b then true
    else if a < b then false
    else lexGreater as bs

/-- `lexGreater` is irreflexive. -/
@[simp, scoped grind =] theorem lexGreater_irrefl (a : List Byte) : lexGreater a a = false := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [lexGreater, ih]

/-- `lexGreater` is asymmetric: if `a` is strictly larger than `b`, then `b` is not larger than
`a`. -/
theorem lexGreater_asymm {a b : List Byte} (h : lexGreater a b = true) :
    lexGreater b a = false := by
  induction a generalizing b with
  | nil => cases b <;> cases h
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys =>
      simp only [lexGreater] at h ⊢
      by_cases hgt : x > y
      · have hlt : y < x := hgt
        have hngt : ¬ y > x := not_lt_of_gt hgt
        simp [hngt, hlt]
      · by_cases hlt : x < y
        · simp [hgt, hlt] at h
        · have hxy : x = y := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
          subst hxy
          simp only [gt_iff_lt, lt_self_iff_false, ↓reduceIte] at h ⊢
          exact ih h

/-- `lexGreater` is transitive. -/
theorem lexGreater_trans {a b c : List Byte}
    (hab : lexGreater a b = true) (hbc : lexGreater b c = true) :
    lexGreater a c = true := by
  induction a generalizing b c with
  | nil => cases b <;> cases hab
  | cons x xs ih =>
    cases b with
    | nil => cases c <;> cases hbc
    | cons y ys =>
      cases c with
      | nil => rfl
      | cons z zs =>
        simp only [lexGreater] at hab hbc ⊢
        rcases lt_trichotomy y x with hyx | rfl | hxy
        · rcases lt_trichotomy z y with hzy | rfl | hyz
          · have hzx : z < x := lt_trans hzy hyx
            simp [hzx]
          · simp [hyx]
          · simp [not_lt_of_gt hyz, hyz] at hbc
        · rcases lt_trichotomy z y with hzy | rfl | hyz
          · simp [hzy]
          · simp only [gt_iff_lt, lt_self_iff_false, ↓reduceIte] at hab hbc ⊢
            exact ih hab hbc
          · simp [not_lt_of_gt hyz, hyz] at hbc
        · simp [not_lt_of_gt hxy, hxy] at hab

/-- Trichotomy for `lexGreater`: for any two byte strings `a` and `b`, either `a > b`, `a = b`, or
`b > a`. -/
theorem lexGreater_or_eq_or_symm (a b : List Byte) :
    lexGreater a b = true ∨ a = b ∨ lexGreater b a = true := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .inr (.inl rfl)
    | cons _ _ => exact .inr (.inr rfl)
  | cons x xs ih =>
    cases b with
    | nil => exact .inl rfl
    | cons y ys =>
      rcases lt_trichotomy y x with hyx | rfl | hxy
      · exact .inl (by simp [lexGreater, hyx])
      · rcases ih ys with h | rfl | h
        · exact .inl (by simp [lexGreater, h])
        · exact .inr (.inl rfl)
        · exact .inr (.inr (by simp [lexGreater, h]))
      · exact .inr (.inr (by simp [lexGreater, hxy]))

/-- `o_cat(a, b)` (`draft-irtf-cfrg-cpace`, Section 6.3 and Appendix A.3.2): prepends `b"oc"` and
concatenates the lexicographically larger byte string before the smaller one. -/
@[expose] def oCat (a b : List Byte) : List Byte :=
  if lexGreater a b then
    asciiBytes "oc" ++ a ++ b
  else
    asciiBytes "oc" ++ b ++ a

/-- `oCat` is unconditionally commutative for all byte strings, enabling role-free symmetric CPace
transcripts. -/
theorem oCat_comm (a b : List Byte) : oCat a b = oCat b a := by
  rcases lexGreater_or_eq_or_symm a b with hab | rfl | hba
  · simp [oCat, hab, lexGreater_asymm hab]
  · rfl
  · simp [oCat, hba, lexGreater_asymm hba]

/-- On any prefix-free encoding family `f`, `oCat (f a) (f b)` uniquely determines the unordered
pair `{a, b}`. -/
theorem oCat_eq_iff_of_append_inj {α : Type*} {f : α → List Byte}
    (hf : ∀ {x y : α} {r₁ r₂ : List Byte}, f x ++ r₁ = f y ++ r₂ → x = y ∧ r₁ = r₂)
    {a b c d : α} :
    oCat (f a) (f b) = oCat (f c) (f d) ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have hf_inj : ∀ {x y : α}, f x = f y → x = y := fun hxy =>
      (hf (r₁ := []) (r₂ := []) (by simpa only [List.append_nil] using hxy)).1
    simp only [oCat] at h
    split at h <;> split at h <;>
      simp only [List.append_assoc] at h <;>
      have hbody := List.append_cancel_left h <;>
      obtain ⟨h1, h2⟩ := hf hbody
    · exact .inl ⟨h1, hf_inj h2⟩
    · exact .inr ⟨h1, hf_inj h2⟩
    · exact .inr ⟨hf_inj h2, h1⟩
    · exact .inl ⟨hf_inj h2, h1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact oCat_comm (f a) (f b)

/-! ### Protocol transcripts, generator string, and ISK hash input -/

/-- `transcript_ir(Ya, ADa, Yb, ADb)` (`draft-irtf-cfrg-cpace`, Section 6.3 and Appendix A.3.4):
`lv_cat(Ya, ADa) || lv_cat(Yb, ADb)` for initiator–responder mode. -/
@[expose] def transcriptIR (ya ada yb adb : List Byte) : List Byte :=
  lvCat [ya, ada] ++ lvCat [yb, adb]

/-- `transcript_oc(Ya, ADa, Yb, ADb)` (`draft-irtf-cfrg-cpace`, Section 6.3 and Appendix A.3.6):
`o_cat(lv_cat(Ya, ADa), lv_cat(Yb, ADb))` for symmetric role-free mode. -/
@[expose] def transcriptOC (ya ada yb adb : List Byte) : List Byte :=
  oCat (lvCat [ya, ada]) (lvCat [yb, adb])

/-- `transcriptIR` is jointly injective in all four components `(Ya, ADa, Yb, ADb)`. -/
theorem transcriptIR_injective {ya₁ ada₁ yb₁ adb₁ ya₂ ada₂ yb₂ adb₂ : List Byte}
    (h : transcriptIR ya₁ ada₁ yb₁ adb₁ = transcriptIR ya₂ ada₂ yb₂ adb₂) :
    ya₁ = ya₂ ∧ ada₁ = ada₂ ∧ yb₁ = yb₂ ∧ adb₁ = adb₂ := by
  obtain ⟨hya, hada, hrest⟩ := lvCat_pair_append_inj h
  obtain ⟨hyb, hadb, _⟩ := lvCat_pair_append_inj (r₁ := []) (r₂ := [])
    (by simpa only [List.append_nil] using hrest)
  exact ⟨hya, hada, hyb, hadb⟩

/-- `transcriptOC` is symmetric in the two parties' `(Y, AD)` message pairs. -/
theorem transcriptOC_comm (ya ada yb adb : List Byte) :
    transcriptOC ya ada yb adb = transcriptOC yb adb ya ada :=
  oCat_comm (lvCat [ya, ada]) (lvCat [yb, adb])

/-- `transcriptOC` uniquely determines the unordered pair `{(Ya, ADa), (Yb, ADb)}`. -/
theorem transcriptOC_eq_iff {ya₁ ada₁ yb₁ adb₁ ya₂ ada₂ yb₂ adb₂ : List Byte} :
    transcriptOC ya₁ ada₁ yb₁ adb₁ = transcriptOC ya₂ ada₂ yb₂ adb₂ ↔
      (ya₁ = ya₂ ∧ ada₁ = ada₂ ∧ yb₁ = yb₂ ∧ adb₁ = adb₂) ∨
        (ya₁ = yb₂ ∧ ada₁ = adb₂ ∧ yb₁ = ya₂ ∧ adb₁ = ada₂) := by
  let f : List Byte × List Byte → List Byte := fun p => lvCat [p.1, p.2]
  have hf : ∀ {x y : List Byte × List Byte} {r₁ r₂ : List Byte},
      f x ++ r₁ = f y ++ r₂ → x = y ∧ r₁ = r₂ := by
    intro x y r₁ r₂ h
    obtain ⟨h1, h2, hr⟩ := lvCat_pair_append_inj h
    exact ⟨Prod.ext h1 h2, hr⟩
  have hiff := oCat_eq_iff_of_append_inj hf (a := (ya₁, ada₁)) (b := (yb₁, adb₁))
    (c := (ya₂, ada₂)) (d := (yb₂, adb₂))
  simpa only [transcriptOC, f, Prod.mk.injEq, and_assoc] using hiff

/-- Zero-padding length `len_zpad` for `generator_string` (`draft-irtf-cfrg-cpace`, Section 8.1
and Appendix A.2): `max(0, s_in_bytes - 1 - len(prepend_len(PRS)) - len(prepend_len(DSI)))`. -/
@[expose] def zpadLen (dsi prs : List Byte) (sInBytes : ℕ) : ℕ :=
  sInBytes - 1 - (prependLen prs).length - (prependLen dsi).length

/-- `generator_string(DSI, PRS, CI, sid, s_in_bytes)` (`draft-irtf-cfrg-cpace`, Section 8.1 and
Appendix A.2): `lv_cat(DSI, PRS, zero_bytes(len_zpad), CI, sid)`. -/
@[expose] def generatorString (dsi prs ci sid : List Byte) (sInBytes : ℕ) : List Byte :=
  lvCat [dsi, prs, zeroBytes (zpadLen dsi prs sInBytes), ci, sid]

/-- First-block padding lower bound (`draft-irtf-cfrg-cpace`, Section 8.1): the prefix
`lv_cat(DSI, PRS, zero_bytes(len_zpad))` unconditionally has length at least `s_in_bytes`, so
`CI` and `sid` never enter the first hash compression block containing `PRS`. -/
theorem generatorString_prefix_length_ge (dsi prs : List Byte) (sInBytes : ℕ) :
    sInBytes ≤ (lvCat [dsi, prs, zeroBytes (zpadLen dsi prs sInBytes)]).length := by
  have hpos := leb128Encode_length_pos (zpadLen dsi prs sInBytes)
  simp only [lvCat_cons, lvCat_nil, List.append_nil, List.length_append, prependLen_length,
    List.length_replicate, zpadLen] at hpos ⊢
  omega

/-- Exact first-block fill (`draft-irtf-cfrg-cpace`, Section 8.1): whenever `DSI` and `PRS` fit
inside the first block and `len_zpad < 128` (a single LEB128 length byte, covering all standard
`SHA-256`/`SHA-512` and short-`PRS` `SHAKE-256` cipher suites), the padded prefix has length
exactly `s_in_bytes`. -/
theorem generatorString_prefix_length_eq {dsi prs : List Byte} {sInBytes : ℕ}
    (hfit : (prependLen dsi).length + (prependLen prs).length + 1 ≤ sInBytes)
    (hz : zpadLen dsi prs sInBytes < 128) :
    (lvCat [dsi, prs, zeroBytes (zpadLen dsi prs sInBytes)]).length = sInBytes := by
  have h1 : (leb128Encode (zpadLen dsi prs sInBytes)).length = 1 := leb128Encode_length_of_lt hz
  simp only [lvCat_cons, lvCat_nil, List.append_nil, List.length_append, prependLen_length,
    List.length_replicate, h1]
  simp only [zpadLen, prependLen_length] at hfit ⊢
  omega

/-- Constant total `generatorString` length in the first-block regime (`draft-irtf-cfrg-cpace`,
Section 8.1): for short `PRS`, `(generatorString dsi prs ci sid sInBytes).length` depends only on
`sInBytes`, `ci`, and `sid`, making the hashed byte count independent of `prs.length`. -/
theorem generatorString_length_eq {dsi prs ci sid : List Byte} {sInBytes : ℕ}
    (hfit : (prependLen dsi).length + (prependLen prs).length + 1 ≤ sInBytes)
    (hz : zpadLen dsi prs sInBytes < 128) :
    (generatorString dsi prs ci sid sInBytes).length =
      sInBytes + (prependLen ci).length + (prependLen sid).length := by
  have hpre := generatorString_prefix_length_eq hfit hz
  have hsplit : generatorString dsi prs ci sid sInBytes =
      lvCat [dsi, prs, zeroBytes (zpadLen dsi prs sInBytes)] ++ lvCat [ci, sid] := by
    simp [generatorString, lvCat_cons, List.append_assoc]
  rw [hsplit, List.length_append, hpre]
  simp [lvCat_cons, Nat.add_assoc]

/-- `generatorString` is jointly injective in `(DSI, PRS, CI, sid)` (even across distinct block
sizes `s₁, s₂`). -/
theorem generatorString_injective {dsi₁ dsi₂ prs₁ prs₂ ci₁ ci₂ sid₁ sid₂ : List Byte} {s₁ s₂ : ℕ}
    (h : generatorString dsi₁ prs₁ ci₁ sid₁ s₁ = generatorString dsi₂ prs₂ ci₂ sid₂ s₂) :
    dsi₁ = dsi₂ ∧ prs₁ = prs₂ ∧ ci₁ = ci₂ ∧ sid₁ = sid₂ := by
  have hlist := lvCat_injective h
  simp only [List.cons.injEq, and_true] at hlist
  obtain ⟨hdsi, hprs, _, hci, hsid⟩ := hlist
  exact ⟨hdsi, hprs, hci, hsid⟩

/-- Hash preimage for CPace's intermediate session key `ISK` (`draft-irtf-cfrg-cpace`,
Section 7.2): `lv_cat(DSI || b"_ISK", sid, K) || transcript`. -/
@[expose] def iskInput (dsi sid sharedKey transcript : List Byte) : List Byte :=
  lvCat [dsi ++ asciiBytes "_ISK", sid, sharedKey] ++ transcript

/-- `iskInput` is jointly injective in `(DSI, sid, K, transcript)`. -/
theorem iskInput_injective {dsi₁ dsi₂ sid₁ sid₂ k₁ k₂ tr₁ tr₂ : List Byte}
    (h : iskInput dsi₁ sid₁ k₁ tr₁ = iskInput dsi₂ sid₂ k₂ tr₂) :
    dsi₁ = dsi₂ ∧ sid₁ = sid₂ ∧ k₁ = k₂ ∧ tr₁ = tr₂ := by
  obtain ⟨hdsi, hsid, hk, htr⟩ := lvCat_triple_append_inj h
  exact ⟨List.append_cancel_right hdsi, hsid, hk, htr⟩

/-! ### Appendix A and B.1 specification test vectors -/

-- Appendix A.1.2: `prepend_len` test vectors (`""`, `"1234"`, `0..126`, `0..127`).
private example : prependLen [] = [0x00] := rfl

private example : prependLen (asciiBytes "1234") = [0x04, 0x31, 0x32, 0x33, 0x34] := rfl

private example :
    let range127 : List Byte := (List.range 127).map fun i => ⟨i % 256, Nat.mod_lt _ (by decide)⟩
    prependLen range127 = 0x7f :: range127 ∧ (prependLen range127).length = 128 := by
  intro range127
  have hlen : range127.length = 127 := by simp [range127]
  simp [prependLen, hlen]

private example :
    let range128 : List Byte := (List.range 128).map fun i => ⟨i % 256, Nat.mod_lt _ (by decide)⟩
    prependLen range128 = 0x80 :: 0x01 :: range128 ∧ (prependLen range128).length = 130 := by
  intro range128
  have hlen : range128.length = 128 := by simp [range128]
  have henc : leb128Encode 128 = [0x80, 0x01] := rfl
  simp [prependLen, hlen, henc]

-- Canonical LEB128 decoder rejects overlong zero-padded continuations.
private example : leb128Decode [0x80, 0x00] = none ∧ leb128Decode [0x80] = none := by
  decide

-- Appendix A.1.4: `lv_cat(b"1234", b"5", b"", b"678")`.
private example :
    lvCat [asciiBytes "1234", asciiBytes "5", [], asciiBytes "678"] =
      [0x04, 0x31, 0x32, 0x33, 0x34, 0x01, 0x35, 0x00, 0x03, 0x36, 0x37, 0x38] := rfl

-- Appendix A.3.3: all six `lexiographically_larger` test vectors and both `o_cat` test vectors.
private example :
    lexGreater [0x00] [0x00, 0x00] = false ∧
    lexGreater [0x01] [0x00, 0x00] = true ∧
    lexGreater [0x00, 0x00] [0x00] = true ∧
    lexGreater [0x00, 0x00] [0x01] = false ∧
    lexGreater [0x00, 0x01] [0x01] = false ∧
    lexGreater (asciiBytes "ABCD") (asciiBytes "BCD") = false := by
  decide

private example :
    oCat (asciiBytes "ABCD") (asciiBytes "BCD") =
      [0x6f, 0x63, 0x42, 0x43, 0x44, 0x41, 0x42, 0x43, 0x44] ∧
    oCat (asciiBytes "BCD") (asciiBytes "ABCDE") =
      [0x6f, 0x63, 0x42, 0x43, 0x44, 0x41, 0x42, 0x43, 0x44, 0x45] := by
  decide

-- Appendix A.3.5 and A.3.7: `transcript_ir` and `transcript_oc` test vectors.
private example :
    transcriptIR (asciiBytes "123") (asciiBytes "PartyA") (asciiBytes "234") (asciiBytes "PartyB") =
      [0x03, 0x31, 0x32, 0x33, 0x06, 0x50, 0x61, 0x72, 0x74, 0x79, 0x41,
       0x03, 0x32, 0x33, 0x34, 0x06, 0x50, 0x61, 0x72, 0x74, 0x79, 0x42] ∧
    transcriptIR (asciiBytes "3456") (asciiBytes "PartyA")
        (asciiBytes "2345") (asciiBytes "PartyB") =
      [0x04, 0x33, 0x34, 0x35, 0x36, 0x06, 0x50, 0x61, 0x72, 0x74, 0x79, 0x41,
       0x04, 0x32, 0x33, 0x34, 0x35, 0x06, 0x50, 0x61, 0x72, 0x74, 0x79, 0x42] := by
  decide

private example :
    transcriptOC (asciiBytes "123") (asciiBytes "PartyA") (asciiBytes "234") (asciiBytes "PartyB") =
      [0x6f, 0x63,
       0x03, 0x32, 0x33, 0x34, 0x06, 0x50, 0x61, 0x72, 0x74, 0x79, 0x42,
       0x03, 0x31, 0x32, 0x33, 0x06, 0x50, 0x61, 0x72, 0x74, 0x79, 0x41] ∧
    transcriptOC (asciiBytes "3456") (asciiBytes "PartyA")
        (asciiBytes "2345") (asciiBytes "PartyB") =
      [0x6f, 0x63,
       0x04, 0x33, 0x34, 0x35, 0x36, 0x06, 0x50, 0x61, 0x72, 0x74, 0x79, 0x41,
       0x04, 0x32, 0x33, 0x34, 0x35, 0x06, 0x50, 0x61, 0x72, 0x74, 0x79, 0x42] := by
  decide

-- Appendix B.1.1: X25519 + SHA-512 `generator_string` test vector (`ZPAD` length 109, total 170).
private example :
    let dsi := asciiBytes "CPace255"
    let prs := asciiBytes "Password"
    let ci := [0x0b] ++ asciiBytes "A_initiator" ++ [0x0b] ++ asciiBytes "B_responder"
    let sid : List Byte :=
      [0x7e, 0x4b, 0x47, 0x91, 0xd6, 0xa8, 0xef, 0x01,
       0x9b, 0x93, 0x6c, 0x79, 0xfb, 0x7f, 0x2c, 0x57]
    zpadLen dsi prs 128 = 109 ∧
    (generatorString dsi prs ci sid 128).length = 170 ∧
    generatorString dsi prs ci sid 128 =
      [0x08] ++ dsi ++ [0x08] ++ prs ++ [0x6d] ++ zeroBytes 109 ++
        [0x18] ++ ci ++ [0x10] ++ sid := by
  intro dsi prs ci sid
  have hz : zpadLen dsi prs 128 = 109 := by decide
  have hdsi : dsi.length = 8 := rfl
  have hprs : prs.length = 8 := rfl
  have hci : ci.length = 24 := rfl
  have hsid : sid.length = 16 := rfl
  refine ⟨hz, ?_, ?_⟩
  · simp [generatorString, hz, lvCat_cons, prependLen_length, hdsi, hprs, hci, hsid]
  · simp [generatorString, hz, lvCat_cons, prependLen, hdsi, hprs, hci, hsid, List.append_assoc]

-- Appendices B.1.5 and B.1.6: X25519 + SHA-512 `ISK` hash preimage (IR len 137, OC len 139).
private example :
    let dsi := asciiBytes "CPace255"
    let sid : List Byte :=
      [0x7e, 0x4b, 0x47, 0x91, 0xd6, 0xa8, 0xef, 0x01,
       0x9b, 0x93, 0x6c, 0x79, 0xfb, 0x7f, 0x2c, 0x57]
    let k : List Byte :=
      [0x5b, 0x06, 0x7e, 0xff, 0xbd, 0xc0, 0xb2, 0xa0,
       0xe1, 0xd9, 0x07, 0xb2, 0x1e, 0xbb, 0x25, 0xcf,
       0xed, 0xb9, 0x6a, 0x85, 0x21, 0x79, 0xa8, 0x47,
       0xc3, 0x7e, 0x43, 0xee, 0x71, 0x32, 0x2c, 0x6b]
    let ya : List Byte :=
      [0x1d, 0x13, 0xc8, 0x92, 0x78, 0xcd, 0xad, 0xd8,
       0x26, 0xf6, 0xd8, 0xd7, 0xf8, 0x87, 0x70, 0x14,
       0x30, 0xf8, 0x38, 0x0d, 0xdc, 0x17, 0x61, 0x1c,
       0xdd, 0x6d, 0xc9, 0x89, 0xce, 0x0c, 0x9f, 0x32]
    let yb : List Byte :=
      [0x24, 0x8c, 0xcc, 0xf6, 0xd5, 0xcd, 0xc3, 0x64,
       0x6f, 0x0a, 0xd5, 0x93, 0xf9, 0xe6, 0xce, 0xf4,
       0xe6, 0x9d, 0x49, 0x45, 0xf8, 0x37, 0x2e, 0x62,
       0x35, 0x12, 0xec, 0xea, 0x32, 0x18, 0x56, 0x23]
    let ada := asciiBytes "ADa"
    let adb := asciiBytes "ADb"
    let trIR := transcriptIR ya ada yb adb
    let trOC := transcriptOC ya ada yb adb
    (iskInput dsi sid k trIR).length = 137 ∧
    iskInput dsi sid k trIR =
      [0x0c] ++ asciiBytes "CPace255_ISK" ++ [0x10] ++ sid ++ [0x20] ++ k ++
        [0x20] ++ ya ++ [0x03] ++ ada ++ [0x20] ++ yb ++ [0x03] ++ adb ∧
    (iskInput dsi sid k trOC).length = 139 ∧
    iskInput dsi sid k trOC =
      [0x0c] ++ asciiBytes "CPace255_ISK" ++ [0x10] ++ sid ++ [0x20] ++ k ++
        [0x6f, 0x63, 0x20] ++ yb ++ [0x03] ++ adb ++ [0x20] ++ ya ++ [0x03] ++ ada := by
  intro dsi sid k ya yb ada adb trIR trOC
  have hdsi : (dsi ++ asciiBytes "_ISK").length = 12 := rfl
  have hsid : sid.length = 16 := rfl
  have hk : k.length = 32 := rfl
  have hya : ya.length = 32 := rfl
  have hyb : yb.length = 32 := rfl
  have hada : ada.length = 3 := rfl
  have hadb : adb.length = 3 := rfl
  have hlex : lexGreater (lvCat [ya, ada]) (lvCat [yb, adb]) = false := by
    have ha : lvCat [ya, ada] = [0x20] ++ ya ++ [0x03] ++ ada := by
      simp [lvCat_cons, prependLen, hya, hada, List.append_assoc]
    have hb : lvCat [yb, adb] = [0x20] ++ yb ++ [0x03] ++ adb := by
      simp [lvCat_cons, prependLen, hyb, hadb, List.append_assoc]
    rw [ha, hb]
    simp [ya, yb, lexGreater]
  have htrIR : trIR = [0x20] ++ ya ++ [0x03] ++ ada ++ [0x20] ++ yb ++ [0x03] ++ adb := by
    simp [trIR, transcriptIR, lvCat_cons, prependLen, hya, hada, hyb, hadb, List.append_assoc]
  have htrOC : trOC =
      [0x6f, 0x63, 0x20] ++ yb ++ [0x03] ++ adb ++ [0x20] ++ ya ++ [0x03] ++ ada := by
    dsimp only [trOC, transcriptOC, oCat]
    rw [hlex]
    simp [lvCat_cons, prependLen, hya, hada, hyb, hadb, asciiBytes, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [iskInput, htrIR, lvCat_cons, prependLen_length, hdsi, hsid, hk, hya, hada, hyb, hadb]
  · simp [iskInput, htrIR, lvCat_cons, prependLen, hsid, hk, dsi, asciiBytes, List.append_assoc]
  · simp [iskInput, htrOC, lvCat_cons, prependLen_length, hdsi, hsid, hk, hya, hada, hyb, hadb]
  · simp [iskInput, htrOC, lvCat_cons, prependLen, hsid, hk, dsi, asciiBytes, List.append_assoc]

end Cslib.Crypto.Protocols.PAKE.CPace
