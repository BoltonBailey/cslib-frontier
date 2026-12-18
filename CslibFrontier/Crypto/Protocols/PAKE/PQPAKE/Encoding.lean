/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.OPRF.RFC9497.WireFormat

/-!
# PQ-PAKE Byte-Level Wire Encodings, XOR Utilities, and Parameter Sets

This module formalizes the byte-level framing, public-context serialization, XOR operation,
message wire codecs, and recommended message-size parameter sets of the CFRG PQ-PAKE draft
(`chris-wood/draft-pqpake`, `draft-vos-cfrg-pqpake.md`, commit `b07674277361`) over
`List Cslib.Crypto.Byte`.

General 2-byte big-endian length-prefixed framing (`lv_encode`) and streaming decoding directly
reuse `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.{lenPrefixed, parseLenPrefixed}` (built on
`Cslib.Crypto.{i2osp, os2ip}` in `CslibFrontier.Crypto.Primitives.ByteString.BigEndian`), while
publicly re-exporting `Cslib.Crypto.Protocols.OPRF.RFC9497.Wire.{frameFields, asciiBytes}` for
downstream protocol specs. This module extends them:

1. **Optional-input and whole-string `lv` helpers (§3.1):** `lvEncodeOpt` mapping `none` to
   `lenPrefixed [] = some [0x00, 0x00]` and `lvDecodeExact` requiring the entire byte string to
   match its 2-byte big-endian length prefix with no trailing bytes.
2. **Public context encoding (§5, Appendix C.1):** `PublicContext`, `encodePublicContext`, and
   `decodePublicContext`, enforcing the `≤ 65535`-byte limit on every input and on the combined
   output so `public_context` always fits under `lv_encode`.
3. **Byte-wise XOR (§3.1):** `xorByte` and `xorBytes` with length, commutativity, associativity,
   self-cancellation, and right/left inversion lemmas used by OQUAKE's 2-round Feistel network
   and password confirmation's one-time pad.
4. **Protocol and registration wire codecs (Appendix C.2–C.6):** fixed-length prefix splitting
   (`splitFixed`) and exact encoders/parsers for `OquakeInitMsg`, `OquakeRespMsg`,
   `PCChallengeMsg`, `OquakePlusRespMsg`, `CPaceOquakeRespMsg`, and `RegistrationMsg`, with exact
   output-length, two-way round-trip characterization (`decode*_eq_some_iff`), and injectivity.
5. **Parameter sets and Appendix D.1 message sizes (§4.2.1, §9.1, §9.5, Appendix D.1):**
   `MLBUASkemParams` (`mlBuaSkem768`, `mlBuaSkem1024`) and `CPaceOquakePlusSizes` for the three
   recommended `CPaceOQUAKE+` configurations, with inline checks matching all 15 entries of the
   Appendix D.1 message-size table.

## Main definitions

* `Cslib.Crypto.Protocols.PAKE.PQPAKE.lvEncodeOpt`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.lvDecodeExact`: optional-input `lv_encode` and exact
  whole-string `lv_decode`.
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.PublicContext`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.encodePublicContext`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.decodePublicContext`: public session context serialization.
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.xorByte`, `Cslib.Crypto.Protocols.PAKE.PQPAKE.xorBytes`:
  byte-wise XOR over `Cslib.Crypto.Byte` and `List Cslib.Crypto.Byte`.
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.splitFixed`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.OquakeInitMsg`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.OquakeRespMsg`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.PCChallengeMsg`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.OquakePlusRespMsg`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.CPaceOquakeRespMsg`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.RegistrationMsg`: wire message records and codecs.
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.MLBUASkemParams`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.CPaceOquakePlusSizes`: concrete `ML-BUA-sKEM` and
  `CPaceOQUAKE+` parameter records.

## Main results

* `Cslib.Crypto.Protocols.PAKE.PQPAKE.lvDecodeExact_eq_some_iff`: exact equivalence between
  whole-string `lvDecodeExact` and `lenPrefixed`.
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.encodePublicContext_isSome_iff`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.decodePublicContext_eq_some_iff`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.encodePublicContext_injective`: definedness, round trip,
  and injectivity of `encodePublicContext`.
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.xorBytes_assoc`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.xorBytes_self`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.xorBytes_cancel_right`: algebraic laws for `xorBytes`.
* `Cslib.Crypto.Protocols.PAKE.PQPAKE.decodeOquakeInit_eq_some_iff`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.decodeOquakeResp_eq_some_iff`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.decodePCChallenge_eq_some_iff`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.decodeOquakePlusResp_eq_some_iff`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.decodeCPaceOquakeResp_eq_some_iff`,
  `Cslib.Crypto.Protocols.PAKE.PQPAKE.decodeRegistration_eq_some_iff` and their companion
  `decode*_encode*`, `encode*_length`, and `encode*_injective` theorems.

## References

* J. Vos, S. Jarecki, and C. A. Wood, *Hybrid Post-Quantum Password Authenticated Key Exchange*,
  IRTF CFRG draft `draft-vos-cfrg-pqpake.md` (`chris-wood/draft-pqpake`, commit
  `b07674277361f96b5be278a5f7de30f053f5d5e4`), Section 3.1 ("Notation and Terminology"),
  Section 4.2.1 ("ML-BUA-sKEM"), Section 5 ("Overview"), Section 9 ("Configurations"),
  Appendix C ("Message Encodings"), and Appendix D.1 ("Message Sizes").
-/

public section

namespace Cslib.Crypto.Protocols.PAKE.PQPAKE

open Cslib.Crypto
open Cslib.Crypto.Protocols.OPRF.RFC9497.Wire

/-! ### Optional-input and whole-string `lv` framing (§3.1) -/

/-- Encode an optional byte string with a 2-byte big-endian length prefix (`lv_encode` on
optional inputs in §3.1 of `draft-vos-cfrg-pqpake.md`), mapping `none` to `lenPrefixed []`
(`some [0x00, 0x00]`) and returning `none` when `65536 ≤ (obs.getD []).length`. -/
@[expose] def lvEncodeOpt (obs : Option (List Byte)) : Option (List Byte) :=
  lenPrefixed (obs.getD [])

/-- Encoding an absent optional input yields the 2-byte zero length prefix `[0x00, 0x00]`. -/
@[simp, scoped grind =] theorem lvEncodeOpt_none :
    lvEncodeOpt none = some [0x00, 0x00] := rfl

/-- Encoding `some bs` agrees with `lenPrefixed bs`. -/
@[simp, scoped grind =] theorem lvEncodeOpt_some (bs : List Byte) :
    lvEncodeOpt (some bs) = lenPrefixed bs := rfl

/-- `lvEncodeOpt obs` fails if and only if `65536 ≤ (obs.getD []).length`. -/
@[simp, scoped grind =] theorem lvEncodeOpt_eq_none_iff {obs : Option (List Byte)} :
    lvEncodeOpt obs = none ↔ 65536 ≤ (obs.getD []).length :=
  lenPrefixed_eq_none_iff

/-- `lvEncodeOpt obs` succeeds if and only if `(obs.getD []).length < 65536`. -/
@[simp, scoped grind =] theorem lvEncodeOpt_isSome_iff {obs : Option (List Byte)} :
    (lvEncodeOpt obs).isSome ↔ (obs.getD []).length < 65536 :=
  lenPrefixed_isSome_iff

/-- Every successful `lvEncodeOpt obs` has exact length `2 + (obs.getD []).length`. -/
theorem lvEncodeOpt_length {obs : Option (List Byte)} {framed : List Byte}
    (h : lvEncodeOpt obs = some framed) :
    framed.length = 2 + (obs.getD []).length :=
  lenPrefixed_length h

/-- Whole-string `lv_decode` (§3.1 of `draft-vos-cfrg-pqpake.md`): decodes a 2-byte big-endian
length-prefixed byte string and fails unless the declared length matches the remaining bytes
exactly (rejecting both truncated inputs and trailing bytes). -/
@[expose] def lvDecodeExact (stream : List Byte) : Option (List Byte) :=
  match parseLenPrefixed stream with
  | some (payload, []) => some payload
  | _ => none

/-- Exact characterization of `lvDecodeExact`: a byte list decodes to `payload` if and only if it is
the exact output of `lenPrefixed payload`. -/
theorem lvDecodeExact_eq_some_iff {stream payload : List Byte} :
    lvDecodeExact stream = some payload ↔ lenPrefixed payload = some stream := by
  constructor
  · intro h
    simp only [lvDecodeExact] at h
    cases hp : parseLenPrefixed stream with
    | none => simp [hp] at h
    | some pair =>
      rcases pair with ⟨p, rest⟩
      cases rest with
      | nil =>
        simp only [hp, Option.some.injEq] at h
        subst h
        obtain ⟨framed, hframed, hstream⟩ := parseLenPrefixed_eq_some_iff.mp hp
        rw [List.append_nil] at hstream
        rwa [hstream]
      | cons _ _ => simp [hp] at h
  · intro h
    have hp : parseLenPrefixed stream = some (payload, []) := by
      simpa only [List.append_nil] using parseLenPrefixed_append h []
    simp only [lvDecodeExact, hp]

/-! ### Public context encoding (§5, Appendix C.1) -/

/-- Public session context bound into key derivation and transcript hashing (§5 and Appendix C.1 of
`draft-vos-cfrg-pqpake.md`). Per §3.1, an omitted optional field (`None`) is equivalent to the
empty byte string `[]` and encodes as `[0x00, 0x00]`. -/
structure PublicContext where
  /-- Optional session identifier `sid` (`[]` when absent). -/
  sid : List Byte := []
  /-- Optional client identifier `U` (`[]` when absent). -/
  clientID : List Byte := []
  /-- Optional server identifier `S` (`[]` when absent). -/
  serverID : List Byte := []
  /-- Optional extra public session data `extra` (`[]` when absent). -/
  extra : List Byte := []
  deriving DecidableEq, Repr

/-- `EncodePublicContext(sid, U, S, extra)` (Appendix C.1 of `draft-vos-cfrg-pqpake.md`):
concatenates the 2-byte length-prefixed encodings of all four fields and fails if any input or the
resulting byte string exceeds `65535` bytes. -/
@[expose] def encodePublicContext (ctx : PublicContext) : Option (List Byte) := do
  let f₁ ← lenPrefixed ctx.sid
  let f₂ ← lenPrefixed ctx.clientID
  let f₃ ← lenPrefixed ctx.serverID
  let f₄ ← lenPrefixed ctx.extra
  let out := f₁ ++ f₂ ++ f₃ ++ f₄
  if out.length < 65536 then some out else none

/-- Parse an encoded public context produced by `encodePublicContext`, rejecting inputs longer than
`65535` bytes, truncated fields, or trailing bytes. -/
@[expose] def decodePublicContext (bs : List Byte) : Option PublicContext :=
  if bs.length < 65536 then do
    let (sid, r₁) ← parseLenPrefixed bs
    let (clientID, r₂) ← parseLenPrefixed r₁
    let (serverID, r₃) ← parseLenPrefixed r₂
    let (extra, r₄) ← parseLenPrefixed r₃
    if r₄.isEmpty then some { sid, clientID, serverID, extra } else none
  else
    none

/-- Every successful `encodePublicContext ctx` has exact length
`8 + ctx.sid.length + ctx.clientID.length + ctx.serverID.length + ctx.extra.length`. -/
theorem encodePublicContext_length {ctx : PublicContext} {out : List Byte}
    (h : encodePublicContext ctx = some out) :
    out.length =
      8 + ctx.sid.length + ctx.clientID.length + ctx.serverID.length + ctx.extra.length := by
  simp only [encodePublicContext, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨f₁, hf₁, f₂, hf₂, f₃, hf₃, f₄, hf₄, hite⟩ := h
  split at hite
  · cases hite
    simp only [List.length_append, lenPrefixed_length hf₁, lenPrefixed_length hf₂,
      lenPrefixed_length hf₃, lenPrefixed_length hf₄]
    omega
  · cases hite

/-- `encodePublicContext ctx` succeeds if and only if the total encoded length
`8 + sid.length + clientID.length + serverID.length + extra.length` is strictly below `65536`. -/
@[simp, scoped grind =] theorem encodePublicContext_isSome_iff {ctx : PublicContext} :
    (encodePublicContext ctx).isSome ↔
      8 + ctx.sid.length + ctx.clientID.length + ctx.serverID.length + ctx.extra.length <
        65536 := by
  constructor
  · intro h
    obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp h
    rw [← encodePublicContext_length hout]
    simp only [encodePublicContext, Option.bind_eq_bind, Option.bind_eq_some_iff] at hout
    obtain ⟨f₁, _, f₂, _, f₃, _, f₄, _, hite⟩ := hout
    split at hite
    · next hlt =>
      cases hite
      exact hlt
    · cases hite
  · intro hlt
    obtain ⟨f₁, hf₁⟩ :=
      Option.isSome_iff_exists.mp (lenPrefixed_isSome_iff (bs := ctx.sid) |>.mpr (by omega))
    obtain ⟨f₂, hf₂⟩ :=
      Option.isSome_iff_exists.mp (lenPrefixed_isSome_iff (bs := ctx.clientID) |>.mpr (by omega))
    obtain ⟨f₃, hf₃⟩ :=
      Option.isSome_iff_exists.mp (lenPrefixed_isSome_iff (bs := ctx.serverID) |>.mpr (by omega))
    obtain ⟨f₄, hf₄⟩ :=
      Option.isSome_iff_exists.mp (lenPrefixed_isSome_iff (bs := ctx.extra) |>.mpr (by omega))
    have hlen : (f₁ ++ f₂ ++ f₃ ++ f₄).length < 65536 := by
      simp only [List.length_append, lenPrefixed_length hf₁, lenPrefixed_length hf₂,
        lenPrefixed_length hf₃, lenPrefixed_length hf₄]
      omega
    exact Option.isSome_iff_exists.mpr ⟨f₁ ++ f₂ ++ f₃ ++ f₄, by
      simp only [encodePublicContext, Option.bind_eq_bind, hf₁, hf₂, hf₃, hf₄, Option.bind_some,
        hlen, ↓reduceIte]⟩

/-- Exact two-way characterization of `decodePublicContext`: `bs` decodes to `ctx` if and only if
`encodePublicContext ctx = some bs`. -/
theorem decodePublicContext_eq_some_iff {bs : List Byte} {ctx : PublicContext} :
    decodePublicContext bs = some ctx ↔ encodePublicContext ctx = some bs := by
  constructor
  · intro h
    simp only [decodePublicContext] at h
    split at h
    · next hlt =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨sid, r₁⟩, h₁, ⟨u, r₂⟩, h₂, ⟨s, r₃⟩, h₃, ⟨ex, r₄⟩, h₄, hite⟩ := h
      split at hite
      · next hempty =>
        cases hite
        have hr₄ : r₄ = [] := List.isEmpty_iff.mp hempty
        subst hr₄
        obtain ⟨f₁, hf₁, rfl⟩ := parseLenPrefixed_eq_some_iff.mp h₁
        obtain ⟨f₂, hf₂, rfl⟩ := parseLenPrefixed_eq_some_iff.mp h₂
        obtain ⟨f₃, hf₃, rfl⟩ := parseLenPrefixed_eq_some_iff.mp h₃
        obtain ⟨f₄, hf₄, rfl⟩ := parseLenPrefixed_eq_some_iff.mp h₄
        simp only [List.append_nil] at hlt ⊢
        simp only [encodePublicContext, Option.bind_eq_bind, hf₁, hf₂, hf₃, hf₄, Option.bind_some,
          List.append_assoc, hlt, ↓reduceIte]
      · cases hite
    · cases h
  · intro h
    simp only [encodePublicContext, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨f₁, hf₁, f₂, hf₂, f₃, hf₃, f₄, hf₄, hite⟩ := h
    split at hite
    · next hlt =>
      cases hite
      have h₁ : parseLenPrefixed (f₁ ++ f₂ ++ f₃ ++ f₄) = some (ctx.sid, f₂ ++ f₃ ++ f₄) := by
        simpa only [List.append_assoc] using parseLenPrefixed_append hf₁ (f₂ ++ f₃ ++ f₄)
      have h₂ : parseLenPrefixed (f₂ ++ f₃ ++ f₄) = some (ctx.clientID, f₃ ++ f₄) := by
        simpa only [List.append_assoc] using parseLenPrefixed_append hf₂ (f₃ ++ f₄)
      have h₃ := parseLenPrefixed_append hf₃ f₄
      have h₄ : parseLenPrefixed f₄ = some (ctx.extra, []) := by
        simpa only [List.append_nil] using parseLenPrefixed_append hf₄ []
      simp only [decodePublicContext, hlt, ↓reduceIte, Option.bind_eq_bind, h₁, Option.bind_some,
        h₂, h₃, h₄, List.isEmpty_nil]
    · cases hite

/-- Round-trip property for `encodePublicContext` and `decodePublicContext`. -/
theorem decodePublicContext_encodePublicContext {ctx : PublicContext} {bs : List Byte}
    (h : encodePublicContext ctx = some bs) :
    decodePublicContext bs = some ctx :=
  decodePublicContext_eq_some_iff.mpr h

/-- `encodePublicContext` is injective on successful outputs. -/
theorem encodePublicContext_injective {ctx₁ ctx₂ : PublicContext} {bs : List Byte}
    (h₁ : encodePublicContext ctx₁ = some bs) (h₂ : encodePublicContext ctx₂ = some bs) :
    ctx₁ = ctx₂ :=
  Option.some.inj (by rw [← decodePublicContext_encodePublicContext h₁,
    decodePublicContext_encodePublicContext h₂])

/-! ### Byte-wise XOR (§3.1) -/

/-- Bitwise XOR of two `Cslib.Crypto.Byte` values. -/
@[expose] def xorByte (a b : Byte) : Byte :=
  ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow a.isLt b.isLt⟩

/-- XORing a byte with itself yields `0`. -/
@[simp, scoped grind =] theorem xorByte_self (a : Byte) : xorByte a a = 0 :=
  Fin.ext (Nat.xor_self a.val)

/-- XORing a byte with `0` on the left leaves it unchanged. -/
@[simp, scoped grind =] theorem xorByte_zero_left (a : Byte) : xorByte 0 a = a :=
  Fin.ext (Nat.zero_xor a.val)

/-- XORing a byte with `0` on the right leaves it unchanged. -/
@[simp, scoped grind =] theorem xorByte_zero_right (a : Byte) : xorByte a 0 = a :=
  Fin.ext (Nat.xor_zero a.val)

/-- Byte-wise XOR is commutative. -/
theorem xorByte_comm (a b : Byte) : xorByte a b = xorByte b a :=
  Fin.ext (Nat.xor_comm a.val b.val)

/-- Byte-wise XOR is associative. -/
theorem xorByte_assoc (a b c : Byte) : xorByte (xorByte a b) c = xorByte a (xorByte b c) :=
  Fin.ext (Nat.xor_assoc a.val b.val c.val)

/-- Right cancellation for byte-wise XOR. -/
@[simp, scoped grind =] theorem xorByte_cancel_right (a b : Byte) :
    xorByte (xorByte a b) b = a := by
  rw [xorByte_assoc, xorByte_self, xorByte_zero_right]

/-- Left cancellation for byte-wise XOR. -/
@[simp, scoped grind =] theorem xorByte_cancel_left (a b : Byte) :
    xorByte a (xorByte a b) = b := by
  rw [← xorByte_assoc, xorByte_self, xorByte_zero_left]

/-- Element-wise XOR of two byte lists (`XOR(a, b)` in §3.1 of `draft-vos-cfrg-pqpake.md`).
Implemented via `List.zipWith xorByte`, so unequal-length inputs truncate to
`min a.length b.length`; on equal-length inputs the output preserves that length. -/
@[expose] def xorBytes (a b : List Byte) : List Byte :=
  List.zipWith xorByte a b

/-- `xorBytes [] b = []`. -/
@[simp, scoped grind =] theorem xorBytes_nil_left (b : List Byte) : xorBytes [] b = [] := rfl

/-- `xorBytes a [] = []`. -/
@[simp, scoped grind =] theorem xorBytes_nil_right (a : List Byte) : xorBytes a [] = [] := by
  cases a <;> rfl

/-- `xorBytes` distributes over list `cons`. -/
@[simp, scoped grind =] theorem xorBytes_cons (a b : Byte) (as bs : List Byte) :
    xorBytes (a :: as) (b :: bs) = xorByte a b :: xorBytes as bs := rfl

/-- The length of `xorBytes a b` is `min a.length b.length`. -/
@[simp, scoped grind =] theorem xorBytes_length (a b : List Byte) :
    (xorBytes a b).length = min a.length b.length :=
  List.length_zipWith

/-- `xorBytes` is commutative. -/
theorem xorBytes_comm (a b : List Byte) : xorBytes a b = xorBytes b a := by
  induction a generalizing b with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys => simp only [xorBytes_cons, xorByte_comm, ih]

/-- `xorBytes` is associative. -/
theorem xorBytes_assoc (a b c : List Byte) :
    xorBytes (xorBytes a b) c = xorBytes a (xorBytes b c) := by
  induction a generalizing b c with
  | nil => simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      cases c with
      | nil => simp
      | cons z zs => simp only [xorBytes_cons, xorByte_assoc, ih]

/-- XORing a byte list with itself produces all zero bytes of the same length. -/
@[simp, scoped grind =] theorem xorBytes_self (a : List Byte) :
    xorBytes a a = List.replicate a.length 0 := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [xorBytes_cons, xorByte_self, ih, List.length_cons,
      List.replicate_succ]

/-- Right cancellation for `xorBytes`: whenever `a.length ≤ b.length` (in particular, whenever
`a.length = b.length`), XORing with `b` twice recovers `a` exactly. -/
theorem xorBytes_cancel_right {a b : List Byte} (h : a.length ≤ b.length) :
    xorBytes (xorBytes a b) b = a := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at h
      simp only [xorBytes_cons, xorByte_cancel_right, ih h]

/-- Left cancellation for `xorBytes`: whenever `b.length ≤ a.length`, XORing with `a` twice on the
left recovers `b` exactly. -/
theorem xorBytes_cancel_left {a b : List Byte} (h : b.length ≤ a.length) :
    xorBytes a (xorBytes a b) = b := by
  rw [xorBytes_comm a (xorBytes a b), xorBytes_comm a b]
  exact xorBytes_cancel_right h

/-! ### Fixed-length wire message codecs (Appendix C.2–C.6) -/

/-- Split off an exact `n`-byte prefix from `bs`, failing with `none` when `bs.length < n`. -/
@[expose] def splitFixed (n : ℕ) (bs : List Byte) : Option (List Byte × List Byte) :=
  if n ≤ bs.length then some (bs.take n, bs.drop n) else none

/-- Exact characterization of `splitFixed`: `splitFixed n bs = some (hd, tl)` if and only if
`hd.length = n` and `bs = hd ++ tl`. -/
theorem splitFixed_eq_some_iff {n : ℕ} {bs hd tl : List Byte} :
    splitFixed n bs = some (hd, tl) ↔ hd.length = n ∧ bs = hd ++ tl := by
  constructor
  · intro h
    simp only [splitFixed] at h
    split at h
    · next hle =>
      cases h
      exact ⟨List.length_take_of_le hle, (List.take_append_drop n bs).symm⟩
    · cases h
  · rintro ⟨hlen, rfl⟩
    have hle : n ≤ (hd ++ tl).length := by
      simp only [List.length_append, hlen]
      omega
    simp only [splitFixed, hle, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
    exact ⟨by rw [← hlen, List.take_left], by rw [← hlen, List.drop_left]⟩

private theorem splitFixed_append {n : ℕ} {hd tl : List Byte} (hlen : hd.length = n) :
    splitFixed n (hd ++ tl) = some (hd, tl) :=
  splitFixed_eq_some_iff.mpr ⟨hlen, rfl⟩

/-- Shared two-field fixed-length parser/encoder equivalence factoring `OquakeRespMsg` and
`PCChallengeMsg`. -/
private theorem decodePairFixed_eq_some_iff {α : Type} (mk : List Byte → List Byte → α)
    (hmk : Function.Injective2 mk) {n₁ n₂ : ℕ} {bs a b : List Byte} :
    (do
      let (x, r₁) ← splitFixed n₁ bs
      let (y, r₂) ← splitFixed n₂ r₁
      if r₂.isEmpty then some (mk x y) else none) = some (mk a b) ↔
      (if a.length = n₁ ∧ b.length = n₂ then some (a ++ b) else none) = some bs := by
  constructor
  · intro h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨x, r₁⟩, h₁, ⟨y, r₂⟩, h₂, hite⟩ := h
    split at hite
    · next hempty =>
      obtain ⟨rfl, rfl⟩ := hmk (Option.some.inj hite)
      have hr₂ : r₂ = [] := List.isEmpty_iff.mp hempty
      subst hr₂
      obtain ⟨hx, rfl⟩ := splitFixed_eq_some_iff.mp h₁
      obtain ⟨hy, rfl⟩ := splitFixed_eq_some_iff.mp h₂
      simp only [hx, hy, and_self, ↓reduceIte, List.append_nil]
    · cases hite
  · intro h
    split at h
    · next hlen =>
      cases h
      have h₁ := splitFixed_append hlen.1 (tl := b)
      have h₂ : splitFixed n₂ b = some (b, []) := by
        simpa only [List.append_nil] using splitFixed_append hlen.2 (tl := [])
      simp only [Option.bind_eq_bind, h₁, Option.bind_some, h₂, List.isEmpty_nil, ↓reduceIte]
    · cases h

/-- OQUAKE initiator message `(s, T, rho)` (§6.1 and Appendix C.2 of `draft-vos-cfrg-pqpake.md`). -/
structure OquakeInitMsg where
  /-- Masked Feistel randomness `s` (`Nr` bytes). -/
  s : List Byte
  /-- Masked secret-dependent public-key half `T` (`BUA-sKEM.Nt` bytes). -/
  t : List Byte
  /-- Public seed part `rho` of the BUA-sKEM public key (`BUA-sKEM.Nrho` bytes). -/
  rho : List Byte
  deriving DecidableEq, Repr

/-- Encode `OquakeInitMsg` as `s || T || rho` (Appendix C.2), returning `none` if any field fails
its fixed byte-length check. -/
@[expose] def encodeOquakeInit (nR nT nRho : ℕ) (msg : OquakeInitMsg) : Option (List Byte) :=
  if msg.s.length = nR ∧ msg.t.length = nT ∧ msg.rho.length = nRho then
    some (msg.s ++ msg.t ++ msg.rho)
  else
    none

/-- Decode `OquakeInitMsg` from `s || T || rho` (Appendix C.2), failing unless `bs` has exact
length `nR + nT + nRho`. -/
@[expose] def decodeOquakeInit (nR nT nRho : ℕ) (bs : List Byte) : Option OquakeInitMsg := do
  let (s, r₁) ← splitFixed nR bs
  let (t, r₂) ← splitFixed nT r₁
  let (rho, r₃) ← splitFixed nRho r₂
  if r₃.isEmpty then some { s, t, rho } else none

/-- Every successful `encodeOquakeInit nR nT nRho msg` has exact length `nR + nT + nRho`. -/
theorem encodeOquakeInit_length {nR nT nRho : ℕ} {msg : OquakeInitMsg} {bs : List Byte}
    (h : encodeOquakeInit nR nT nRho msg = some bs) :
    bs.length = nR + nT + nRho := by
  simp only [encodeOquakeInit] at h
  split at h
  · next hlen =>
    obtain ⟨hs, ht, hrho⟩ := hlen
    cases h
    simp only [List.length_append, hs, ht, hrho]
  · cases h

/-- Exact two-way characterization of `decodeOquakeInit`. -/
theorem decodeOquakeInit_eq_some_iff {nR nT nRho : ℕ} {bs : List Byte} {msg : OquakeInitMsg} :
    decodeOquakeInit nR nT nRho bs = some msg ↔ encodeOquakeInit nR nT nRho msg = some bs := by
  constructor
  · intro h
    simp only [decodeOquakeInit, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨s, r₁⟩, h₁, ⟨t, r₂⟩, h₂, ⟨rho, r₃⟩, h₃, hite⟩ := h
    split at hite
    · next hempty =>
      cases hite
      have hr₃ : r₃ = [] := List.isEmpty_iff.mp hempty
      subst hr₃
      obtain ⟨hs, rfl⟩ := splitFixed_eq_some_iff.mp h₁
      obtain ⟨ht, rfl⟩ := splitFixed_eq_some_iff.mp h₂
      obtain ⟨hrho, rfl⟩ := splitFixed_eq_some_iff.mp h₃
      simp only [encodeOquakeInit, hs, ht, hrho, and_self, ↓reduceIte, List.append_nil,
        List.append_assoc]
    · cases hite
  · intro h
    simp only [encodeOquakeInit] at h
    split at h
    · next hlen =>
      obtain ⟨hs, ht, hrho⟩ := hlen
      cases h
      have h₁ : splitFixed nR (msg.s ++ msg.t ++ msg.rho) = some (msg.s, msg.t ++ msg.rho) := by
        simpa only [List.append_assoc] using splitFixed_append hs (tl := msg.t ++ msg.rho)
      have h₂ := splitFixed_append ht (tl := msg.rho)
      have h₃ : splitFixed nRho msg.rho = some (msg.rho, []) := by
        simpa only [List.append_nil] using splitFixed_append hrho (tl := [])
      simp only [decodeOquakeInit, Option.bind_eq_bind, h₁, Option.bind_some, h₂, h₃,
        List.isEmpty_nil, ↓reduceIte]
    · cases h

/-- Round-trip property for `encodeOquakeInit` and `decodeOquakeInit`. -/
theorem decodeOquakeInit_encodeOquakeInit {nR nT nRho : ℕ} {msg : OquakeInitMsg} {bs : List Byte}
    (h : encodeOquakeInit nR nT nRho msg = some bs) :
    decodeOquakeInit nR nT nRho bs = some msg :=
  decodeOquakeInit_eq_some_iff.mpr h

/-- `encodeOquakeInit` is injective on successful outputs. -/
theorem encodeOquakeInit_injective {nR nT nRho : ℕ} {m₁ m₂ : OquakeInitMsg} {bs : List Byte}
    (h₁ : encodeOquakeInit nR nT nRho m₁ = some bs)
    (h₂ : encodeOquakeInit nR nT nRho m₂ = some bs) : m₁ = m₂ :=
  Option.some.inj (by rw [← decodeOquakeInit_encodeOquakeInit h₁,
    decodeOquakeInit_encodeOquakeInit h₂])

/-- OQUAKE responder message `(ct, h)` (§6.2 and Appendix C.2 of `draft-vos-cfrg-pqpake.md`). -/
structure OquakeRespMsg where
  /-- BUA-sKEM ciphertext `ct` (`BUA-sKEM.Nct` bytes). -/
  ct : List Byte
  /-- Key-confirmation tag `h` (`Nkc` bytes). -/
  confirm : List Byte
  deriving DecidableEq, Repr

/-- Encode `OquakeRespMsg` as `ct || h` (Appendix C.2), returning `none` on length mismatch. -/
@[expose] def encodeOquakeResp (nCt nKc : ℕ) (msg : OquakeRespMsg) : Option (List Byte) :=
  if msg.ct.length = nCt ∧ msg.confirm.length = nKc then
    some (msg.ct ++ msg.confirm)
  else
    none

/-- Decode `OquakeRespMsg` from `ct || h` (Appendix C.2), failing unless `bs` has exact length
`nCt + nKc`. -/
@[expose] def decodeOquakeResp (nCt nKc : ℕ) (bs : List Byte) : Option OquakeRespMsg := do
  let (ct, r₁) ← splitFixed nCt bs
  let (confirm, r₂) ← splitFixed nKc r₁
  if r₂.isEmpty then some { ct, confirm } else none

/-- Every successful `encodeOquakeResp nCt nKc msg` has exact length `nCt + nKc`. -/
theorem encodeOquakeResp_length {nCt nKc : ℕ} {msg : OquakeRespMsg} {bs : List Byte}
    (h : encodeOquakeResp nCt nKc msg = some bs) :
    bs.length = nCt + nKc := by
  simp only [encodeOquakeResp] at h
  split at h
  · next hlen =>
    cases h
    simp only [List.length_append, hlen.1, hlen.2]
  · cases h

/-- Exact two-way characterization of `decodeOquakeResp`. -/
theorem decodeOquakeResp_eq_some_iff {nCt nKc : ℕ} {bs : List Byte} {msg : OquakeRespMsg} :
    decodeOquakeResp nCt nKc bs = some msg ↔ encodeOquakeResp nCt nKc msg = some bs :=
  decodePairFixed_eq_some_iff OquakeRespMsg.mk (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩)

/-- Round-trip property for `encodeOquakeResp` and `decodeOquakeResp`. -/
theorem decodeOquakeResp_encodeOquakeResp {nCt nKc : ℕ} {msg : OquakeRespMsg} {bs : List Byte}
    (h : encodeOquakeResp nCt nKc msg = some bs) :
    decodeOquakeResp nCt nKc bs = some msg :=
  decodeOquakeResp_eq_some_iff.mpr h

/-- `encodeOquakeResp` is injective on successful outputs. -/
theorem encodeOquakeResp_injective {nCt nKc : ℕ} {m₁ m₂ : OquakeRespMsg} {bs : List Byte}
    (h₁ : encodeOquakeResp nCt nKc m₁ = some bs) (h₂ : encodeOquakeResp nCt nKc m₂ = some bs) :
    m₁ = m₂ :=
  Option.some.inj (by rw [← decodeOquakeResp_encodeOquakeResp h₁,
    decodeOquakeResp_encodeOquakeResp h₂])

/-- Password confirmation challenge `(enc_c, client_confirm)` (§8.1.2 and Appendix C.3 of
`draft-vos-cfrg-pqpake.md`). -/
structure PCChallengeMsg where
  /-- OTP-encrypted `c || kem_blind` (`KEM.Nct + 32` bytes). -/
  encCt : List Byte
  /-- Server-computed client confirmation tag `client_confirm` (`Nkc` bytes). -/
  clientConfirm : List Byte
  deriving DecidableEq, Repr

/-- Encode `PCChallengeMsg` as `enc_c || client_confirm` (Appendix C.3), where `enc_c` has length
`nCt + 32` and `client_confirm` has length `nKc`. -/
@[expose] def encodePCChallenge (nCt nKc : ℕ) (msg : PCChallengeMsg) : Option (List Byte) :=
  if msg.encCt.length = nCt + 32 ∧ msg.clientConfirm.length = nKc then
    some (msg.encCt ++ msg.clientConfirm)
  else
    none

/-- Decode `PCChallengeMsg` from `enc_c || client_confirm` (Appendix C.3), failing unless `bs` has
exact length `nCt + 32 + nKc`. -/
@[expose] def decodePCChallenge (nCt nKc : ℕ) (bs : List Byte) : Option PCChallengeMsg := do
  let (encCt, r₁) ← splitFixed (nCt + 32) bs
  let (clientConfirm, r₂) ← splitFixed nKc r₁
  if r₂.isEmpty then some { encCt, clientConfirm } else none

/-- Every successful `encodePCChallenge nCt nKc msg` has exact length `nCt + 32 + nKc`. -/
theorem encodePCChallenge_length {nCt nKc : ℕ} {msg : PCChallengeMsg} {bs : List Byte}
    (h : encodePCChallenge nCt nKc msg = some bs) :
    bs.length = nCt + 32 + nKc := by
  simp only [encodePCChallenge] at h
  split at h
  · next hlen =>
    cases h
    simp only [List.length_append, hlen.1, hlen.2]
  · cases h

/-- Exact two-way characterization of `decodePCChallenge`. -/
theorem decodePCChallenge_eq_some_iff {nCt nKc : ℕ} {bs : List Byte} {msg : PCChallengeMsg} :
    decodePCChallenge nCt nKc bs = some msg ↔ encodePCChallenge nCt nKc msg = some bs :=
  decodePairFixed_eq_some_iff PCChallengeMsg.mk (fun _ _ _ _ h => by cases h; exact ⟨rfl, rfl⟩)

/-- Round-trip property for `encodePCChallenge` and `decodePCChallenge`. -/
theorem decodePCChallenge_encodePCChallenge {nCt nKc : ℕ} {msg : PCChallengeMsg} {bs : List Byte}
    (h : encodePCChallenge nCt nKc msg = some bs) :
    decodePCChallenge nCt nKc bs = some msg :=
  decodePCChallenge_eq_some_iff.mpr h

/-- `encodePCChallenge` is injective on successful outputs. -/
theorem encodePCChallenge_injective {nCt nKc : ℕ} {m₁ m₂ : PCChallengeMsg} {bs : List Byte}
    (h₁ : encodePCChallenge nCt nKc m₁ = some bs) (h₂ : encodePCChallenge nCt nKc m₂ = some bs) :
    m₁ = m₂ :=
  Option.some.inj (by rw [← decodePCChallenge_encodePCChallenge h₁,
    decodePCChallenge_encodePCChallenge h₂])

/-- OQUAKE+ responder message `(oquake_resp, challenge)` (§8.2.2 and Appendix C.3 of
`draft-vos-cfrg-pqpake.md`). -/
structure OquakePlusRespMsg where
  /-- Inner OQUAKE responder message `(ct, h)`. -/
  oquakeResp : OquakeRespMsg
  /-- Password confirmation challenge `(enc_c, client_confirm)`. -/
  challenge : PCChallengeMsg
  deriving DecidableEq, Repr

/-- Encode `OquakePlusRespMsg` as `oquake_resp || challenge` (Appendix C.3). -/
@[expose] def encodeOquakePlusResp (buaNCt kemNCt nKc : ℕ) (msg : OquakePlusRespMsg) :
    Option (List Byte) := do
  let r ← encodeOquakeResp buaNCt nKc msg.oquakeResp
  let c ← encodePCChallenge kemNCt nKc msg.challenge
  some (r ++ c)

/-- Decode `OquakePlusRespMsg` from `oquake_resp || challenge` (Appendix C.3). -/
@[expose] def decodeOquakePlusResp (buaNCt kemNCt nKc : ℕ) (bs : List Byte) :
    Option OquakePlusRespMsg := do
  let (rBytes, cBytes) ← splitFixed (buaNCt + nKc) bs
  let oquakeResp ← decodeOquakeResp buaNCt nKc rBytes
  let challenge ← decodePCChallenge kemNCt nKc cBytes
  some { oquakeResp, challenge }

/-- Every successful `encodeOquakePlusResp buaNCt kemNCt nKc msg` has exact length
`buaNCt + nKc + (kemNCt + 32 + nKc)`. -/
theorem encodeOquakePlusResp_length {buaNCt kemNCt nKc : ℕ} {msg : OquakePlusRespMsg}
    {bs : List Byte} (h : encodeOquakePlusResp buaNCt kemNCt nKc msg = some bs) :
    bs.length = buaNCt + nKc + (kemNCt + 32 + nKc) := by
  simp only [encodeOquakePlusResp, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨r, hr, c, hc, rfl⟩ := h
  rw [List.length_append, encodeOquakeResp_length hr, encodePCChallenge_length hc]

/-- Exact two-way characterization of `decodeOquakePlusResp`. -/
theorem decodeOquakePlusResp_eq_some_iff {buaNCt kemNCt nKc : ℕ} {bs : List Byte}
    {msg : OquakePlusRespMsg} :
    decodeOquakePlusResp buaNCt kemNCt nKc bs = some msg ↔
      encodeOquakePlusResp buaNCt kemNCt nKc msg = some bs := by
  constructor
  · intro h
    simp only [decodeOquakePlusResp, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨⟨rBytes, cBytes⟩, hsplit, oq, hoq, ch, hch, hmsg⟩ := h
    cases hmsg
    obtain ⟨_, rfl⟩ := splitFixed_eq_some_iff.mp hsplit
    rw [decodeOquakeResp_eq_some_iff] at hoq
    rw [decodePCChallenge_eq_some_iff] at hch
    simp only [encodeOquakePlusResp, Option.bind_eq_bind, hoq, Option.bind_some, hch]
  · intro h
    simp only [encodeOquakePlusResp, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨r, hr, c, hc, rfl⟩ := h
    have hsplit := splitFixed_append (encodeOquakeResp_length hr) (tl := c)
    simp only [decodeOquakePlusResp, Option.bind_eq_bind, hsplit, Option.bind_some,
      decodeOquakeResp_encodeOquakeResp hr, decodePCChallenge_encodePCChallenge hc]

/-- Round-trip property for `encodeOquakePlusResp` and `decodeOquakePlusResp`. -/
theorem decodeOquakePlusResp_encodeOquakePlusResp {buaNCt kemNCt nKc : ℕ}
    {msg : OquakePlusRespMsg} {bs : List Byte}
    (h : encodeOquakePlusResp buaNCt kemNCt nKc msg = some bs) :
    decodeOquakePlusResp buaNCt kemNCt nKc bs = some msg :=
  decodeOquakePlusResp_eq_some_iff.mpr h

/-- `encodeOquakePlusResp` is injective on successful outputs. -/
theorem encodeOquakePlusResp_injective {buaNCt kemNCt nKc : ℕ}
    {m₁ m₂ : OquakePlusRespMsg} {bs : List Byte}
    (h₁ : encodeOquakePlusResp buaNCt kemNCt nKc m₁ = some bs)
    (h₂ : encodeOquakePlusResp buaNCt kemNCt nKc m₂ = some bs) : m₁ = m₂ :=
  Option.some.inj (by rw [← decodeOquakePlusResp_encodeOquakePlusResp h₁,
    decodeOquakePlusResp_encodeOquakePlusResp h₂])

/-- CPaceOQUAKE responder message `(Yb, oquake_init)` (§7.2 and Appendix C.4 of
`draft-vos-cfrg-pqpake.md`). -/
structure CPaceOquakeRespMsg where
  /-- Stage-1 (CPace) responder message `Yb` (`Ny` bytes). -/
  yb : List Byte
  /-- Stage-2 (OQUAKE) initiator message `(s, T, rho)`. -/
  oquakeInit : OquakeInitMsg
  deriving DecidableEq, Repr

/-- Encode `CPaceOquakeRespMsg` as `Yb || oquake_init` (Appendix C.4). -/
@[expose] def encodeCPaceOquakeResp (nY nR nT nRho : ℕ) (msg : CPaceOquakeRespMsg) :
    Option (List Byte) :=
  if msg.yb.length = nY then do
    let oq ← encodeOquakeInit nR nT nRho msg.oquakeInit
    some (msg.yb ++ oq)
  else
    none

/-- Decode `CPaceOquakeRespMsg` from `Yb || oquake_init` (Appendix C.4). -/
@[expose] def decodeCPaceOquakeResp (nY nR nT nRho : ℕ) (bs : List Byte) :
    Option CPaceOquakeRespMsg := do
  let (yb, oqBytes) ← splitFixed nY bs
  let oquakeInit ← decodeOquakeInit nR nT nRho oqBytes
  some { yb, oquakeInit }

/-- Every successful `encodeCPaceOquakeResp nY nR nT nRho msg` has exact length
`nY + (nR + nT + nRho)`. -/
theorem encodeCPaceOquakeResp_length {nY nR nT nRho : ℕ} {msg : CPaceOquakeRespMsg}
    {bs : List Byte} (h : encodeCPaceOquakeResp nY nR nT nRho msg = some bs) :
    bs.length = nY + (nR + nT + nRho) := by
  simp only [encodeCPaceOquakeResp] at h
  split at h
  · next hyb =>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨oq, hoq, rfl⟩ := h
    rw [List.length_append, hyb, encodeOquakeInit_length hoq]
  · cases h

/-- Exact two-way characterization of `decodeCPaceOquakeResp`. -/
theorem decodeCPaceOquakeResp_eq_some_iff {nY nR nT nRho : ℕ} {bs : List Byte}
    {msg : CPaceOquakeRespMsg} :
    decodeCPaceOquakeResp nY nR nT nRho bs = some msg ↔
      encodeCPaceOquakeResp nY nR nT nRho msg = some bs := by
  constructor
  · intro h
    simp only [decodeCPaceOquakeResp, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨⟨yb, oqBytes⟩, hsplit, oq, hoq, hmsg⟩ := h
    cases hmsg
    obtain ⟨hyb, rfl⟩ := splitFixed_eq_some_iff.mp hsplit
    rw [decodeOquakeInit_eq_some_iff] at hoq
    simp only [encodeCPaceOquakeResp, hyb, ↓reduceIte, Option.bind_eq_bind, hoq, Option.bind_some]
  · intro h
    simp only [encodeCPaceOquakeResp] at h
    split at h
    · next hyb =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨oq, hoq, rfl⟩ := h
      have hsplit := splitFixed_append hyb (tl := oq)
      simp only [decodeCPaceOquakeResp, Option.bind_eq_bind, hsplit, Option.bind_some,
        decodeOquakeInit_encodeOquakeInit hoq]
    · cases h

/-- Round-trip property for `encodeCPaceOquakeResp` and `decodeCPaceOquakeResp`. -/
theorem decodeCPaceOquakeResp_encodeCPaceOquakeResp {nY nR nT nRho : ℕ}
    {msg : CPaceOquakeRespMsg} {bs : List Byte}
    (h : encodeCPaceOquakeResp nY nR nT nRho msg = some bs) :
    decodeCPaceOquakeResp nY nR nT nRho bs = some msg :=
  decodeCPaceOquakeResp_eq_some_iff.mpr h

/-- `encodeCPaceOquakeResp` is injective on successful outputs. -/
theorem encodeCPaceOquakeResp_injective {nY nR nT nRho : ℕ}
    {m₁ m₂ : CPaceOquakeRespMsg} {bs : List Byte}
    (h₁ : encodeCPaceOquakeResp nY nR nT nRho m₁ = some bs)
    (h₂ : encodeCPaceOquakeResp nY nR nT nRho m₂ = some bs) : m₁ = m₂ :=
  Option.some.inj (by rw [← decodeCPaceOquakeResp_encodeCPaceOquakeResp h₁,
    decodeCPaceOquakeResp_encodeCPaceOquakeResp h₂])

/-- Offline client registration message `(salt, v, pk, kem_blind, U, S)` (§8.1.1.2 and Appendix C.6
of `draft-vos-cfrg-pqpake.md`). -/
structure RegistrationMsg where
  /-- 32-byte client-specific registration salt. -/
  salt : List Byte
  /-- First verifier component `v` (`Nv` bytes). -/
  v : List Byte
  /-- Registered password-confirmation KEM public key `pk` (`KEM.Npk` bytes). -/
  pk : List Byte
  /-- 32-byte secret blinding value `kem_blind`. -/
  kemBlind : List Byte
  /-- Client account identifier `U` (length-prefixed with 2 bytes). -/
  clientID : List Byte
  /-- Optional server identifier `S` (`[]` when absent, length-prefixed with 2 bytes). -/
  serverID : List Byte
  deriving DecidableEq, Repr

/-- Encode `RegistrationMsg` as `salt || v || pk || kem_blind || lv_encode(U) || lv_encode(S)`
(Appendix C.6 of `draft-vos-cfrg-pqpake.md`). -/
@[expose] def encodeRegistration (nV kemNPk : ℕ) (msg : RegistrationMsg) : Option (List Byte) :=
  if msg.salt.length = 32 ∧ msg.v.length = nV ∧
      msg.pk.length = kemNPk ∧ msg.kemBlind.length = 32 then do
    let fu ← lenPrefixed msg.clientID
    let fs ← lenPrefixed msg.serverID
    some (msg.salt ++ msg.v ++ msg.pk ++ msg.kemBlind ++ fu ++ fs)
  else
    none

/-- Decode `RegistrationMsg` from `salt || v || pk || kem_blind || lv_encode(U) || lv_encode(S)`
(Appendix C.6 of `draft-vos-cfrg-pqpake.md`). -/
@[expose] def decodeRegistration (nV kemNPk : ℕ) (bs : List Byte) : Option RegistrationMsg := do
  let (salt, r₁) ← splitFixed 32 bs
  let (v, r₂) ← splitFixed nV r₁
  let (pk, r₃) ← splitFixed kemNPk r₂
  let (kemBlind, r₄) ← splitFixed 32 r₃
  let (clientID, r₅) ← parseLenPrefixed r₄
  let (serverID, r₆) ← parseLenPrefixed r₅
  if r₆.isEmpty then some { salt, v, pk, kemBlind, clientID, serverID } else none

/-- Every successful `encodeRegistration nV kemNPk msg` has exact length
`68 + nV + kemNPk + msg.clientID.length + msg.serverID.length`. -/
theorem encodeRegistration_length {nV kemNPk : ℕ} {msg : RegistrationMsg} {bs : List Byte}
    (h : encodeRegistration nV kemNPk msg = some bs) :
    bs.length = 68 + nV + kemNPk + msg.clientID.length + msg.serverID.length := by
  simp only [encodeRegistration] at h
  split at h
  · next hlen =>
    obtain ⟨hsalt, hv, hpk, hkb⟩ := hlen
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨fu, hfu, fs, hfs, rfl⟩ := h
    simp only [List.length_append, hsalt, hv, hpk, hkb, lenPrefixed_length hfu,
      lenPrefixed_length hfs]
    omega
  · cases h

/-- Exact two-way characterization of `decodeRegistration`. -/
theorem decodeRegistration_eq_some_iff {nV kemNPk : ℕ} {bs : List Byte} {msg : RegistrationMsg} :
    decodeRegistration nV kemNPk bs = some msg ↔ encodeRegistration nV kemNPk msg = some bs := by
  constructor
  · intro h
    simp only [decodeRegistration, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨salt, r₁⟩, h₁, ⟨v, r₂⟩, h₂, ⟨pk, r₃⟩, h₃, ⟨kb, r₄⟩, h₄, ⟨u, r₅⟩, h₅, ⟨s, r₆⟩, h₆,
      hite⟩ := h
    split at hite
    · next hempty =>
      cases hite
      have hr₆ : r₆ = [] := List.isEmpty_iff.mp hempty
      subst hr₆
      obtain ⟨hsalt, rfl⟩ := splitFixed_eq_some_iff.mp h₁
      obtain ⟨hv, rfl⟩ := splitFixed_eq_some_iff.mp h₂
      obtain ⟨hpk, rfl⟩ := splitFixed_eq_some_iff.mp h₃
      obtain ⟨hkb, rfl⟩ := splitFixed_eq_some_iff.mp h₄
      obtain ⟨fu, hfu, rfl⟩ := parseLenPrefixed_eq_some_iff.mp h₅
      obtain ⟨fs, hfs, rfl⟩ := parseLenPrefixed_eq_some_iff.mp h₆
      simp only [encodeRegistration, hsalt, hv, hpk, hkb, and_self, ↓reduceIte,
        Option.bind_eq_bind, hfu, Option.bind_some, hfs, List.append_nil, List.append_assoc]
    · cases hite
  · intro h
    simp only [encodeRegistration] at h
    split at h
    · next hlen =>
      obtain ⟨hsalt, hv, hpk, hkb⟩ := hlen
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨fu, hfu, fs, hfs, rfl⟩ := h
      have h₁ : splitFixed 32 (msg.salt ++ msg.v ++ msg.pk ++ msg.kemBlind ++ fu ++ fs) =
          some (msg.salt, msg.v ++ msg.pk ++ msg.kemBlind ++ fu ++ fs) := by
        simpa only [List.append_assoc] using
          splitFixed_append hsalt (tl := msg.v ++ msg.pk ++ msg.kemBlind ++ fu ++ fs)
      have h₂ : splitFixed nV (msg.v ++ msg.pk ++ msg.kemBlind ++ fu ++ fs) =
          some (msg.v, msg.pk ++ msg.kemBlind ++ fu ++ fs) := by
        simpa only [List.append_assoc] using
          splitFixed_append hv (tl := msg.pk ++ msg.kemBlind ++ fu ++ fs)
      have h₃ : splitFixed kemNPk (msg.pk ++ msg.kemBlind ++ fu ++ fs) =
          some (msg.pk, msg.kemBlind ++ fu ++ fs) := by
        simpa only [List.append_assoc] using
          splitFixed_append hpk (tl := msg.kemBlind ++ fu ++ fs)
      have h₄ : splitFixed 32 (msg.kemBlind ++ fu ++ fs) = some (msg.kemBlind, fu ++ fs) := by
        simpa only [List.append_assoc] using splitFixed_append hkb (tl := fu ++ fs)
      have h₅ := parseLenPrefixed_append hfu fs
      have h₆ : parseLenPrefixed fs = some (msg.serverID, []) := by
        simpa only [List.append_nil] using parseLenPrefixed_append hfs []
      simp only [decodeRegistration, Option.bind_eq_bind, h₁, Option.bind_some, h₂, h₃, h₄, h₅, h₆,
        List.isEmpty_nil, ↓reduceIte]
    · cases h

/-- Round-trip property for `encodeRegistration` and `decodeRegistration`. -/
theorem decodeRegistration_encodeRegistration {nV kemNPk : ℕ} {msg : RegistrationMsg}
    {bs : List Byte} (h : encodeRegistration nV kemNPk msg = some bs) :
    decodeRegistration nV kemNPk bs = some msg :=
  decodeRegistration_eq_some_iff.mpr h

/-- `encodeRegistration` is injective on successful outputs. -/
theorem encodeRegistration_injective {nV kemNPk : ℕ} {m₁ m₂ : RegistrationMsg} {bs : List Byte}
    (h₁ : encodeRegistration nV kemNPk m₁ = some bs)
    (h₂ : encodeRegistration nV kemNPk m₂ = some bs) : m₁ = m₂ :=
  Option.some.inj (by rw [← decodeRegistration_encodeRegistration h₁,
    decodeRegistration_encodeRegistration h₂])

/-! ### Parameter records and Appendix D.1 message sizes (§4.2.1, §9.1, §9.5, Appendix D.1) -/

/-- Parameter record for an `ML-BUA-sKEM` instance (§4.2.1, Table `tab-ml-bua-skem` of
`draft-vos-cfrg-pqpake.md`). -/
structure MLBUASkemParams where
  /-- Kemeleon statistical distance parameter `Kemeleon.t`. -/
  kemeleonT : ℕ
  /-- Uniform public-key length `Npk` in bytes (`Nt + Nrho`). -/
  nPk : ℕ
  /-- Secret-dependent split public-key length `Nt` in bytes. -/
  nT : ℕ
  /-- Public seed length `Nrho` in bytes. -/
  nRho : ℕ
  /-- Ciphertext length `Nct` in bytes. -/
  nCt : ℕ
  deriving DecidableEq, Repr

/-- `ML-BUA-sKEM-768` parameter set (§4.2.1, Table `tab-ml-bua-skem`). -/
@[expose] def mlBuaSkem768 : MLBUASkemParams where
  kemeleonT := 132
  nPk := 1205
  nT := 1173
  nRho := 32
  nCt := 1088

/-- `ML-BUA-sKEM-1024` parameter set (§4.2.1, Table `tab-ml-bua-skem`). -/
@[expose] def mlBuaSkem1024 : MLBUASkemParams where
  kemeleonT := 132
  nPk := 1596
  nT := 1564
  nRho := 32
  nCt := 1568

/-- Byte-size configuration for a `CPaceOQUAKE+` suite (§9.1, §9.5, and Appendix D.1 of
`draft-vos-cfrg-pqpake.md`). -/
structure CPaceOquakePlusSizes where
  /-- Serialized CPace group element length `Ny` in bytes. -/
  nY : ℕ
  /-- Inner OQUAKE `ML-BUA-sKEM` parameters. -/
  bua : MLBUASkemParams
  /-- Password-confirmation KEM seed length `KEM.Nseed` in bytes. -/
  kemNSeed : ℕ
  /-- Password-confirmation KEM ciphertext length `KEM.Nct` in bytes. -/
  kemNCt : ℕ
  /-- Password-confirmation KEM public-key length `KEM.Npk` in bytes. -/
  kemNPk : ℕ
  /-- OQUAKE Feistel randomness length `Nr` in bytes (recommended `64`, §9.1). -/
  nR : ℕ := 64
  /-- Key-confirmation tag length `Nkc` in bytes (recommended `32`, §9.1). -/
  nKc : ℕ := 32
  /-- Verifier prefix length `Nv` in bytes (recommended `32`, §9.1). -/
  nV : ℕ := 32
  /-- Session key length `Nkey` in bytes (recommended `32`, §9.1). -/
  nKey : ℕ := 32
  deriving DecidableEq, Repr

/-- Size in bytes of `CPaceOQUAKE+` `msg1` (`CPace Ya`, Appendix D.1). -/
@[expose] def CPaceOquakePlusSizes.msg1Size (p : CPaceOquakePlusSizes) : ℕ := p.nY

/-- Size in bytes of `CPaceOQUAKE+` `msg2` (`CPace Yb || s || T || rho`, Appendix D.1). -/
@[expose] def CPaceOquakePlusSizes.msg2Size (p : CPaceOquakePlusSizes) : ℕ :=
  p.nY + p.nR + p.bua.nT + p.bua.nRho

/-- Size in bytes of `CPaceOQUAKE+` `msg3` (`ct || h`, Appendix D.1). -/
@[expose] def CPaceOquakePlusSizes.msg3Size (p : CPaceOquakePlusSizes) : ℕ :=
  p.bua.nCt + p.nKc

/-- Size in bytes of `CPaceOQUAKE+` `msg4` (`enc_c || client_confirm`, Appendix D.1), where
`enc_c = XOR(c || kem_blind, mask)` adds the 32-byte `kem_blind` to `kemNCt`. -/
@[expose] def CPaceOquakePlusSizes.msg4Size (p : CPaceOquakePlusSizes) : ℕ :=
  p.kemNCt + 32 + p.nKc

/-- Size in bytes of `CPaceOQUAKE+` `msg5` (`server_confirm`, Appendix D.1). -/
@[expose] def CPaceOquakePlusSizes.msg5Size (p : CPaceOquakePlusSizes) : ℕ := p.nKc

/-- `cpaceoquakeplus-x25519-mlbuaskem1024-xwing` sizes (§9.5.1 and Appendix D.1). -/
@[expose] def cpaceOquakePlusX25519MLKEM1024XWing : CPaceOquakePlusSizes where
  nY := 32
  bua := mlBuaSkem1024
  kemNSeed := 32
  kemNCt := 1120
  kemNPk := 1216

/-- `cpaceoquakeplus-p384-mlbuaskem1024-mlkem1024p384` sizes (§9.5.2 and Appendix D.1). -/
@[expose] def cpaceOquakePlusP384MLKEM1024MLKEM1024P384 : CPaceOquakePlusSizes where
  nY := 97
  bua := mlBuaSkem1024
  kemNSeed := 32
  kemNCt := 1665
  kemNPk := 1665

/-- `cpaceoquakeplus-x25519-mlbuaskem768-xwing` sizes (§9.5.3 and Appendix D.1). -/
@[expose] def cpaceOquakePlusX25519MLKEM768XWing : CPaceOquakePlusSizes where
  nY := 32
  bua := mlBuaSkem768
  kemNSeed := 32
  kemNCt := 1120
  kemNPk := 1216

/-! ### Concrete wire-encoding and Appendix D.1 message-size witnesses -/

-- §3.1 examples for `lv_encode` / `lv_decode` / `lv_encode(None)`.
private example : lvEncodeOpt none = some [0x00, 0x00] := rfl
private example : lvEncodeOpt (some [0x00, 0x01, 0x02]) =
    some [0x00, 0x03, 0x00, 0x01, 0x02] := rfl
private example : lvDecodeExact [0x00, 0x03, 0x00, 0x01, 0x02] = some [0x00, 0x01, 0x02] := by
  decide
private example : lvDecodeExact [0xff, 0xff, 0x00] = none := by decide
private example : lvDecodeExact [0x00, 0x01, 0xaa, 0xbb] = none := by decide

-- Appendix C.1 `EncodePublicContext` empty, populated, and 65535/65536-byte boundary checks.
private example :
    encodePublicContext {} = some [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := rfl
private example :
    decodePublicContext [0x00, 0x01, 0xaa, 0x00, 0x00, 0x00, 0x02, 0xbb, 0xcc, 0x00, 0x00] =
      some { sid := [0xaa], serverID := [0xbb, 0xcc] } := by decide
private example :
    (encodePublicContext
      { sid := List.replicate 32768 0, clientID := List.replicate 32759 0 }).isSome := by
  rw [encodePublicContext_isSome_iff]
  simp only [List.length_replicate, List.length_nil]
  omega
private example :
    encodePublicContext { sid := List.replicate 32768 0, clientID := List.replicate 32760 0 } =
      none := by
  rw [← Option.not_isSome_iff_eq_none, encodePublicContext_isSome_iff]
  simp only [List.length_replicate, List.length_nil]
  omega

-- §3.1 byte-wise XOR round-trip.
private example : xorBytes [0x12, 0x34] [0xff, 0x0f] = [0xed, 0x3b] := rfl
private example : xorBytes (xorBytes [0x12, 0x34] [0xff, 0x0f]) [0xff, 0x0f] = [0x12, 0x34] := rfl

-- Appendix C.2–C.6 wire codec round-trip and length-rejection witnesses.
private example :
    (encodeOquakeInit 2 3 1 { s := [1, 2], t := [3, 4, 5], rho := [6] }).bind
      (decodeOquakeInit 2 3 1) = some { s := [1, 2], t := [3, 4, 5], rho := [6] } := rfl
private example : decodeOquakeInit 2 3 1 [1, 2, 3, 4, 5] = none := rfl
private example :
    (encodeOquakeResp 2 2 { ct := [1, 2], confirm := [3, 4] }).bind (decodeOquakeResp 2 2) =
      some { ct := [1, 2], confirm := [3, 4] } := rfl
private example :
    (encodePCChallenge 1 2 { encCt := List.replicate 33 7, clientConfirm := [8, 9] }).bind
      (decodePCChallenge 1 2) =
        some { encCt := List.replicate 33 7, clientConfirm := [8, 9] } := rfl
private example :
    (encodeOquakePlusResp 2 1 2
      { oquakeResp := { ct := [1, 2], confirm := [3, 4] }
        challenge := { encCt := List.replicate 33 5, clientConfirm := [6, 7] } }).bind
      (decodeOquakePlusResp 2 1 2) =
        some { oquakeResp := { ct := [1, 2], confirm := [3, 4] }
               challenge := { encCt := List.replicate 33 5, clientConfirm := [6, 7] } } := rfl
private example :
    (encodeCPaceOquakeResp 2 2 3 1
      { yb := [10, 11], oquakeInit := { s := [1, 2], t := [3, 4, 5], rho := [6] } }).bind
      (decodeCPaceOquakeResp 2 2 3 1) =
        some { yb := [10, 11]
               oquakeInit := { s := [1, 2], t := [3, 4, 5], rho := [6] } } := rfl
private example :
    (encodeRegistration 2 3
      { salt := List.replicate 32 1, v := [2, 3], pk := [4, 5, 6],
        kemBlind := List.replicate 32 7, clientID := [8], serverID := [9, 10] }).bind
      (decodeRegistration 2 3) =
        some { salt := List.replicate 32 1, v := [2, 3], pk := [4, 5, 6],
               kemBlind := List.replicate 32 7, clientID := [8], serverID := [9, 10] } := rfl

-- §4.2.1 `ML-BUA-sKEM` split-length checks (`Nt + Nrho = Npk`).
private example : mlBuaSkem768.nT + mlBuaSkem768.nRho = mlBuaSkem768.nPk := rfl
private example : mlBuaSkem1024.nT + mlBuaSkem1024.nRho = mlBuaSkem1024.nPk := rfl

-- Appendix D.1 message-size table (all 15 entries across the 3 recommended CPaceOQUAKE+ suites).
private example :
    cpaceOquakePlusX25519MLKEM1024XWing.msg1Size = 32 ∧
    cpaceOquakePlusX25519MLKEM1024XWing.msg2Size = 1692 ∧
    cpaceOquakePlusX25519MLKEM1024XWing.msg3Size = 1600 ∧
    cpaceOquakePlusX25519MLKEM1024XWing.msg4Size = 1184 ∧
    cpaceOquakePlusX25519MLKEM1024XWing.msg5Size = 32 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private example :
    cpaceOquakePlusP384MLKEM1024MLKEM1024P384.msg1Size = 97 ∧
    cpaceOquakePlusP384MLKEM1024MLKEM1024P384.msg2Size = 1757 ∧
    cpaceOquakePlusP384MLKEM1024MLKEM1024P384.msg3Size = 1600 ∧
    cpaceOquakePlusP384MLKEM1024MLKEM1024P384.msg4Size = 1729 ∧
    cpaceOquakePlusP384MLKEM1024MLKEM1024P384.msg5Size = 32 := ⟨rfl, rfl, rfl, rfl, rfl⟩

private example :
    cpaceOquakePlusX25519MLKEM768XWing.msg1Size = 32 ∧
    cpaceOquakePlusX25519MLKEM768XWing.msg2Size = 1301 ∧
    cpaceOquakePlusX25519MLKEM768XWing.msg3Size = 1120 ∧
    cpaceOquakePlusX25519MLKEM768XWing.msg4Size = 1184 ∧
    cpaceOquakePlusX25519MLKEM768XWing.msg5Size = 32 := ⟨rfl, rfl, rfl, rfl, rfl⟩

end Cslib.Crypto.Protocols.PAKE.PQPAKE
