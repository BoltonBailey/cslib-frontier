/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString

/-!
# Byte-wise XOR over `Cslib.Crypto.Byte` and `List Cslib.Crypto.Byte`

This module provides shared bitwise XOR operations and algebraic cancellation laws over
`Cslib.Crypto.Byte` and `List Cslib.Crypto.Byte` for stream ciphers, block ciphers, and wire
protocols.

## Main definitions

* `Cslib.Crypto.xorByte`: bitwise XOR of two `Cslib.Crypto.Byte` values.
* `Cslib.Crypto.xorBytes`: element-wise XOR of two byte lists, truncating unequal-length inputs to
  `min a.length b.length`.
* `Cslib.Crypto.xorFixedBytes`: byte-wise XOR of two fixed-length `FixedBytes k` values.

## Main results

* `Cslib.Crypto.xorByte_self`, `Cslib.Crypto.xorByte_zero_left`,
  `Cslib.Crypto.xorByte_zero_right`, `Cslib.Crypto.xorByte_comm`, `Cslib.Crypto.xorByte_assoc`,
  `Cslib.Crypto.xorByte_cancel_right`, `Cslib.Crypto.xorByte_cancel_left`: algebraic laws for
  `xorByte`.
* `Cslib.Crypto.xorBytes_length`, `Cslib.Crypto.xorBytes_comm`, `Cslib.Crypto.xorBytes_assoc`,
  `Cslib.Crypto.xorBytes_self`, `Cslib.Crypto.xorBytes_cancel_right`,
  `Cslib.Crypto.xorBytes_cancel_left`, `Cslib.Crypto.xorBytes_append`: length, algebraic,
  cancellation, and concatenation laws for `xorBytes`.
* `Cslib.Crypto.xorFixedBytes_self`, `Cslib.Crypto.xorFixedBytes_zero_left`,
  `Cslib.Crypto.xorFixedBytes_zero_right`, `Cslib.Crypto.xorFixedBytes_comm`,
  `Cslib.Crypto.xorFixedBytes_assoc`, `Cslib.Crypto.xorFixedBytes_cancel_right`,
  `Cslib.Crypto.xorFixedBytes_cancel_left`: algebraic and cancellation laws for `xorFixedBytes`.
-/

public section

namespace Cslib.Crypto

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

/-- Element-wise XOR of two byte lists. Implemented via `List.zipWith xorByte`, so unequal-length
inputs truncate to `min a.length b.length`; on equal-length inputs the output preserves that
length. -/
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
  | cons x xs ih =>
    simp only [xorBytes_cons, xorByte_self, ih, List.length_cons, List.replicate_succ]

/-- Right cancellation for `xorBytes`: whenever `a.length ≤ b.length` (in particular, whenever
`a.length = b.length`), XORing with `b` twice recovers `a` exactly. -/
@[scoped grind =] theorem xorBytes_cancel_right {a b : List Byte} (h : a.length ≤ b.length) :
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
@[scoped grind =] theorem xorBytes_cancel_left {a b : List Byte} (h : b.length ≤ a.length) :
    xorBytes a (xorBytes a b) = b := by
  rw [xorBytes_comm a (xorBytes a b), xorBytes_comm a b]
  exact xorBytes_cancel_right h

/-- Element-wise XOR distributes over concatenation when the left halves have equal length. -/
@[scoped grind =] theorem xorBytes_append {a₁ b₁ : List Byte} (a₂ b₂ : List Byte)
    (h : a₁.length = b₁.length) :
    xorBytes (a₁ ++ a₂) (b₁ ++ b₂) = xorBytes a₁ b₁ ++ xorBytes a₂ b₂ := by
  induction a₁ generalizing b₁ with
  | nil =>
    cases b₁ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons x xs ih =>
    cases b₁ with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [List.cons_append, xorBytes_cons, ih h]

private example : xorBytes [0x12, 0x34] [0xff, 0x0f] = [0xed, 0x3b] := rfl
private example : xorBytes (xorBytes [0x12, 0x34] [0xff, 0x0f]) [0xff, 0x0f] = [0x12, 0x34] := rfl

/-- Byte-wise XOR of two fixed-length byte strings `FixedBytes k`. -/
@[expose] def xorFixedBytes {k : ℕ} (a b : FixedBytes k) : FixedBytes k :=
  fun i => xorByte (a i) (b i)

/-- XORing a fixed-length byte string with itself yields the all-zero `FixedBytes k`. -/
@[simp, scoped grind =] theorem xorFixedBytes_self {k : ℕ} (a : FixedBytes k) :
    xorFixedBytes a a = fun _ => 0 :=
  funext fun i => xorByte_self (a i)

/-- XORing a fixed-length byte string with all-zero bytes on the left leaves it unchanged. -/
@[simp, scoped grind =] theorem xorFixedBytes_zero_left {k : ℕ} (a : FixedBytes k) :
    xorFixedBytes (fun _ => 0) a = a :=
  funext fun i => xorByte_zero_left (a i)

/-- XORing a fixed-length byte string with all-zero bytes on the right leaves it unchanged. -/
@[simp, scoped grind =] theorem xorFixedBytes_zero_right {k : ℕ} (a : FixedBytes k) :
    xorFixedBytes a (fun _ => 0) = a :=
  funext fun i => xorByte_zero_right (a i)

/-- `xorFixedBytes` is commutative. -/
theorem xorFixedBytes_comm {k : ℕ} (a b : FixedBytes k) :
    xorFixedBytes a b = xorFixedBytes b a :=
  funext fun i => xorByte_comm (a i) (b i)

/-- `xorFixedBytes` is associative. -/
theorem xorFixedBytes_assoc {k : ℕ} (a b c : FixedBytes k) :
    xorFixedBytes (xorFixedBytes a b) c = xorFixedBytes a (xorFixedBytes b c) :=
  funext fun i => xorByte_assoc (a i) (b i) (c i)

/-- Right cancellation for `xorFixedBytes`. -/
@[simp, scoped grind =] theorem xorFixedBytes_cancel_right {k : ℕ} (a b : FixedBytes k) :
    xorFixedBytes (xorFixedBytes a b) b = a :=
  funext fun i => xorByte_cancel_right (a i) (b i)

/-- Left cancellation for `xorFixedBytes`. -/
@[simp, scoped grind =] theorem xorFixedBytes_cancel_left {k : ℕ} (a b : FixedBytes k) :
    xorFixedBytes a (xorFixedBytes a b) = b :=
  funext fun i => xorByte_cancel_left (a i) (b i)

end Cslib.Crypto
