/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma

/-!
# Bounded-length byte strings

This module supplies `Cslib.Crypto.BoundedBytes maxLen`, the finite nonempty type of byte strings
of length at most `maxLen`, together with its equivalence to the finite dependent sum
`Σ k : Fin (maxLen + 1), FixedBytes k.val`. It bridges variable-length framed byte strings to
finite-type cryptographic domains (such as `Cslib.Crypto.PRF.advantage` and multi-stage key
schedules in `CslibFrontier.Crypto.Primitives.KDF.KeySchedule`).

## Main definitions

* `Cslib.Crypto.BoundedBytes`: byte lists of length at most `maxLen`.
* `Cslib.Crypto.boundedBytesEquiv`: equivalence identifying `BoundedBytes maxLen` with
  `Σ k : Fin (maxLen + 1), FixedBytes k.val`, inducing its `Fintype` instance.

## Main results

* `Cslib.Crypto.BoundedBytes.ext`: extensionality on underlying byte lists.
* `Cslib.Crypto.BoundedBytes.length_bytes_le`: length upper bound `x.bytes.length ≤ maxLen`.

## References

This is general byte-string infrastructure rather than a formalization of an external result.
-/

public section

namespace Cslib.Crypto

/-- Byte lists of length at most `maxLen`, forming a finite nonempty byte-string domain for
variable-length framed inputs. -/
structure BoundedBytes (maxLen : ℕ) where
  /-- The underlying byte string. -/
  bytes : List Byte
  /-- Upper bound on the byte length. -/
  length_le : bytes.length ≤ maxLen
  deriving DecidableEq

/-- Extensionality for `BoundedBytes`. -/
@[ext] theorem BoundedBytes.ext {maxLen : ℕ} {x y : BoundedBytes maxLen}
    (h : x.bytes = y.bytes) : x = y := by
  cases x
  cases y
  cases h
  rfl

/-- Length upper bound for a `BoundedBytes` value. -/
theorem BoundedBytes.length_bytes_le {maxLen : ℕ} (x : BoundedBytes maxLen) :
    x.bytes.length ≤ maxLen := x.length_le

scoped grind_pattern BoundedBytes.length_bytes_le => x.bytes.length

instance (maxLen : ℕ) : Nonempty (BoundedBytes maxLen) :=
  ⟨⟨[], Nat.zero_le maxLen⟩⟩

private theorem fixedBytes_ofListExact_toList_heq {k m : ℕ} (fb : FixedBytes k)
    (h : fb.toList.length = m) (hm : m = k) :
    HEq (FixedBytes.ofListExact fb.toList h) fb := by
  subst hm
  apply heq_of_eq
  apply List.ofFn_injective
  exact FixedBytes.toList_ofListExact fb.toList h

/-- Equivalence identifying `BoundedBytes maxLen` with the finite dependent sum of fixed-length
byte arrays of length `0, 1, ..., maxLen`. -/
@[expose] def boundedBytesEquiv (maxLen : ℕ) :
    BoundedBytes maxLen ≃ Σ k : Fin (maxLen + 1), FixedBytes k.val where
  toFun b :=
    ⟨⟨b.bytes.length, Nat.lt_succ_of_le b.length_bytes_le⟩, FixedBytes.ofListExact b.bytes rfl⟩
  invFun p := ⟨p.2.toList, by
    rw [FixedBytes.length_toList]
    exact Nat.le_of_lt_succ p.1.isLt⟩
  left_inv b := by
    apply BoundedBytes.ext
    exact FixedBytes.toList_ofListExact b.bytes rfl
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, fb⟩
    have hlen : fb.toList.length = k := FixedBytes.length_toList fb
    refine Sigma.ext (Fin.ext hlen) ?_
    exact fixedBytes_ofListExact_toList_heq fb rfl hlen

noncomputable instance (maxLen : ℕ) : Fintype (BoundedBytes maxLen) :=
  Fintype.ofEquiv _ (boundedBytesEquiv maxLen).symm

private example :
    let x : BoundedBytes 2 := ⟨[0x01, 0x02], by decide⟩
    (boundedBytesEquiv 2).symm (boundedBytesEquiv 2 x) = x :=
  (boundedBytesEquiv 2).symm_apply_apply _

end Cslib.Crypto
