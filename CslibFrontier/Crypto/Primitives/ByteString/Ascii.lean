/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString

/-!
# ASCII label encoding over `Cslib.Crypto.Byte`

This lightweight module provides `Cslib.Crypto.asciiBytes`, converting ASCII protocol labels and
ciphersuite identifiers into `List Cslib.Crypto.Byte` without coupling protocol specifications to
one another.

## Main definitions

* `Cslib.Crypto.asciiBytes`: map each character of a `String` to its low 8-bit `Cslib.Crypto.Byte`.
-/

public section

namespace Cslib.Crypto

/-- Encode an ASCII label string as a list of `Cslib.Crypto.Byte`, taking each character code
modulo `256`. Intended for ASCII protocol labels and ciphersuite identifiers. -/
@[expose] def asciiBytes (s : String) : List Byte :=
  s.toList.map fun c => ⟨c.toNat % 256, Nat.mod_lt _ (by decide)⟩

end Cslib.Crypto
