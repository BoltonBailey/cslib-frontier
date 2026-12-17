/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.SimStep

/-!
# Encoding Layout Tests for `CRSCommitment.SimStep`

Checked `rfl` equality verifying that the `enc_structure` definition `encSimTag` (`SimTag`)
in `CslibFrontier.Crypto.Protocols.UC.Constructions.CRSCommitment.SimStep` agrees bit-for-bit with
the former nested `encProd` tag encoding.
-/

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM CRSCommitmentInternal

example (t : SimTag) :
    encSimTag t =
      encProd (encFinite (Finset (Fin 2)))
        (encProd (encFinite QShape) (encProd encBool (encFinite RecShape)))
        (t.corrupted, t.qShape, t.hasCommit, t.recShape) := rfl

end Cslib.Crypto.Protocols.UC
