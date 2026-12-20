/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Uses `import all` solely to verify the bit-for-bit encoding layout of the private
-- `enc_structure` definition `encUGState` in
-- `CslibFrontier.Computability.PCP.Approximation.UniqueGames.Complexity`.
import all CslibFrontier.Computability.PCP.Approximation.UniqueGames.Complexity

/-!
# Encoding layout test for `UniqueGames.Complexity`

Checks that the private `enc_structure` definition `encUGState` over `State` matches its
right-nested `encProd` encoding bit-for-bit by `rfl`.
-/

namespace CslibFrontierTests.Computability.PCP.UniqueGamesComplexityEnc

open Cslib.Complexity.UniqueGames.Propagation Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM

example (L : ℕ) (S : State (Fin L)) :
    encUGState L S =
      encProd (encUGTable L) (encProd (encUGCand L) (encProd encUGVerts encUGVerts))
        (S.table, S.cand, S.stack, S.comp) :=
  rfl

end CslibFrontierTests.Computability.PCP.UniqueGamesComplexityEnc
