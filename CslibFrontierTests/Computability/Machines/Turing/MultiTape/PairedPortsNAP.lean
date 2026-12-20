/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance of the private
-- `PairedPortsLogSpace` `NAP` `enc_structure` migration without exposing private declarations.
import all CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.FairCoin.PairedPortsLogSpace

/-!
# Encoding-word regression test for private `ConfigurationGraph.NAP`

Checks by `rfl` that `encNAP` (declared via `private enc_structure`) agrees bit-for-bit with the
former right-nested `encProd encNat (encProd encNat encNat)` tuple encoding.
-/

namespace CslibFrontierTests.PairedPortsNAP

open Turing.MultiTapePTM.ConfigurationGraph Turing.MultiTapeTM

-- `encNAP` agrees bit-for-bit with the former right-nested tuple encoding.
example (z : NAP) :
    encNAP z = encProd encNat (encProd encNat encNat) (z.len, z.id, z.port) := rfl

end CslibFrontierTests.PairedPortsNAP
