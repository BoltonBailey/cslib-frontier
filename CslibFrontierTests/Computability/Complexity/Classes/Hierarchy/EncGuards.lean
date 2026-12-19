/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrowly scoped `import all` solely to verify bit-for-bit encoding invariance
-- of private `enc_structure` declarations against their former tuple layouts.
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime.Round
import all CslibFrontier.Computability.Complexity.Classes.Hierarchy.MachineGap
import all CslibFrontier.Computability.Complexity.Classes.TimeSpace.Nepomnjascii
import all CslibFrontier.Computability.Complexity.Classes.TimeSpace.PPSTSpeedup
import all CslibFrontier.Computability.Complexity.Classes.TimeSpace.Satisfiability

/-!
# Encoding-word regression tests for `Hierarchy` and `TimeSpace` internal records

Checked `rfl` equalities verifying that private `enc_structure` encodings agree bit-for-bit
with their former nested `encProd` tuple encodings.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.AdviceTimeRoundState

open Cslib.Complexity.AdviceTime Turing.MultiTapeTM

-- `encRoundState` agrees bit-for-bit with the former right-nested tuple encoding.
example (st : RoundState) :
    encRoundState st =
      encProd encBlockParams (encProd encBits (encProd (encList encBits) encBool))
        (st.params, st.pos, st.active, st.answer) := rfl

end CslibFrontierTests.AdviceTimeRoundState

namespace Turing.MultiTapeTM

example {α : Type} (encA : α ↪ List Bool) (a : α) (bound : ℕ) :
    encForallLtQuery α encA ⟨a, bound⟩ = encProd encA encNat (a, bound) := rfl

example {α : Type} (encA : α ↪ List Bool) (a : α) (bound idx : ℕ) (acc : Bool) :
    encForallLtState α encA ⟨⟨a, bound⟩, idx, acc⟩ =
      encProd (encProd encA encNat) (encProd encNat encBool) ((a, bound), (idx, acc)) := rfl

example (limit idx acc : ℕ) :
    encNatRecState ⟨limit, idx, acc⟩ =
      encProd encNat (encProd encNat encNat) (limit, (idx, acc)) := rfl

end Turing.MultiTapeTM

namespace Cslib.Complexity

open Turing.MultiTapeTM

example (descBits : List Bool) (bound : ℕ) (word : List Bool) :
    encHaltCall ⟨descBits, bound, word⟩ =
      encProd encBits (encProd encNat encBits) (descBits, (bound, word)) := rfl

example (descBits : List Bool) (bound : ℕ) (word : List Bool) :
    encHaltCallUnary ⟨descBits, bound, word⟩ =
      encProd encBits (encProd encUnary encBits) (descBits, (bound, word)) := rfl

example (descBits : List Bool) (low high : ℕ) :
    encGapDescCtx ⟨descBits, low, high⟩ =
      encProd encBits (encProd encNat encNat) (descBits, (low, high)) := rfl

example (len low high : ℕ) :
    encGapLenCtx ⟨len, low, high⟩ =
      encProd encNat (encProd encNat encNat) (len, (low, high)) := rfl

example (len floor : ℕ) :
    encGapFloorSpec ⟨len, floor⟩ = encProd encNat encNat (len, floor) := rfl

end Cslib.Complexity

namespace Cslib.Complexity

open _root_.Turing.MultiTapeTM

example (clk input lo hi : List Bool) (blockLen : ℕ) (witness : List Bool) :
    encNepEvalInput ⟨clk, input, lo, hi, blockLen, witness⟩ =
      encProd encBits (encProd encBits (encProd encBits (encProd encBits
        (encProd encUnary encBits))))
        (clk, (input, (lo, (hi, (blockLen, witness))))) := rfl

end Cslib.Complexity

namespace CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.PPSTSpeedupEnc

open Cslib.Complexity.PPST Turing.MultiTapeTM

example {k : ℕ} (x : ScanPrevQuery k) :
    encScanPrevQuery k x =
      encProd encNat (encProd (encPi encIntBin) (encList encBits))
        (x.target, x.base, x.stream) := rfl

example (x : TableLookupIn) :
    encTableLookupIn x =
      encProd encNat (encProd (encList encBits) (encList encBits))
        (x.target, x.idx, x.views) := rfl

example (x : ProviderLookupIn) :
    encProviderLookupIn x =
      encProd encNat (encProd (encList encBits)
        (encProd (encList encBits) (encProd (encList encBits) (encList encBits))))
        (x.target, x.jIdx, x.jViews, x.aIdx, x.aViews) := rfl

example (x : ExtractXWinIn) :
    encExtractXWinIn x =
      encProd encBits (encProd encNat encIntBin)
        (x.raw, x.blockWidth, x.blockIdx) := rfl

end CslibFrontierTests.Computability.Complexity.Classes.TimeSpace.PPSTSpeedupEnc

namespace Cslib.Complexity

open Turing.MultiTapeTM

example (x : LocatedBit) :
    encLocatedBit x =
      encProd encUnary (encProd encNat (encProd encNat encBool))
        (x.level, x.clauseIdx, x.bitPos, x.inBounds) := rfl

end Cslib.Complexity
