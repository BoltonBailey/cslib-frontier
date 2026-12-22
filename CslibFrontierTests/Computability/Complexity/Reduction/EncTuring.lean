/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
import CslibFrontier.Computability.Complexity.Reduction.EncTuring

/-! # Tests for polynomial-time Turing reductions between general encoded functions -/

namespace CslibFrontierTests.Computability.Complexity.Reduction.EncTuring

open Cslib.Complexity Turing.MultiTapeTM

-- `delimCode encBits` separates bitstrings that differ only in trailing `false` bits.
example : delimCode encBits [true] ≠ delimCode encBits [true, false] :=
  fun h => by simpa using delimCode_injective encBits h

example : (delimCode encBits [false, false]).size = 3 :=
  size_delimCode encBits [false, false]

-- Concrete rational function reduction and collapse back to `ComputableInPolyTime`.
example : ComputableInPolyTime (fun q : ℚ => q + 1) encRat encRat := by
  have hred : EncTuringReducible encRat encRat encRat encRat (fun q => q + 1) id :=
    EncTuringReducible.of_batchRatBits (fun q => [q]) (fun q => (encRat q).length)
      (fun p => p.2.headD 0 + 1) (by fun_prop)
      (ComputableInPolyTime.encoding_length encRat) (by fun_prop)
      (fun q q' hq' => by rw [List.mem_singleton.mp hq']; exact le_rfl)
      fun q => rfl
  exact hred.computableInPolyTime_of_decoder Decoder.rat ComputableInPolyTime.id'

end CslibFrontierTests.Computability.Complexity.Reduction.EncTuring
