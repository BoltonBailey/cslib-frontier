/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRemoveStep

/-!
# Concrete Non-Vacuity Tests for `VarBitArrayRemoveStep`

Plain `public import` test unpacking `VBAPre.exists_witness` at `w = 266369` to inhabit
`VBAWriteCtx 266369 vp s.frontier`, `Memory.WellFormed 266369 s`, and `VBAWriteCtx.of_mod` along
`VBAModifiesOnly.refl`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeVarBitArrayRemoveStep

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.KickTree

/-- Closed witness inhabiting `VBAWriteCtx`, `Memory.WellFormed`, and frame preservation at
`w = 266369`. -/
example : ∃ (vp : VBAParams) (s : Memory.State),
    VBAWriteCtx 266369 vp s.frontier ∧ Memory.WellFormed 266369 s ∧ 65 ≤ vp.ell := by
  obtain ⟨vp, s, ⟨henv, _, hfrA, hfrM⟩, hwf, h32, hmeta⟩ := VBAPre.exists_witness
  have hctx : VBAWriteCtx 266369 vp s.frontier :=
    ⟨henv, ⟨by omega, by omega, Or.inl hmeta.ge⟩, hfrA, hfrM⟩
  exact ⟨vp, s, hctx.of_mod (VBAModifiesOnly.refl vp s), hwf, henv.ell_ge⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeVarBitArrayRemoveStep
