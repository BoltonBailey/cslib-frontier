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
`VBAWriteCtx 266369 vp s.frontier`, `Memory.WellFormed 266369 s`,
`vbaFreeGlobalPageGenProg_framedTriple`, and `vbaReadTailInfoGenProg_framedTriple`.
-/

public section

namespace CslibFrontierTests.DataStructure.WordRAM.KickTreeVarBitArrayRemoveStep

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.KickTree

/-- Closed witness inhabiting `VBAWriteCtx` and exercising
`vbaFreeGlobalPageGenProg_framedTriple` and `vbaReadTailInfoGenProg_framedTriple` at
`w = 266369`. -/
example : ∃ (vp : VBAParams) (s s₁ : Memory.State),
    VBAWriteCtx 266369 vp s.frontier ∧ Memory.WellFormed 266369 s ∧
    Memory.FramedTriple 266369 s
      (vbaFreeGlobalPageGenProg
        ⟨vp.frp.base + 16 + 2 * vp.instIdx, vp.frp.base + vp.offMeta,
          vp.frp.w, vbaPageBits vp.ell, vp.instIdx * vp.maxPages, vp.maxPages,
          vbaPtrBits vp, 0⟩)
      6 (vbaOwnedWords vp) (fun _ s' => VBAModifiesOnly vp s s') ∧
    Memory.FramedTriple 266369 s₁
      (vbaReadTailInfoGenProg
        ⟨vp.frp.base, vp.offAux, vp.regWords, vp.offMeta, vp.frp.w, vp.frp.b, vp.ell,
          vp.numCubbies, vp.instIdx, vp.maxPages, 0, 1⟩)
      6 ∅ (fun res s' => s' = s₁ ∧ res = ((1, 0), (0, 0))) := by
  obtain ⟨vp, s, ⟨henv, _, hfrA, hfrM⟩, hwf, h32, hmeta, hmp, hnc⟩ := VBAPre.exists_witness
  have hctx : VBAWriteCtx 266369 vp s.frontier :=
    ⟨henv, ⟨by omega, by omega, Or.inl hmeta.ge⟩, hfrA, hfrM⟩
  have hctxW : VBAWriteCtx vp.frp.w vp s.frontier := henv.w_eq.symm ▸ hctx
  have hwfW : Memory.WellFormed vp.frp.w s := henv.w_eq.symm ▸ hwf
  let m₁ := writePacked (vp.frp.base + vp.offAux + vp.regWords) (10 * vp.ell) vp.frp.w
    (fun _ => 0) 2 1
  let s₁ : Memory.State := ⟨m₁, s.frontier⟩
  refine ⟨vp, s, s₁, hctx, hwf, ?_, ?_⟩
  · have hfree := (vbaFreeGlobalPageGenProg_framedTriple (s := s) hctxW hwfW hmp).mono le_rfl
      fun _ _ h => h.1
    rwa [← henv.w_eq]
  have hctx₁ : VBAWriteCtx vp.frp.w vp s₁.frontier := hctxW
  have hell := henv.ell_ge
  have h1_lt6 : 1 < 2 ^ (6 * vp.ell) := Nat.one_lt_two_pow (by omega)
  have h1_lt10 : 1 < 2 ^ (10 * vp.ell) := Nat.one_lt_two_pow (by omega)
  have haux2 : vbaAux1 vp s₁.mem (0 * (2 * vbaPLocal vp.ell) + 1 + 1) = 1 := by
    simpa only [Nat.zero_mul, Nat.zero_add] using
      readPacked_writePacked_self _ _ _ _ 2 h1_lt10
  have hcnt_pos : 0 < vbaAux1 vp s₁.mem (0 * (2 * vbaPLocal vp.ell) + 1 + 1) %
      2 ^ (6 * vp.ell) := by
    rw [haux2, Nat.mod_eq_of_lt h1_lt6]
    exact Nat.one_pos
  have h2_lt : 2 < vp.numCubbies * (2 * vbaPLocal vp.ell) :=
    (by decide : 2 < 1 * (2 * 4)).trans_le (Nat.mul_le_mul hnc
      (Nat.mul_le_mul_left 2 ((by decide : 4 ≤ 2 ^ 2).trans
        (Nat.pow_le_pow_right Nat.two_pos (by omega)))))
  have h0_lt : 0 < vp.numCubbies * vbaPLocal vp.ell :=
    Nat.mul_pos hnc (Nat.two_pow_pos _)
  have hgOff0 : vbaPageGOff vp s₁.mem 0 0 = 0 := by
    dsimp only [vbaPageGOff, s₁, m₁]
    have hdiff := vba_readPacked_diff_aux henv.w_pos (r₁ := 1) (r₂ := 2) (val := 1) (by decide)
      h2_lt hctx₁.env.aux1_le_reg h0_lt hctx₁.env.pgoff_le_reg (fun _ => 0)
    rw [Nat.one_mul] at hdiff
    rw [Nat.zero_mul, Nat.zero_add]
    exact hdiff.trans (readPacked_zero rfl rfl)
  have htg_lt : vbaPageGOff vp s₁.mem 0
      (vbaAux1 vp s₁.mem (0 * (2 * vbaPLocal vp.ell) + 1 + 1) / 2 ^ (6 * vp.ell)) <
      vp.maxPages := by
    rw [haux2, Nat.div_eq_of_lt h1_lt6, hgOff0]
    exact hmp
  have hrt := vbaReadTailInfoGenProg_framedTriple (s := s₁) hctx₁ hnc le_rfl
    (Nat.le_add_left 1 _) hcnt_pos htg_lt
  rw [← henv.w_eq]
  exact hrt.mono le_rfl fun _ _ h => ⟨h.1, by
    rw [h.2, haux2, Nat.mod_eq_of_lt h1_lt6, Nat.div_eq_of_lt h1_lt6, hgOff0]
    have hslice0 := vba_readSlice_of_write_aux henv.w_pos hctx₁.disj (r := 1) (val := 1)
      (len := vbaSlabBits vp.ell 1) (by decide) h2_lt hctx₁.env.aux1_le_reg hmp (Nat.zero_le _)
      (fun _ => 0)
    rw [Nat.one_mul] at hslice0
    dsimp only [s₁, m₁]
    rw [Nat.sub_self, Nat.zero_mod, Nat.zero_mul, hslice0]
    dsimp only [vbaReadPageSlice]
    rw [readBitSlice_zero rfl rfl]⟩

end CslibFrontierTests.DataStructure.WordRAM.KickTreeVarBitArrayRemoveStep
