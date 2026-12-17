/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.KickTree.VarBitArrayRead
import CslibFrontier.Foundations.Data.Nat.Fields
import CslibFrontier.Tactic.UpdateSimp

/-!
# Frame Preservation and Region Non-Interference for Dynamic `VarBitArray` Removal

Develops the word- and bit-level framing infrastructure (`VBADisjoint`, `vbaOwnedWords`,
`VBAModifiesOnly`, `VBAWriteCtx`), region non-interference lemmas, and directory pack/decode
support toward `#5186`. The stage `Memory.FramedTriple` correctness-and-cost specifications for
the dynamic `VarBitArray` removal subroutines are deferred to a follow-up `#5186` step.

## Main definitions

* `VBADisjoint`: non-overlap between header words (`[base, base + 32)`), the three `AuxRegion`s,
  and the paged `SlotMeta` region.
* `vbaOwnedWords`: set of machine words owned by a dynamic `VarBitArray` instance `vp` (its global
  freelist header pair, three `AuxRegion`s, and the `SlotMeta` prefix up through instance
  `vp.instIdx`).
* `VBAModifiesOnly`: frontier-invariant word- and bit-level frame predicate over `vbaOwnedWords`
  and `vp`'s `[instIdx * maxPages, (instIdx + 1) * maxPages)` `SlotMeta` bit slice.
* `VBAWriteCtx`: combined `VBAEnv`, `VBADisjoint`, and frontier safety envelope.

## Main results

* `VBAModifiesOnly.refl`, `VBAModifiesOnly.trans`, `VBAWriteCtx.of_mod`: frame composition and
  context transport across `VBAModifiesOnly` transitions.
* `vba_readPacked_of_write_hdr`, `vba_readSlice_of_write_hdr`, `vba_hdr_of_write_aux`,
  `vba_readPacked_diff_aux`, `vba_aux1_of_write_scDir`,
  `vba_pageGOff_of_write_scDir`, `vba_scDir_of_write_aux1`,
  `vba_readSlice_of_write_aux`, `vba_hdr_of_write_slice`, `vba_readPacked_of_write_slice`,
  `vba_readSlice_of_write_slice_disjoint`: disjoint-region read/write non-interference across
  header, `AuxRegion`s, and `SlotMeta`.
* `scDir_pack_decode`: directory pack/decode lemma.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, Sections 4.1–4.2 and 5.1, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Section 1: Disjoint Footprint, `VBAModifiesOnly`, and `VBAWriteCtx` -/

/-- Non-overlap invariant among header words (`[base, base + 32)`), the three `AuxRegion`s
(`offAux`), and the paged `SlotMeta` region (`offMeta`). -/
@[expose] def VBADisjoint (w : ℕ) (vp : VBAParams) : Prop :=
  32 ≤ vp.offAux ∧
    32 ≤ vp.offMeta ∧
    (vp.offAux + 3 * vp.regWords ≤ vp.offMeta ∨
      vp.offMeta + (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / w + 2 ≤
        vp.offAux)

/-- Set of machine words owned by dynamic `VarBitArray` instance `vp`: per-instance global
freelist header `[base + 16 + 2 * instIdx, base + 18 + 2 * instIdx)`, three `AuxRegion`s
`[base + offAux, base + offAux + 3 * regWords)`, and the `SlotMeta` prefix up through instance
`vp.instIdx`. -/
@[expose] def vbaOwnedWords (vp : VBAParams) : Set ℕ :=
  Set.Ico (vp.frp.base + 16 + 2 * vp.instIdx) (vp.frp.base + 18 + 2 * vp.instIdx) ∪
    Set.Ico (vp.frp.base + vp.offAux) (vp.frp.base + vp.offAux + 3 * vp.regWords) ∪
    Set.Ico (vp.frp.base + vp.offMeta)
      (vp.frp.base + vp.offMeta +
        (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / vp.frp.w + 2)

/-- Frontier-invariant word- and bit-level frame predicate for dynamic `VarBitArray` updates on
`vp`: all words outside `vbaOwnedWords vp` and all `SlotMeta` bits outside instance `vp.instIdx`
(and outside `AuxRegion`s) are preserved. -/
@[expose] def VBAModifiesOnly (vp : VBAParams) (s s' : Memory.State) : Prop :=
  s'.frontier = s.frontier ∧
  (∀ a, a ∉ vbaOwnedWords vp → s'.mem a = s.mem a) ∧
  (∀ p, ¬(vp.instIdx * vp.maxPages * vbaPageBits vp.ell ≤ p ∧
      p < (vp.instIdx + 1) * vp.maxPages * vbaPageBits vp.ell) →
    ¬(vp.frp.base + vp.offAux ≤ vp.frp.base + vp.offMeta + p / vp.frp.w ∧
      vp.frp.base + vp.offMeta + p / vp.frp.w < vp.frp.base + vp.offAux + 3 * vp.regWords) →
    (s'.mem (vp.frp.base + vp.offMeta + p / vp.frp.w)).testBit (p % vp.frp.w) =
      (s.mem (vp.frp.base + vp.offMeta + p / vp.frp.w)).testBit (p % vp.frp.w))

/-- Combined `VBAEnv`, `VBADisjoint`, and frontier safety envelope for `VarBitArray` updates. -/
structure VBAWriteCtx (w : ℕ) (vp : VBAParams) (frontier : ℕ) : Prop where
  /-- Embedded Four-Russians and `VarBitArray` parameter envelope. -/
  env : VBAEnv w vp
  /-- Non-overlap among header words, `AuxRegion`s, and `SlotMeta`. -/
  disj : VBADisjoint w vp
  /-- The three `AuxRegion`s lie below `frontier`. -/
  haA : vp.frp.base + vp.offAux + 3 * vp.regWords ≤ frontier
  /-- Instance's `SlotMeta` slice lies below `frontier`. -/
  haM : vp.frp.base + vp.offMeta +
    (((vp.instIdx + 1) * vp.maxPages) * vbaPageBits vp.ell) / w + 2 ≤ frontier

/-- Reflexivity of `VBAModifiesOnly`. -/
theorem VBAModifiesOnly.refl (vp : VBAParams) (s : Memory.State) :
    VBAModifiesOnly vp s s :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Transitivity of `VBAModifiesOnly`. -/
theorem VBAModifiesOnly.trans {vp : VBAParams} {s₁ s₂ s₃ : Memory.State}
    (h12 : VBAModifiesOnly vp s₁ s₂) (h23 : VBAModifiesOnly vp s₂ s₃) :
    VBAModifiesOnly vp s₁ s₃ :=
  ⟨h23.1.trans h12.1,
    fun a ha => (h23.2.1 a ha).trans (h12.2.1 a ha),
    fun p hp hna => (h23.2.2 p hp hna).trans (h12.2.2 p hp hna)⟩

/-- Transport `VBAWriteCtx` across a `VBAModifiesOnly` transition. -/
theorem VBAWriteCtx.of_mod {w : ℕ} {vp : VBAParams} {s s₁ : Memory.State}
    (hctx : VBAWriteCtx w vp s.frontier) (hmod : VBAModifiesOnly vp s s₁) :
    VBAWriteCtx w vp s₁.frontier :=
  hmod.1.symm ▸ hctx

/-! ## Section 2: Region Non-Interference Lemmas -/

/-- Updating a per-instance global freelist header word preserves every packed read in all three
`AuxRegion`s. -/
theorem vba_readPacked_of_write_hdr {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    (hdisj : VBADisjoint vp.frp.w vp) {off val r k idx : ℕ} (hoff : off < 2) (mem : ℕ → ℕ) :
    readPacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w
        (Function.update mem (vp.frp.base + 16 + 2 * vp.instIdx + off) val) idx =
      readPacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w mem idx := by
  have hiI := henv.instIdx_lt
  have h32 := hdisj.1
  exact readPacked_update_outside henv.w_pos (Nat.lt_succ_self idx) (Or.inl (by omega))

/-- Updating a per-instance global freelist header word preserves `vbaReadPageSlice`. -/
theorem vba_readSlice_of_write_hdr {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    (hdisj : VBADisjoint vp.frp.w vp) {off val gOff bitOff len : ℕ} (hoff : off < 2)
    (mem : ℕ → ℕ) :
    vbaReadPageSlice vp (Function.update mem (vp.frp.base + 16 + 2 * vp.instIdx + off) val)
        (vp.instIdx * vp.maxPages + gOff) bitOff len =
      vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages + gOff) bitOff len := by
  have hiI := henv.instIdx_lt
  have h32 := hdisj.2.1
  exact readBitSlice_congr (by update_simp) (by update_simp)

/-- Writing inside any `AuxRegion` preserves both per-instance header words. -/
theorem vba_hdr_of_write_aux {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    (hdisj : VBADisjoint vp.frp.w vp) {r k idx val off : ℕ} (hoff : off < 2) (mem : ℕ → ℕ) :
    writePacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w mem idx val
        (vp.frp.base + 16 + 2 * vp.instIdx + off) =
      mem (vp.frp.base + 16 + 2 * vp.instIdx + off) := by
  have hiI := henv.instIdx_lt
  have h32 := hdisj.1
  exact writePacked_outside henv.w_pos mem (Nat.lt_succ_self idx) val (by omega)

/-- Writing to `AuxRegion r₁` preserves packed reads in any distinct `AuxRegion r₂ ≠ r₁`. -/
theorem vba_readPacked_diff_aux {vp : VBAParams} (hw : 0 < vp.frp.w) {r₁ r₂ : ℕ}
    (hne : r₁ ≠ r₂) {N₁ k₁ idx₁ val N₂ k₂ idx₂ : ℕ} (h1 : idx₁ < N₁)
    (hpw1 : packedWords N₁ k₁ vp.frp.w ≤ vp.regWords) (h2 : idx₂ < N₂)
    (hpw2 : packedWords N₂ k₂ vp.frp.w ≤ vp.regWords) (mem : ℕ → ℕ) :
    readPacked (vp.frp.base + vp.offAux + r₂ * vp.regWords) k₂ vp.frp.w
        (writePacked (vp.frp.base + vp.offAux + r₁ * vp.regWords) k₁ vp.frp.w mem idx₁ val)
        idx₂ =
      readPacked (vp.frp.base + vp.offAux + r₂ * vp.regWords) k₂ vp.frp.w mem idx₂ := by
  refine readPacked_writePacked_disjoint hw h2 h1 ?_
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inr (by stride_omega)
  · exact Or.inl (by stride_omega)

/-- Writing to `vbaScDir` (`Aux0`) preserves `vbaAux1` (`Aux1`). -/
theorem vba_aux1_of_write_scDir {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    {sc val idx : ℕ} (hsc : sc < vbaNumSc vp) (mem : ℕ → ℕ) :
    vbaAux1 vp (writePacked (vp.frp.base + vp.offAux) (8 * vp.ell) vp.frp.w mem sc val) idx =
      vbaAux1 vp mem idx := by
  have hdir := henv.dir_le_reg
  exact readPacked_writePacked_disjoint henv.w_pos (Nat.lt_succ_self idx) hsc (Or.inr (by omega))

/-- Writing to `vbaScDir` (`Aux0`) preserves `vbaPageGOff` (`Aux2`). -/
theorem vba_pageGOff_of_write_scDir {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    {sc val fc lp : ℕ} (hsc : sc < vbaNumSc vp) (mem : ℕ → ℕ) :
    vbaPageGOff vp (writePacked (vp.frp.base + vp.offAux) (8 * vp.ell) vp.frp.w mem sc val) fc
        lp =
      vbaPageGOff vp mem fc lp := by
  have hdir := henv.dir_le_reg
  exact readPacked_writePacked_disjoint henv.w_pos (Nat.lt_succ_self _) hsc (Or.inr (by omega))

/-- Writing to `Aux1` preserves `vbaScDir` (`Aux0`). -/
theorem vba_scDir_of_write_aux1 {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    {idx val sc : ℕ} (hsc : sc < vbaNumSc vp) (mem : ℕ → ℕ) :
    vbaScDir vp (writePacked (vp.frp.base + vp.offAux + vp.regWords) (10 * vp.ell) vp.frp.w mem
        idx val) sc =
      vbaScDir vp mem sc := by
  have hdir := henv.dir_le_reg
  exact readPacked_writePacked_disjoint henv.w_pos hsc (Nat.lt_succ_self idx) (Or.inl (by omega))

private theorem vba_aux_meta_word_ne {vp : VBAParams} (hw : 0 < vp.frp.w)
    (hdisj : VBADisjoint vp.frp.w vp) {r N k a gOff bitOff d : ℕ} (hr : r ≤ 2)
    (hpw : packedWords N k vp.frp.w ≤ vp.regWords) (hg : gOff < vp.maxPages)
    (hb : bitOff ≤ vbaPageBits vp.ell)
    (ha : vp.frp.base + vp.offAux + r * vp.regWords ≤ a ∧
      a < vp.frp.base + vp.offAux + r * vp.regWords + packedWords N k vp.frp.w)
    (hd : d < 2) : vp.frp.base + vp.offMeta +
      pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff) bitOff +
        d ≠ a := by
  have hdiv := pageSliceWordOff_page_le hw (instIdx := vp.instIdx) hg hb
  have hle : r * vp.regWords + vp.regWords ≤ 3 * vp.regWords := by stride_omega
  rcases hdisj.2.2 with h | h
  · omega
  · omega

/-- Writing inside any `AuxRegion` preserves `vbaReadPageSlice`. -/
theorem vba_readSlice_of_write_aux {vp : VBAParams} (hw : 0 < vp.frp.w)
    (hdisj : VBADisjoint vp.frp.w vp) {r N k idx val gOff bitOff len : ℕ} (hr : r ≤ 2)
    (hidx : idx < N) (hpw : packedWords N k vp.frp.w ≤ vp.regWords) (hg : gOff < vp.maxPages)
    (hb : bitOff ≤ vbaPageBits vp.ell) (mem : ℕ → ℕ) :
    vbaReadPageSlice vp (writePacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w mem idx
        val) (vp.instIdx * vp.maxPages + gOff) bitOff len =
      vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages + gOff) bitOff len :=
  readBitSlice_congr
    (writePacked_outside hw mem hidx val fun ha =>
      (vba_aux_meta_word_ne hw hdisj hr hpw hg hb ha (d := 0) (by decide)).symm (Nat.add_zero _))
    (writePacked_outside hw mem hidx val fun ha =>
      (vba_aux_meta_word_ne hw hdisj hr hpw hg hb ha (d := 1) (by decide)).symm rfl)

/-- Writing a `SlotMeta` slice preserves both per-instance header words. -/
theorem vba_hdr_of_write_slice {vp : VBAParams} (henv : VBAEnv vp.frp.w vp)
    (hdisj : VBADisjoint vp.frp.w vp) {gOff bitOff len val off : ℕ} (hoff : off < 2)
    (mem : ℕ → ℕ) :
    writeBitSlice (vp.frp.base + vp.offMeta)
        (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff) bitOff)
        (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff) bitOff)
        len vp.frp.w mem val (vp.frp.base + 16 + 2 * vp.instIdx + off) =
      mem (vp.frp.base + 16 + 2 * vp.instIdx + off) := by
  have hiI := henv.instIdx_lt
  have h32 := hdisj.2.1
  exact writeBitSlice_outside (by omega) (by omega)

/-- Writing a `SlotMeta` slice preserves packed reads in all three `AuxRegion`s. -/
theorem vba_readPacked_of_write_slice {vp : VBAParams} (hw : 0 < vp.frp.w)
    (hdisj : VBADisjoint vp.frp.w vp) {gOff bitOff len val r N k idx : ℕ} (hg : gOff < vp.maxPages)
    (hb : bitOff ≤ vbaPageBits vp.ell) (hr : r ≤ 2) (hidx : idx < N)
    (hpw : packedWords N k vp.frp.w ≤ vp.regWords) (mem : ℕ → ℕ) :
    readPacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w
        (writeBitSlice (vp.frp.base + vp.offMeta)
          (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff) bitOff)
          (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + gOff) bitOff)
          len vp.frp.w mem val) idx =
      readPacked (vp.frp.base + vp.offAux + r * vp.regWords) k vp.frp.w mem idx := by
  refine readPacked_congr hw (fun _ ha => writeBitSlice_outside ?_ ?_) hidx
  · exact (Nat.add_zero _ ▸
      vba_aux_meta_word_ne hw hdisj hr hpw hg hb ha (d := 0) (by decide)).symm
  · exact (vba_aux_meta_word_ne hw hdisj hr hpw hg hb ha (d := 1) (by decide)).symm

/-- Writing a `SlotMeta` slice at `(g₂, b₂, len₂)` preserves `vbaReadPageSlice` at `(g₁, b₁, len₁)`
whenever the two slices occupy different pages or disjoint bit ranges within the same page. -/
theorem vba_readSlice_of_write_slice_disjoint {vp : VBAParams} (hw : 0 < vp.frp.w)
    {g₁ g₂ b₁ len₁ b₂ len₂ val : ℕ}
    (hdisj : g₁ ≠ g₂ ∨ b₁ + len₁ ≤ b₂ ∨ b₂ + len₂ ≤ b₁)
    (hb₁ : b₁ + len₁ ≤ vbaPageBits vp.ell) (hb₂ : b₂ + len₂ ≤ vbaPageBits vp.ell)
    (mem : ℕ → ℕ) :
    vbaReadPageSlice vp
        (writeBitSlice (vp.frp.base + vp.offMeta)
          (pageSliceWordOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + g₂) b₂)
          (pageSliceBitOff vp.frp.w (vbaPageBits vp.ell) (vp.instIdx * vp.maxPages + g₂) b₂)
          len₂ vp.frp.w mem val)
        (vp.instIdx * vp.maxPages + g₁) b₁ len₁ =
      vbaReadPageSlice vp mem (vp.instIdx * vp.maxPages + g₁) b₁ len₁ := by
  have hbo₁ := (pageSliceBitOff_eq_mod hw (vbaPageBits vp.ell)
    (vp.instIdx * vp.maxPages + g₁) b₁).symm ▸ Nat.mod_lt _ hw
  have hbo₂ := (pageSliceBitOff_eq_mod hw (vbaPageBits vp.ell)
    (vp.instIdx * vp.maxPages + g₂) b₂).symm ▸ Nat.mod_lt _ hw
  refine readBitSlice_writeBitSlice_of_disjoint hbo₂ hbo₁ ?_ mem val
  rw [pageSliceWordOff_mul_add_bitOff, pageSliceWordOff_mul_add_bitOff]
  by_cases hgg : g₁ = g₂
  · subst hgg
    rcases hdisj.resolve_left (not_not.mpr rfl) with h1 | h2
    · right
      omega
    · left
      omega
  · rcases lt_or_gt_of_ne hgg with h1 | h2
    · have hlt : vp.instIdx * vp.maxPages + g₁ < vp.instIdx * vp.maxPages + g₂ := by omega
      exact Or.inr (by stride_omega)
    · have hlt : vp.instIdx * vp.maxPages + g₂ < vp.instIdx * vp.maxPages + g₁ := by omega
      exact Or.inl (by stride_omega)

/-! ## Section 3: Directory Pack/Decode Helpers -/

/-- Bound and decode a 3-field `vbaScDir` word `c + lp * 2 ^ ell + sl * 2 ^ (5 * ell)`. -/
theorem scDir_pack_decode {ell c lp sl : ℕ}
    (hc : c < 2 ^ ell) (hlp : lp < vbaPLocal ell) (hsl : sl < vbaPageBits ell) :
    let h := c + lp * 2 ^ ell + sl * 2 ^ (5 * ell)
    h < 2 ^ (8 * ell) ∧
      h % 2 ^ ell = c ∧
      (h / 2 ^ ell) % vbaPLocal ell = lp ∧
      (h / 2 ^ (5 * ell)) % vbaPageBits ell = sl := by
  intro h
  have hlow_lt : c + lp * 2 ^ ell < 2 ^ (5 * ell) := vbaScDir_low_lt hc hlp
  have hh_lt : h < 2 ^ (8 * ell) := by
    dsimp only [h]
    rw [show 8 * ell = 5 * ell + 3 * ell by omega, Nat.mul_comm sl]
    exact Nat.add_two_pow_mul_lt hlow_lt hsl
  have hrew : h = c + (lp + sl * 2 ^ (4 * ell)) * 2 ^ ell := by
    dsimp only [h]
    rw [show 5 * ell = ell + 4 * ell by omega, Nat.pow_add, Nat.add_assoc,
      ← Nat.mul_assoc, Nat.mul_right_comm sl (2 ^ ell) (2 ^ (4 * ell)), ← Nat.add_mul]
  have hmod_c : h % 2 ^ ell = c := by
    rw [hrew, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
  obtain ⟨hdiv_e, hdiv_5⟩ := vbaScDir_unpack_eq (sl := sl) hc hlp
  refine ⟨hh_lt, hmod_c, hdiv_e, ?_⟩
  rw [hdiv_5, Nat.mod_eq_of_lt hsl]

end Cslib.DataStructure.Dictionary.WordRAM.KickTree
end
