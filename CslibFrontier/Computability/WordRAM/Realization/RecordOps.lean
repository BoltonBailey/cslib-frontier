/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.ArrayOps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega

/-!
# Fixed-stride record arrays and three-way concatenation

This module provides:

1. `HoldsRecords`: a fixed-stride record-array representation predicate over raw RAM memory,
   together with framing (`HoldsRecords.congr`, `HoldsRecords.of_modifies_disjoint`), slicing
   (`HoldsRecords.append_iff`), and `Memory.copy`-based record copying (`HoldsRecords.copy`).
2. `FramedTriple.frame_empty_of_ge_frontier`: shrinks a `Memory.FramedTriple`'s modification set
   to `∅` whenever all modified addresses lie at or above `s.frontier`.
3. `concatRecordsProg`: three-way dirty concatenation of fixed-stride record slices.

## Main definitions

* `HoldsRecords`: `rows.length` records of width `stride` stored consecutively at `base`.
* `ConcatRecordsArgs`, `concatRecordsArgsWords`, `concatRecordsProg`: concatenate three
  stride-`stride` record arrays into a freshly allocated dirty block.

## Main results

* `HoldsRecords.of_modifies_disjoint`, `HoldsRecords.singleton`, `HoldsRecords.append_iff`,
  `HoldsRecords.copy`:
  framing, single records, concatenation, and copy transport for fixed-stride record arrays.
* `Cslib.DataStructure.Memory.FramedTriple.frame_empty_of_ge_frontier`: frontier-disjoint frame
  reduction to `S = ∅`.
* `concatRecordsProg_spec`, `realizes_concatRecordsProg`: framed specification and
  `Realizes .exact` (`work = 0`) certificate for `concatRecordsProg`.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure

/-! ## Fixed-stride record arrays (`HoldsRecords`) -/

/-- Memory `mem` stores `rows.length` consecutive fixed-stride records of width `stride`
starting at `base`. -/
@[expose] def HoldsRecords (stride base : ℕ) (rows : List (Fin stride → ℕ)) (mem : ℕ → ℕ) : Prop :=
  ∀ i (hi : i < rows.length) (j : Fin stride), mem (base + stride * i + j.val) = rows[i] j

namespace HoldsRecords

/-- An empty list of records holds trivially at any base and stride. -/
theorem nil (stride base : ℕ) (mem : ℕ → ℕ) : HoldsRecords stride base [] mem :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

/-- Congruence for `HoldsRecords` over `[base, base + stride * rows.length)`. -/
theorem congr {stride base : ℕ} {rows : List (Fin stride → ℕ)} {m₁ m₂ : ℕ → ℕ}
    (heq : ∀ a, base ≤ a → a < base + stride * rows.length → m₂ a = m₁ a)
    (h : HoldsRecords stride base rows m₁) : HoldsRecords stride base rows m₂ :=
  fun i hi j =>
    (heq (base + stride * i + j.val) (by omega) (by stride_omega [j.isLt])).trans (h i hi j)

/-- A `HoldsRecords` predicate on an allocated block disjoint from `S` survives
`Memory.Modifies S s s'`. -/
theorem of_modifies_disjoint {stride base : ℕ} {rows : List (Fin stride → ℕ)}
    {S : Set ℕ} {s s' : Memory.State}
    (hb : (Block.mk base (stride * rows.length)).Allocated s)
    (hh : HoldsRecords stride base rows s.mem) (hmod : Memory.Modifies S s s')
    (hdisj : Disjoint S (Set.Ico base (base + stride * rows.length))) :
    HoldsRecords stride base rows s'.mem :=
  hh.congr fun a hlo hhi =>
    Block.mem_eq_of_modifies_disjoint hb hmod hdisj a ⟨hlo, hhi⟩

/-- A single record `r` is stored at `base` when its words are. -/
theorem singleton {stride base : ℕ} {r : Fin stride → ℕ} {mem : ℕ → ℕ}
    (h : ∀ j : Fin stride, mem (base + j.val) = r j) : HoldsRecords stride base [r] mem := by
  intro i hi j
  obtain rfl : i = 0 := by simpa using hi
  simpa using h j

/-- Concatenating two consecutive `HoldsRecords` slices into one `rows₁ ++ rows₂` slice. -/
theorem append_iff {stride base : ℕ} {rows₁ rows₂ : List (Fin stride → ℕ)} {mem : ℕ → ℕ} :
    HoldsRecords stride base (rows₁ ++ rows₂) mem ↔
      HoldsRecords stride base rows₁ mem ∧
      HoldsRecords stride (base + stride * rows₁.length) rows₂ mem := by
  constructor
  · intro h
    refine ⟨fun i hi j => ?_, fun k hk j => ?_⟩
    · have hi' : i < (rows₁ ++ rows₂).length := by grind
      simpa only [List.getElem_append_left hi] using h i hi' j
    · have hidx : base + stride * rows₁.length + stride * k + j.val =
          base + stride * (k + rows₁.length) + j.val := by
        grind [Nat.mul_add]
      rw [hidx, h (k + rows₁.length) (by grind) j, List.getElem_append_right' rows₁ hk]
  · rintro ⟨h₁, h₂⟩ i hi j
    by_cases hlt : i < rows₁.length
    · simpa only [List.getElem_append_left hlt] using h₁ i hlt j
    · have hge : rows₁.length ≤ i := Nat.le_of_not_lt hlt
      have hidx : base + stride * rows₁.length + stride * (i - rows₁.length) + j.val =
          base + stride * i + j.val := by
        rw [Nat.add_assoc base, ← Nat.mul_add, Nat.add_sub_cancel' hge]
      rw [← hidx, List.getElem_append_right hge]
      exact h₂ (i - rows₁.length) (by grind) j

/-- Non-overlapping `Memory.copy` transfers `HoldsRecords stride src rows` directly to
`HoldsRecords stride dst rows` under `Memory.FramedTriple`. -/
theorem copy {w stride src dst : ℕ} {rows : List (Fin stride → ℕ)} {s : Memory.State}
    (hdisj : src + stride * rows.length ≤ dst ∨ dst + stride * rows.length ≤ src)
    (hsrc : src + stride * rows.length ≤ s.frontier)
    (hdst : dst + stride * rows.length ≤ s.frontier)
    (hwf : Memory.WellFormed w s) (hrows : HoldsRecords stride src rows s.mem) :
    Memory.FramedTriple w s (Memory.copy src dst (stride * rows.length))
      (2 * (stride * rows.length)) (Set.Ico dst (dst + stride * rows.length))
      fun _ s' =>
        s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
        HoldsRecords stride dst rows s'.mem := by
  have hcopy : Memory.FramedTriple w s (Memory.copy src dst (stride * rows.length))
      (2 * (stride * rows.length)) (Set.Ico dst (dst + stride * rows.length))
      fun _ s' => s' = ⟨ArrayCopy.copyPrefix s.mem src dst (stride * rows.length), s.frontier⟩ :=
    Memory.FramedTriple.copy hdisj hsrc hdst (fun _ _ => hwf.mem_fits _) rfl
  refine (hcopy.wellFormed hwf).mono le_rfl fun _ s' ⟨hs', hwf'⟩ => ?_
  subst hs'
  refine ⟨rfl, hwf', fun i hi j => ?_⟩
  dsimp only
  rw [Nat.add_assoc, ArrayCopy.copyPrefix_read (by stride_omega [j.isLt]), ← Nat.add_assoc]
  exact hrows i hi j

end HoldsRecords

/-! ## Three-way dirty record concatenation (`concatRecordsProg`) -/

/-- Input arguments for concatenating three stride-`stride` record arrays into a freshly
allocated dirty block. -/
structure ConcatRecordsArgs where
  /-- Fixed record width in words. -/
  stride : ℕ
  /-- Base address of the first slice. -/
  srcA : ℕ
  /-- Number of records in the first slice. -/
  lenA : ℕ
  /-- Base address of the second slice. -/
  srcB : ℕ
  /-- Number of records in the second slice. -/
  lenB : ℕ
  /-- Base address of the third slice. -/
  srcC : ℕ
  /-- Number of records in the third slice. -/
  lenC : ℕ

/-- Explicit 7-word encoding of `ConcatRecordsArgs`. -/
word_enc_structure concatRecordsArgsWords : ConcatRecordsArgs where
  stride : wordWords,
  srcA : wordWords,
  lenA : wordWords,
  srcB : wordWords,
  lenB : wordWords,
  srcC : wordWords,
  lenC : wordWords

/-- Shrink the modification set of a `Memory.FramedTriple` to `∅` when every address in `S` lies
at or above `s.frontier`. -/
theorem _root_.Cslib.DataStructure.Memory.FramedTriple.frame_empty_of_ge_frontier
    {α : Type} {w c : ℕ} {s : Memory.State} {p : Memory.Prog α} {S : Set ℕ}
    {Q : α → Memory.State → Prop}
    (h : Memory.FramedTriple w s p c S Q) (hge : ∀ a ∈ S, s.frontier ≤ a) :
    Memory.FramedTriple w s p c ∅ Q :=
  Memory.Triple.mono h le_rfl fun _ _ ⟨hm, hq⟩ =>
    ⟨⟨hm.1, fun a ha _ => hm.2 a ha fun haS => absurd ha (Nat.not_lt.mpr (hge a haS))⟩, hq⟩

/-- Concatenate three fixed-stride record slices into a freshly dirty-allocated `Block` of
length `a.stride * (a.lenA + a.lenB + a.lenC)`. -/
def concatRecordsProg (a : ConcatRecordsArgs) : Memory.Prog Block := do
  let out ← Memory.allocBlockDirty (a.stride * (a.lenA + a.lenB + a.lenC))
  Memory.copy a.srcA out.base (a.stride * a.lenA)
  Memory.copy a.srcB (out.base + a.stride * a.lenA) (a.stride * a.lenB)
  Memory.copy a.srcC (out.base + a.stride * a.lenA + a.stride * a.lenB) (a.stride * a.lenC)
  pure out

/-- Framed specification for `concatRecordsProg`: allocates a dirty `Block` of size
`stride * (rowsA.length + rowsB.length + rowsC.length)` at `s.frontier`, preserves all cells
below `s.frontier` (`Memory.Modifies ∅`), realizes `HoldsRecords stride out.base (rowsA ++ rowsB ++
rowsC)` in cost at most `2 * (stride * (rowsA.length + rowsB.length + rowsC.length)) + 1`, and
preserves `Memory.WellFormed`. -/
theorem concatRecordsProg_spec {w stride srcA srcB srcC : ℕ}
    {rowsA rowsB rowsC : List (Fin stride → ℕ)} {s : Memory.State}
    (hwf : Memory.WellFormed w s)
    (hA : HoldsRecords stride srcA rowsA s.mem) (hA_lt : srcA + stride * rowsA.length ≤ s.frontier)
    (hB : HoldsRecords stride srcB rowsB s.mem) (hB_lt : srcB + stride * rowsB.length ≤ s.frontier)
    (hC : HoldsRecords stride srcC rowsC s.mem) (hC_lt : srcC + stride * rowsC.length ≤ s.frontier)
    (hfit : Fits w (s.frontier + stride * (rowsA.length + rowsB.length + rowsC.length))) :
    let a : ConcatRecordsArgs :=
      ⟨stride, srcA, rowsA.length, srcB, rowsB.length, srcC, rowsC.length⟩
    let tot := rowsA.length + rowsB.length + rowsC.length
    Memory.FramedTriple w s (concatRecordsProg a) (2 * (stride * tot) + 1) ∅ fun out s' =>
      out = ⟨s.frontier, stride * tot⟩ ∧
      out.Allocated s' ∧
      s'.frontier = s.frontier + stride * tot ∧
      Memory.WellFormed w s' ∧
      HoldsRecords stride out.base (rowsA ++ rowsB ++ rowsC) s'.mem := by
  let tot := rowsA.length + rowsB.length + rowsC.length
  let outBase := s.frontier
  let dstB := outBase + stride * rowsA.length
  let dstC := dstB + stride * rowsB.length
  let fEnd := outBase + stride * tot
  have hmul_tot : stride * tot =
      stride * rowsA.length + stride * rowsB.length + stride * rowsC.length := by
    dsimp only [tot]
    rw [Nat.mul_add, Nat.mul_add]
  have hwf0 : Memory.WellFormed w ⟨s.mem, fEnd⟩ := hwf.step (o := .allocDirty _) hfit
  obtain ⟨_, s₁, -, -, hcA, hmA, hs₁_fr, hwf₁, hrowsA₁⟩ :=
    (HoldsRecords.copy (w := w) (s := ⟨s.mem, fEnd⟩) (src := srcA) (dst := outBase)
      (rows := rowsA) (Or.inl hA_lt) (by wram_omega) (by wram_omega) hwf0 hA).exists_eq
  have hB₁ : HoldsRecords stride srcB rowsB s₁.mem :=
    hB.congr fun x _ _ => hmA.2 x (by wram_omega) (by region_omega)
  obtain ⟨_, s₂, -, -, hcB, hmB, hs₂_fr, hwf₂, hrowsB₂⟩ :=
    (HoldsRecords.copy (w := w) (s := s₁) (src := srcB) (dst := dstB) (rows := rowsB)
      (Or.inl (by omega)) (by wram_omega [hs₁_fr]) (by wram_omega [hs₁_fr]) hwf₁ hB₁).exists_eq
  have hs₂_end : s₂.frontier = fEnd := hs₂_fr.trans hs₁_fr
  have hC₂ : HoldsRecords stride srcC rowsC s₂.mem :=
    hC.congr fun x _ _ =>
      (hmB.2 x (by wram_omega [hs₁_fr]) (by region_omega)).trans
        (hmA.2 x (by wram_omega) (by region_omega))
  obtain ⟨_, s₃, -, -, hcC, hmC, hs₃_fr, hwf₃, hrowsC₃⟩ :=
    (HoldsRecords.copy (w := w) (s := s₂) (src := srcC) (dst := dstC) (rows := rowsC)
      (Or.inl (by omega)) (by wram_omega [hs₂_end]) (by wram_omega [hs₂_end]) hwf₂ hC₂).exists_eq
  have hs₃_end : s₃.frontier = fEnd := hs₃_fr.trans hs₂_end
  have hft : Memory.FramedTriple w s (concatRecordsProg
      ⟨stride, srcA, rowsA.length, srcB, rowsB.length, srcC, rowsC.length⟩)
      (2 * (stride * tot) + 1) (Set.Ico outBase fEnd) fun out s' =>
        out = ⟨outBase, stride * tot⟩ ∧ out.Allocated s' ∧ s'.frontier = fEnd ∧
        Memory.WellFormed w s' ∧
        HoldsRecords stride out.base (rowsA ++ rowsB ++ rowsC) s'.mem := by
    dsimp only [concatRecordsProg]
    framed_triple
    refine ⟨rfl, le_of_eq hs₃_end.symm, hs₃_end, hwf₃, ?_⟩
    have hrowsA₃ : HoldsRecords stride outBase rowsA s₃.mem :=
      hrowsA₁.congr fun x _ _ =>
        (hmC.2 x (by wram_omega [hs₂_end]) (by region_omega)).trans
          (hmB.2 x (by wram_omega [hs₁_fr]) (by region_omega))
    have hrowsB₃ : HoldsRecords stride dstB rowsB s₃.mem :=
      hrowsB₂.congr fun x _ _ => hmC.2 x (by wram_omega [hs₂_end]) (by region_omega)
    exact HoldsRecords.append_iff.mpr ⟨HoldsRecords.append_iff.mpr ⟨hrowsA₃, hrowsB₃⟩, by
      simpa only [List.length_append, Nat.mul_add, ← Nat.add_assoc] using hrowsC₃⟩
  exact hft.frame_empty_of_ge_frontier fun _ ha => ha.1

@[local grind =]
private theorem clientState_copy_frontier (s : Memory.State) (src dst n : ℕ)
    (hdisj : src + n ≤ dst ∨ dst + n ≤ src) :
    ((Memory.spec 0).clientState s (Memory.copy src dst n)).frontier = s.frontier := by
  rw [Memory.clientState_copy src dst n s hdisj]

/-- Uniform `Realizes .exact` certificate for `concatRecordsProg` with `work = 0`. -/
theorem realizes_concatRecordsProg :
    Realizes .exact concatRecordsProg concatRecordsArgsWords WordEncoding.encode
      (fun w a s =>
        Fits w (a.lenA + a.lenB + a.lenC) ∧
        a.srcA + a.stride * a.lenA ≤ s.frontier ∧
        a.srcB + a.stride * a.lenB ≤ s.frontier ∧
        a.srcC + a.stride * a.lenC ≤ s.frontier)
      (fun _ _ => 0) := by
  realize [realizes_allocBlockDirty, realizes_copy] with hv
  all_goals
    obtain ⟨hfit, h1, h2, h3⟩ := h
    dsimp only [concatRecordsProg, StateTransitionSpec.clientHistory] at hv
    rw [Memory.runClient_allocBlockDirty_bind] at hv
    have htot : Fits w (s.frontier + d.stride * (d.lenA + d.lenB + d.lenC)) := hv.1
    have hmul : d.stride * (d.lenA + d.lenB + d.lenC) =
        d.stride * d.lenA + d.stride * d.lenB + d.stride * d.lenC := by
      rw [Nat.mul_add, Nat.mul_add]
    have hst0 : (Memory.spec 0).clientState s
        (Memory.allocBlockDirty (d.stride * (d.lenA + d.lenB + d.lenC))) =
        ⟨s.mem, s.frontier + d.stride * (d.lenA + d.lenB + d.lenC)⟩ := rfl
    have hres0 : ((Memory.spec 0).clientResult s
        (Memory.allocBlockDirty (d.stride * (d.lenA + d.lenB + d.lenC)))).base = s.frontier :=
      rfl
    simp only [hres0, hst0] at *
    first
    | exact hfit
    | fits [htot, hmul]
    | grind

end Cslib.WordRAM.Realization
