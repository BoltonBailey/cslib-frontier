/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBundleWidths
public import CslibFrontier.Foundations.Combinatorics.Packing.BalancedOffsets
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RecordScan
import CslibFrontier.Computability.WordRAM.PreservesMask

/-!
# Writing the complete balanced-piece descriptor of a bundle

The heavy-width pass runs once. In motif order, write four contiguous words
per pair: the starting AB bit, its length, the original CD arc, and its length.
Zero-width pieces receive their ordinary four-word records.
-/

public section

open Cslib.ForMathlib.Fin Cslib.Packing

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePieces

open WordRAM ShrinkVertexStep NativeWidths

private abbrev index : Fin 16 := 3
private abbrev limit : Fin 16 := 4
private abbrev one : Fin 16 := 9
private abbrev heavy : Fin 16 := 2
private abbrev dest : Fin 16 := 15

private def start : Code .exact 16 := ram_exact[index ← #0; limit ← #3; limit ← limit * heavy]
private def store : Code .exact 16 :=
  ram_exact[*dest ← offset; dest ← dest + one; *dest ← abWidth; dest ← dest + one;
    *dest ← ordinal; dest ← dest + one; *dest ← cdWidth; dest ← dest + one; index ← index + one]
private def emit : Code .exact 16 := .seq piece store

/-- Sum the actual thick wires, then write one descriptor for each paired CD motif. -/
def code : Code .exact 16 := .seq sumCode (.seq start (.loop (.lt index limit) emit))

/-- The list base, width base and heavy count survive the whole scan. -/
theorem preserves (i : Fin 16) (hi : i.val < 3) : code.Preserves i :=
  ⟨sum_preserves i (.inl (by omega)),
    Code.preserves_of_preservesAllPred (c := start) (P := fun r => r.val < 3) (by decide) i hi,
    piece_preserves i (.inl (by omega)),
    Code.preserves_of_preservesAllPred (c := store) (P := fun r => r.val < 3) (by decide) i hi⟩

/-- Numeric contents of a single paired descriptor in physical order. -/
@[expose] def row (mem : ℕ → ℕ) (list wb q : ℕ) (i : Fin (3 * q)) : Fin 4 → ℕ :=
  let total := heavyWidth mem wb list q
  ![pieceStart total (3 * q) i.val, balancedBlockSize total (3 * q) i,
    mem (list + (q + i.val)), widthAt mem wb list (q + i.val)]

private structure Layout (list wb q total : ℕ) (x : Data 16) : Prop where
  listAt : x.regs 0 = list
  widthAt : x.regs 1 = wb
  heavyAt : x.regs 2 = q
  lenAt : x.regs limit = 3 * q
  sumAt : x.regs mass = total
  oneAt : x.regs one = 1

private theorem emit_exec {w list wb q dst arcs : ℕ} (mem : ℕ → ℕ) (x : Data 16)
    (i : Fin (3 * q)) (cfg : Layout list wb q (heavyWidth mem wb list q) x)
    (idx : x.regs index = i.val) (addr : x.regs dest = dst + 4 * i.val)
    (frame : ∀ z < dst, x.mem z = mem z) (raw : mem (list + (q + i.val)) < arcs)
    (oldList : list + 4 * q ≤ dst) (oldWidths : wb + arcs ≤ dst)
    (space : Fits w (dst + 4 * (3 * q)))
    (totalFit : Fits w (heavyWidth mem wb list q)) :
    ∃ y, ExecWithin w emit x y 23 ∧ Layout list wb q (heavyWidth mem wb list q) y ∧
      y.regs index = i.val + 1 ∧ y.regs dest = dst + 4 * (i.val + 1) ∧
      y.mem = writeWords x.mem (dst + 4 * i.val) (row mem list wb q i) := by
  have hi := i.isLt
  have key : x.mem (list + (q + i.val)) = mem (list + (q + i.val)) := frame _ (by omega)
  have wid : widthAt x.mem wb list (q + i.val) = widthAt mem wb list (q + i.val) := by
    unfold widthAt
    rw [key, frame _ (by omega)]
  obtain ⟨z, query, zm, pos, len, arc, cd⟩ := piece_exec i x cfg.listAt cfg.widthAt cfg.heavyAt
    idx cfg.sumAt cfg.oneAt (key ▸ raw)
    (space.of_le (by omega)) (space.of_le (by omega)) totalFit
  have keep (h : Fin 16) (low : h.val < 6 ∨ h = one ∨ h = dest := by decide) :
      z.regs h = x.regs h :=
    query.regs_eq (piece_preserves h low)
  let a := dst + 4 * i.val
  let words := row mem list wb q i
  have w₀ : z.regs offset = words 0 := pos.trans (pieceStart_eq_sum _ _ i).symm
  have w₁ : z.regs abWidth = words 1 := len
  have w₂ : z.regs ordinal = words 2 := arc.trans key
  have w₃ : z.regs cdWidth = words 3 := cd.trans wid
  have oneZ := (keep one).trans cfg.oneAt
  have destZ : z.regs dest = a := (keep dest).trans addr
  have ix := (keep index).trans idx
  have room (k : ℕ) (le : k ≤ 4) : Fits w (a + k) := space.of_le (by dsimp [a]; omega)
  have next := space.of_le (show i.val + 1 ≤ _ by omega)
  have save : ∃ y, ExecWithin w store z y 9 ∧ Layout list wb q (heavyWidth mem wb list q) y ∧
      y.regs index = i.val + 1 ∧ y.regs dest = a + 4 ∧
      y.mem = writeWords x.mem a words := by
    wram_exec [store, destZ, oneZ, ix, w₀, w₁, w₂, w₃, room 1 (by decide),
      room 2 (by decide), room 3 (by decide), room 4 (by decide), next]
    refine ⟨⟨(keep 0).trans cfg.listAt, (keep 1).trans cfg.widthAt, (keep 2).trans cfg.heavyAt,
      (keep limit).trans cfg.lenAt, (keep mass).trans cfg.sumAt, oneZ⟩, rfl, rfl, ?_⟩
    change Function.update (Function.update (Function.update (Function.update z.mem a (words 0))
      (a + 1) (words 1)) (a + 2) (words 2)) (a + 3) (words 3) = _
    rw [zm]
    rfl
  obtain ⟨y, run, state, idx', ptr, written⟩ := save
  exact ⟨y, query.seq run, state, idx', ptr.trans (by dsimp [a]; omega), written⟩

/-- Every descriptor is materialized exactly once. The heavy scan costs eight ticks per
wire and the output pass costs 25 per motif, with ten ticks of setup and loop exits. -/
theorem exec {w list wb q dst arcs : ℕ} (x : Data 16)
    (ls : x.regs 0 = list) (ws : x.regs 1 = wb) (nr : x.regs 2 = q) (out : x.regs 15 = dst)
    (arcsAt : ∀ k < 4 * q, x.mem (list + k) < arcs)
    (oldList : list + 4 * q ≤ dst) (oldWidths : wb + arcs ≤ dst)
    (space : Fits w (dst + 4 * (3 * q))) (three : Fits w 3)
    (totalFit : Fits w (heavyWidth x.mem wb list q)) :
    ∃ y, ExecWithin w code x y (8 * q + 25 * (3 * q) + 10) ∧
      (∀ (i : Fin (3 * q)) (c : Fin 4), y.mem (dst + 4 * i.val + c.val) = row x.mem list wb q i c) ∧
      ∀ z, z < dst ∨ dst + 4 * (3 * q) ≤ z → y.mem z = x.mem z := by
  obtain ⟨z, sumRun, mem, oneZ, totalZ⟩ := sum_exec x ls ws nr
    (fun k hk => arcsAt k (by omega)) (space.of_le (by omega)) (space.of_le (by omega)) totalFit
    (three.of_le (by decide))
  have old (h : Fin 16) (hi : h.val < 4 ∨ h = dest := by decide) :=
    sumRun.regs_eq (sum_preserves h hi)
  let total := heavyWidth x.mem wb list q
  let inv (v : Data 16) := Layout list wb q total v ∧ v.regs dest = dst + 4 * v.regs index
  have nrZ := (old heavy).trans nr
  have size := space.of_le (show 3 * q ≤ _ by omega)
  have first : ∃ a, ExecWithin w start z a 3 ∧ inv a ∧ a.regs index = 0 ∧ a.mem = x.mem := by
    wram_exec [start, nrZ, three, size]
    exact ⟨⟨⟨(old 0).trans ls, (old 1).trans ws, nrZ, rfl, totalZ, oneZ⟩,
      (old dest).trans out⟩, rfl, mem⟩
  obtain ⟨a, beginRun, ready, zero, input⟩ := first
  obtain ⟨y, run, _, _, saved, frame⟩ := ExecWithin.loop_scatterRows (ticks := 23) emit
    index limit a dst (Equiv.refl _) (row x.mem list wb q) inv ready zero (fun _ ok => ok.1.lenAt)
    (by
      intro i v pos valid frame
      have addr := valid.2
      rw [pos] at addr
      obtain ⟨y, run, cfg', idx, ptr', wm⟩ := emit_exec x.mem v i valid.1 pos addr
        (fun k hk => (frame k (.inl hk)).trans (congrFun input k))
        (arcsAt _ (by have := i.isLt; omega)) oldList oldWidths space totalFit
      exact ⟨y, run, ⟨cfg', idx ▸ ptr'⟩, idx, wm⟩)
  rw [input] at frame
  exact ⟨y, (sumRun.seq (beginRun.seq run)).mono (by omega), saved, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativePieces
