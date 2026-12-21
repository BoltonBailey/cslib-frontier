/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryArcGrouping
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPlacementInputs
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native lookup of the class and bundle of an actual arc

One register bank reads the outgoing graph record and both endpoints' colors
and offsets. The selected lane, slot and offset determine the physical bundle
by bit extraction and fixed-radix packing. The lower registers can be reused
by an enclosing scan without reinstalling the graph descriptor.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeArc

open WordRAM ShrinkVertexStep BitString

private abbrev source : Fin 34 := 0
private abbrev span : Fin 34 := 1
private abbrev degree : Fin 34 := 2
private abbrev targets : Fin 34 := 3
private abbrev shifts : Fin 34 := 4
private abbrev colors : Fin 34 := 5
private abbrev offsets : Fin 34 := 6
private abbrev mask : Fin 34 := 7
private abbrev low : Fin 34 := 8
private abbrev high : Fin 34 := 9
private abbrev tags : Fin 34 := 10
private abbrev lanes : Fin 34 := 11
private abbrev two : Fin 34 := 12
private abbrev zero : Fin 34 := 13
private abbrev one : Fin 34 := 14
-- Registers 15 through 17 are reserved for the scan's length, output base and pointer.
private abbrev arc : Fin 34 := 18
private abbrev lane : Fin 34 := 19
private abbrev vertex : Fin 34 := 20
private abbrev slot : Fin 34 := 21
private abbrev dest : Fin 34 := 22
private abbrev shift : Fin 34 := 23
private abbrev srcColor : Fin 34 := 24
private abbrev dstColor : Fin 34 := 25
private abbrev delta : Fin 34 := 26
private abbrev dstDelta : Fin 34 := 27
private abbrev bit : Fin 34 := 28
private abbrev remote : Fin 34 := 29
private abbrev tag : Fin 34 := 30
private abbrev rest : Fin 34 := 31
/-- The heavy-wire flag. A zero identifies a CD occurrence. -/
abbrev heavy : Fin 34 := 32
/-- The actual numbered bundle for the sort. -/
abbrev key : Fin 34 := 33

private def fetch : Code .exact 34 :=
  ram_exact[arc ← source / span; lane ← source % span; vertex ← arc / degree; slot ← arc % degree;
    dest ← targets + arc; dest ← *dest; shift ← shifts + arc; shift ← *shift;
    srcColor ← colors + vertex; srcColor ← *srcColor; dstColor ← colors + dest;
    dstColor ← *dstColor;
    delta ← offsets + vertex; delta ← *delta; dstDelta ← offsets + dest; dstDelta ← *dstDelta]

private def choose : Code .exact 34 :=
  ram_exact[bit ← lane >>> srcColor; bit ← bit % two; heavy ← zero;
    if bit = zero then [slot ← lane >>> mask; slot ← slot % degree]
    else [remote ← lane ^^^ shift; bit ← remote >>> dstColor; bit ← bit % two;
      if bit = zero then [vertex ← dest; lane ← remote; delta ← dstDelta;
        slot ← lane >>> mask; slot ← slot % degree] else [heavy ← one; delta ← zero]]]

private def pack : Code .exact 34 :=
  ram_exact[tag ← lane >>> low; tag ← tag % tags; tag ← tag ^^^ delta;
    rest ← lane >>> high; rest ← rest % lanes; key ← degree * vertex; key ← slot + key;
    key ← tags * key; key ← tag + key; key ← lanes * key; key ← rest + key]

/-- Complete six-read native query for one original arc number. -/
def lookup : Code .exact 34 := .seq fetch (.seq choose pack)

/-- An ordinary register image, leaving the remaining registers for scratch. -/
@[expose] def initial (T : Tables) (j r i count base : ℕ) (mem : ℕ → ℕ) : Data 34 :=
  let d := 2 ^ j
  let k := tagBits d
  let start := 2 * d + 1 + j
  let words : Fin 15 → ℕ := ![0, 2 ^ shrinkBits j r, d, T.targets, T.shifts, T.colors, T.offsets,
    2 * d + 1, start, start + k, 2 ^ k, 2 ^ r, 2, 0, 1]
  ⟨fun h => if h = 0 then i else if lo : h.val < 15 then words ⟨h.val, lo⟩
    else if h = 15 then count else if h = 16 then base else 0, mem⟩

/-- The query reads registers zero through fourteen and may start with arbitrary scratch. -/
@[expose] def Ready (T : Tables) (j r i : ℕ) (x : Data 34) : Prop :=
  ∀ h : Fin 34, h.val < 15 → x.regs h = (initial T j r i 0 0 x.mem).regs h

/-- Registers carrying the enclosing loop's descriptor and state are preserved. -/
theorem preserves (h : Fin 34) (lower : h.val < 18) : lookup.Preserves h :=
  Code.preserves_of_writeStart (by decide : 18 ≤ lookup.writeStart) lower

private structure Values (v i g y s cs ct os ot : ℕ) (x : Data 34) : Prop where
  src : x.regs vertex = v
  slot : x.regs slot = i
  lane : x.regs lane = g
  dest : x.regs dest = y
  shift : x.regs shift = s
  srcColor : x.regs srcColor = cs
  dstColor : x.regs dstColor = ct
  srcOffset : x.regs delta = os
  dstOffset : x.regs dstDelta = ot

private structure Constants (j r : ℕ) (x : Data 34) : Prop where
  degree : x.regs degree = 2 ^ j
  mask : x.regs mask = 2 * 2 ^ j + 1
  low : x.regs low = 2 * 2 ^ j + 1 + j
  high : x.regs high = 2 * 2 ^ j + 1 + j + tagBits (2 ^ j)
  tags : x.regs tags = 2 ^ tagBits (2 ^ j)
  lanes : x.regs lanes = 2 ^ r
  two : x.regs two = 2
  zero : x.regs zero = 0
  one : x.regs one = 1

private theorem bit_zero (g c : ℕ) : (g >>> c) % 2 = 0 ↔ g.testBit c = false := by
  rw [Nat.shiftRight_eq_div_pow, ← Nat.toNat_testBit]
  simp

private structure Selected (j v i g y s cs ct os ot : ℕ) (x : Data 34) : Prop where
  vertex : x.regs vertex = if g.testBit cs && !(g ^^^ s).testBit ct then y else v
  lane : x.regs lane = if g.testBit cs && !(g ^^^ s).testBit ct then g ^^^ s else g
  slot : x.regs slot = if g.testBit cs then
      if (g ^^^ s).testBit ct then i else slotKey j (g ^^^ s) else slotKey j g
  offset : x.regs delta = if g.testBit cs then
      if (g ^^^ s).testBit ct then 0 else ot else os
  flag : x.regs heavy = (g.testBit cs && (g ^^^ s).testBit ct).toNat

private theorem choose_exec {w j r v i g y s cs ct os ot : ℕ} (x : Data 34)
    (values : Values v i g y s cs ct os ot x) (cfg : Constants j r x)
    (fg : Fits w g) (fs : Fits w s) :
    ∃ z, ExecWithin w choose x z 15 ∧ z.mem = x.mem ∧ Selected j v i g y s cs ct os ot z := by
  obtain ⟨rv, ri, rg, ry, rs, rcs, rct, ros, rot⟩ := values
  obtain ⟨rd, rm, _, _, _, _, rt, rz, ro⟩ := cfg
  have rem : Fits w (g ^^^ s) := Nat.xor_lt_two_pow fg fs
  cases h : g.testBit cs <;> cases h' : (g ^^^ s).testBit ct
  all_goals
    wram_exec [choose, rv, ri, rg, ry, rs, rcs, rct, ros, rot, rd, rm, rt, rz, ro,
      fg, rem, bit_zero, h, h']
    refine ⟨rfl, ?_⟩
    constructor <;> wram_simp [h, h', slotKey, window, Nat.shiftRight_eq_div_pow, rv, ri, rg, ry,
      rs, rcs, rct, ros, rot, rz, ro] <;> rfl

private theorem pack_exec {w n j r v i g os : ℕ} (x : Data 34) (cfg : Constants j r x)
    (rv : x.regs vertex = v) (ri : x.regs slot = i) (rg : x.regs lane = g)
    (ro : x.regs delta = os) (hv : v < n) (hi : i < 2 ^ j) (fg : Fits w g)
    (hoff : os < 2 ^ tagBits (2 ^ j)) (room : Fits w (bundleCount n j r)) :
    let m := 2 * 2 ^ j + 1 + j
    let k := tagBits (2 ^ j)
    ∃ z, ExecWithin w pack x z 11 ∧ z.mem = x.mem ∧
      z.regs key = packBundle j r v i (window g m k ^^^ os) (window g (m + k) r) := by
  intro m k
  obtain ⟨rd, _, rl, rh, rt, rr, _, _, _⟩ := cfg
  have ltPack {n d a b : ℕ} (ha : a < n) (hb : b < d) : b + d * a < n * d := by
    rw [Nat.add_comm]
    exact Nat.mul_add_lt_mul_of_lt_of_lt ha hb
  have win (o t : ℕ) := Nat.mod_lt (g >>> o) (Nat.two_pow_pos t)
  let t := ((g >>> m) % 2 ^ k) ^^^ os
  let l := (g >>> (m+k)) % 2 ^ r
  have inner := ltPack hv hi
  have middle := ltPack inner (Nat.xor_lt_two_pow (win m k) hoff)
  have all : Fits w (l + 2 ^ r * (t + 2 ^ k * (i + 2 ^ j * v))) :=
    (ltPack middle (win _ r)).trans room
  wram_exec [pack, rv, ri, rg, ro, rd, rl, rh, rt, rr, m, k, t, l, fg, all]
  exact ⟨rfl, by simp only [packBundle, window, Nat.shiftRight_eq_div_pow]; rfl⟩

private theorem const_of_ready {T : Tables} {j r i : ℕ} {x : Data 34} (ready : Ready T j r i x) :
    Constants j r x :=
  ⟨ready 2 (by decide), ready 7 (by decide), ready 8 (by decide), ready 9 (by decide),
    ready 10 (by decide), ready 11 (by decide), ready 12 (by decide), ready 13 (by decide),
    ready 14 (by decide)⟩

private theorem ready_after {w j r i t : ℕ} {T : Tables} {x y : Data 34} {c : Code .exact 34}
    (cfg : Ready T j r i x) (run : ExecWithin w c x y t) (keep : 18 ≤ c.writeStart) :
    Ready T j r i y := fun h hh =>
  (run.regs_eq (Code.preserves_of_writeStart keep (by omega))).trans (cfg h hh)

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} {T : Tables} (step : ShrinkVertexStep A B)

private theorem fetch_exec {w limit : ℕ} (a : Fin n × Fin (2 ^ j)) (b : BitString (shrinkBits j r))
    (x : Data 34) (cfg : Ready T j r (arcNumber n _ _ (a, b)).val x)
    (alloc : T.Allocated n (2 ^ j) limit) (room : Fits w limit) (graph : T.Holds step x.mem)
    (srcFit : Fits w (arcCount n j r)) :
    let y := (A.base a).1
    ∃ z, ExecWithin w fetch x z 16 ∧ z.mem = x.mem ∧ Values a.1.val a.2.val (equivFin _ b).val
      y.val (equivFin _ (A.shift a)).val (step.geometry.color a.1).val (step.geometry.color y).val
      (BitString.zmodEquivFin _ (step.geometry.offset a.1)).val
      (BitString.zmodEquivFin _ (step.geometry.offset y)).val z := by
  intro y
  let q := a.1.val * 2 ^ j + a.2.val
  let g := (equivFin _ b).val
  let full := 2 ^ shrinkBits j r
  let idx := (arcNumber n _ _ (a,b)).val
  obtain ⟨getQ, getG, getV, getI, hq⟩ : idx / full = q ∧ idx % full = g ∧
      q / 2 ^ j = a.1.val ∧ q % 2 ^ j = a.2.val ∧ q < n * 2 ^ j :=
    Tables.arcNumber_coordinates a b
  have ta := room.of_le ((Nat.add_le_add_left hq.le _).trans alloc.targets)
  have sa := room.of_le ((Nat.add_le_add_left hq.le _).trans alloc.shifts)
  have ca (v : Fin n) := room.of_le ((Nat.add_le_add_left v.isLt.le _).trans alloc.colors)
  have oa (v : Fin n) := room.of_le ((Nat.add_le_add_left v.isLt.le _).trans alloc.offsets)
  have gf : Fits w g := by
    rw [← getG]
    exact srcFit.of_le ((Nat.mod_le _ _).trans (arcNumber n _ _ (a,b)).isLt.le)
  have rs : x.regs source = idx := cfg 0 (by decide)
  have rf : x.regs span = full := cfg 1 (by decide)
  have rd : x.regs degree = 2 ^ j := cfg 2 (by decide)
  have rt : x.regs targets = T.targets := cfg 3 (by decide)
  have rh : x.regs shifts = T.shifts := cfg 4 (by decide)
  have rc : x.regs colors = T.colors := cfg 5 (by decide)
  have ro : x.regs offsets = T.offsets := cfg 6 (by decide)
  have target : x.mem (T.targets + q) = y.val := graph.target a.1 a.2
  have sh : x.mem (T.shifts + q) = (equivFin _ (A.shift a)).val := graph.shift a.1 a.2
  wram_exec [fetch, rs, rf, rd, rt, rh, rc, ro, gf, getQ, getG, getV, getI,
    ta, sa, ca a.1, ca y, oa a.1, oa y, target, sh, graph.color a.1, graph.color y,
    graph.offset a.1, graph.offset y]
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The native query produces both the exact class bit and the counting-sort key
from the physical graph in at most 42 instructions, with memory unchanged. -/
theorem lookup_exec {w limit : ℕ} (u : Fin (arcCount n j r)) (x : Data 34)
    (cfg : Ready T j r u.val x) (alloc : T.Allocated n (2 ^ j) limit) (room : Fits w limit)
    (graph : T.Holds step x.mem) (srcFit : Fits w (arcCount n j r)) :
    let (a,b) := (arcNumber n (2 ^ j) (shrinkBits j r)).symm u
    ∃ z, ExecWithin w lookup x z 42 ∧ z.mem = x.mem ∧ z.regs key = (step.arcGroup u).val ∧
      z.regs heavy = (step.arcRecord a b).1.toNat := by
  obtain ⟨⟨a,b⟩, rfl⟩ := (arcNumber n _ _).surjective u
  simp only [Equiv.symm_apply_apply]
  have spanFit : Fits w (2 ^ shrinkBits j r) := srcFit.of_le
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.zero_lt_of_lt a.1.isLt) (Nat.two_pow_pos _)))
  have dstFit := srcFit.of_le (shrink_positions_le (n * 2 ^ j) j r)
  let y := (A.base a).1
  let g := (equivFin _ b).val
  let s := (equivFin _ (A.shift a)).val
  let cs := (step.geometry.color a.1).val
  let ct := (step.geometry.color y).val
  obtain ⟨p, rf, pm, values⟩ := fetch_exec step a b x cfg alloc room graph srcFit
  have cp := ready_after cfg rf (by decide)
  have fg : Fits w g := (equivFin _ b).isLt.trans spanFit
  have fs : Fits w s := (equivFin _ (A.shift a)).isLt.trans spanFit
  obtain ⟨q, rc, qm, selected⟩ := choose_exec p values (const_of_ready cp) fg fs
  have cq := ready_after cp rc (by decide)
  obtain ⟨rv, rg, ri, ro, flag⟩ := selected
  have vbound : q.regs vertex < n := by rw [rv]; split <;> exact Fin.isLt _
  have ibound : q.regs slot < 2 ^ j := by
    rw [ri]
    split <;> first | exact Nat.mod_lt _ (Nat.two_pow_pos _) |
      split <;> first | exact Fin.isLt _ | exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have offBound : q.regs delta < 2 ^ tagBits (2 ^ j) := by
    rw [ro]
    split <;> first | exact Fin.isLt _ |
      split <;> first | exact Fin.isLt _ | exact Nat.two_pow_pos _
  have laneFit : Fits w (q.regs lane) := by
    rw [rg]
    split <;> first | exact fg | exact Nat.xor_lt_two_pow fg fs
  obtain ⟨z, run, zm, output⟩ := pack_exec q (const_of_ready cq) rfl rfl rfl rfl
    vbound ibound laneFit offBound dstFit
  have keep := run.regs_eq (by decide : pack.Preserves heavy)
  refine ⟨z, rf.seq (rc.seq run), zm.trans (qm.trans pm), ?_, ?_⟩
  · rw [← step.arcRecord_group, output, rv, ri, rg, ro]
    cases h : g.testBit cs <;> cases h' : (g ^^^ s).testBit ct <;>
      dsimp only [g, s, cs, ct, y] at h h' <;>
      simp [arcRecord, arcBundleWord, thinBundleWord, h, h']
  · rw [keep, flag]
    cases h : g.testBit cs <;> cases h' : (g ^^^ s).testBit ct <;>
      dsimp only [g, s, cs, ct, y] at h h' <;> simp [arcRecord, arcBundleWord, h, h']

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeArc
