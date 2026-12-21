/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryForbiddenRows
public import CslibFrontier.Computability.WordRAM.Structured
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native reads of a forbidden tag word

The forward branch uses the target table and the backward branch decodes
the inverse dart. Both branches extract the tag window from the original
outgoing shift. The binary comparison additionally reads the neighbor's own
local shift and, for an earlier neighbor, its assigned offset.

`NativeEntry.exec` evaluates one query in at most thirty ticks and preserves
the entire memory. `NativeEntry.preserves` identifies the registers left intact.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeEntry

open WordRAM ShrinkVertexStep

private abbrev vertex : Fin 16 := 0
private abbrev degree : Fin 16 := 1
private abbrev targets : Fin 16 := 2
private abbrev inverse : Fin 16 := 3
private abbrev shifts : Fin 16 := 4
private abbrev offsets : Fin 16 := 5
private abbrev low : Fin 16 := 6
private abbrev palette : Fin 16 := 7
/-- Encoded candidate produced by the query. -/
abbrev result : Fin 16 := 8
private abbrev neighbor : Fin 16 := 9
private abbrev adr : Fin 16 := 10
private abbrev slot : Fin 16 := 11
private abbrev tmp : Fin 16 := 12

/-- The eight immutable input registers of one query. -/
structure Ready (T : Arrays) (j v : ℕ) (x : Data 16) : Prop where
  /-- Current base vertex. -/
  vertex : x.regs 0 = v
  /-- Number of outgoing slots per vertex. -/
  degree : x.regs 1 = 2 ^ j
  /-- Start of the destination table. -/
  targets : x.regs 2 = T.targets
  /-- Start of the inverse dart table. -/
  inverse : x.regs 3 = T.inverse
  /-- Start of the lane displacement table. -/
  shifts : x.regs 4 = T.shifts
  /-- Start of the offset table. -/
  offsets : x.regs 5 = T.offsets
  /-- First bit of the tag window. -/
  low : x.regs 6 = 2 * 2 ^ j + 1 + j
  /-- Number of possible tags. -/
  palette : x.regs 7 = 2 ^ tagBits (2 ^ j)

/-- Four physical array ends and the lane count fit the address word. -/
structure Space (T : Arrays) (n j r w : ℕ) : Prop where
  /-- The destination table fits. -/
  targets : Fits w (T.targets + n * 2 ^ j)
  /-- The inverse dart table fits. -/
  inverse : Fits w (T.inverse + n * 2 ^ j)
  /-- The lane displacement table fits. -/
  shifts : Fits w (T.shifts + n * 2 ^ j)
  /-- The vertex offsets fit. -/
  offsets : Fits w (T.offsets + n)
  /-- The full lane count fits. -/
  lanes : Fits w (2 ^ shrinkBits j r)

-- Two vertices of degree two, with disjoint colors, offsets, targets, shifts and inverse rows.
private example : Space ⟨⟨0, 2, 4, 8⟩, 12⟩ 2 1 0 16 :=
  ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- The tag palette fits because the full lane count fits. -/
theorem Space.tags {T : Arrays} {n j r w : ℕ} (space : Space T n j r w) :
    Fits w (2 ^ tagBits (2 ^ j)) :=
  space.lanes.of_le (Nat.pow_le_pow_right (by decide) (by unfold shrinkBits; omega))

private def arcCode {d : ℕ} : Fin d ⊕ Fin d → Code .exact 16
  | .inl i =>
    ram_exact[⟪.op (.const slot i.val)⟫; adr ← vertex * degree; adr ← adr + slot;
      neighbor ← targets + adr; neighbor ← *neighbor; adr ← shifts + adr;
      result ← *adr; result ← result >>> low; result ← result % palette]
  | .inr i =>
    ram_exact[⟪.op (.const slot i.val)⟫; adr ← vertex * degree; adr ← adr + slot;
      adr ← inverse + adr; adr ← *adr; neighbor ← adr / degree; adr ← shifts + adr;
      result ← *adr; result ← result >>> low; result ← result % palette]

private def addLocal {d : ℕ} (site : Fin 16) : Fin (d + 1) → Code .exact 16 :=
  Fin.cases (.op (.copy result result)) fun i =>
    ram_exact[⟪.op (.const slot i.val)⟫; adr ← site * degree; adr ← adr + slot;
      adr ← shifts + adr; tmp ← *adr; tmp ← tmp >>> low; tmp ← tmp % palette;
      result ← result ^^^ tmp]

private def addPrior : Code .exact 16 :=
  ram_exact[if neighbor < vertex then [adr ← offsets + neighbor; tmp ← *adr;
    result ← result ^^^ tmp] else [result ← result]]

/-- A fixed-degree comparison query, with both the orientation and the local slots
specified by the row ordinal. -/
def code {d : ℕ} (e : Entry d) : Code .exact 16 :=
  .seq (arcCode e.1) <| match e.2 with
    | .inl a => addLocal vertex a
    | .inr (a, b) => .seq (addLocal vertex a) (.seq (addLocal neighbor b) addPrior)

variable {n j r w : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)} {T : Arrays}

private theorem addrFit {base : ℕ} (room : Fits w (base + n * 2 ^ j)) (v : Fin n)
    (i : Fin (2 ^ j)) : Fits w (base + (v.val * 2 ^ j + i.val)) :=
  room.of_le (arcAddress_lt le_rfl v i).le

private theorem shift_fit (space : Space T n j r w) {mem : ℕ → ℕ} (graph : Graph A T mem)
    (v : Fin n) (i : Fin (2 ^ j)) :
    Fits w (mem (T.shifts + (v.val * 2 ^ j + i.val)) >>> (2 * 2 ^ j + 1 + j)) := by
  rw [graph.shift]
  exact space.lanes.of_le ((Nat.shiftRight_le ..).trans (BitString.equivFin _ _).isLt.le)

private theorem arc_exec (space : Space T n j r w) (v : Fin n) (i : Fin (2 ^ j) ⊕ Fin (2 ^ j))
    (x : Data 16) (cfg : Ready T j v.val x) (graph : Graph A T x.mem) :
    let e := arcWord T j x.mem v.val i
    ∃ y, ExecWithin w (arcCode i) x y 10 ∧ y.mem = x.mem ∧
      y.regs result = shiftWord T j x.mem e.1 ∧ y.regs neighbor = e.2 := by
  obtain ⟨rv, rd, rt, ri, rs, _, rl, rp⟩ := cfg
  cases i with
  | inl i =>
    have af := addrFit space.targets v i
    have sf := addrFit space.shifts v i
    have shr := shift_fit space graph v i
    wram_exec [arcCode, vertex, degree, targets, shifts, low, palette, rv, rd, rt, rs, rl,
      rp, af, sf, shr]
    exact ⟨rfl, by rw [Nat.shiftRight_eq_div_pow]; rfl, rfl⟩
  | inr i =>
    let src := A.base.symm (v, i)
    have af := addrFit space.inverse v i
    have inv := graph.inverse v i
    change x.mem (T.inverse + (v.val * 2 ^ j + i.val)) = src.1.val * 2 ^ j + src.2.val at inv
    have sf := addrFit space.shifts src.1 src.2
    have shr := shift_fit space graph src.1 src.2
    wram_exec [arcCode, vertex, degree, inverse, shifts, low, palette, rv, rd, ri, rs, rl,
      rp, af, inv, sf, shr]
    refine ⟨rfl, ?_, ?_⟩ <;>
      simp only [arcWord, shiftWord, window, inv, Nat.shiftRight_eq_div_pow] <;> rfl

private theorem local_exec (space : Space T n j r w) (v u : Fin n) (site : Fin 16)
    (a : Fin (2 ^ j + 1)) (x : Data 16) (cfg : Ready T j v.val x) (graph : Graph A T x.mem)
    (index : x.regs site = u.val) (safe : site ≠ slot)
    (bounded : x.regs result < 2 ^ tagBits (2 ^ j)) :
    ∃ y, ExecWithin w (addLocal site a) x y 8 ∧ y.mem = x.mem ∧
      y.regs result = x.regs result ^^^ localWord T j x.mem u.val a ∧
      y.regs neighbor = x.regs neighbor ∧ y.regs result < 2 ^ tagBits (2 ^ j) := by
  refine Fin.cases ?_ (fun i => ?_) a
  · exact ⟨x, ExecWithin.copy_self.mono (by decide), rfl, (Nat.xor_zero _).symm, rfl, bounded⟩
  · have sf := addrFit space.shifts u i
    have shr := shift_fit space graph u i
    have small := Nat.xor_lt_two_pow bounded (Nat.mod_lt
      (x.mem (T.shifts + (u.val * 2 ^ j + i.val)) >>> (2 * 2 ^ j + 1 + j))
      (Nat.two_pow_pos (tagBits (2 ^ j))))
    have add := small.trans space.tags
    simp only [addLocal, Fin.cases_succ]
    have atSite : (x.set slot i.val).regs site = u.val := by wram_simp [safe, index]
    wram_exec [atSite, index, degree, shifts, low, palette, cfg.degree, cfg.shifts, cfg.low,
      cfg.palette, sf, shr, add]
    exact ⟨rfl, by rw [Nat.shiftRight_eq_div_pow]; rfl, rfl, small⟩

private theorem prior_exec (space : Space T n j r w) (v u : Fin n) (x : Data 16)
    (cfg : Ready T j v.val x) (index : x.regs neighbor = u.val)
    (bounded : x.regs result < 2 ^ tagBits (2 ^ j))
    (earlier : u < v → x.mem (T.offsets + u.val) < 2 ^ tagBits (2 ^ j)) :
    ∃ y, ExecWithin w addPrior x y 4 ∧ y.mem = x.mem ∧ y.regs result =
      x.regs result ^^^ (if u.val < v.val then x.mem (T.offsets + u.val) else 0) := by
  by_cases h : u.val < v.val
  · have af := space.offsets.of_le (Nat.add_le_add_left u.isLt.le _)
    have add := (Nat.xor_lt_two_pow bounded (earlier h)).trans space.tags
    wram_exec [addPrior, index, vertex, offsets, cfg.vertex, cfg.offsets, h, af, add]
    exact ⟨rfl, by rw [ite_eq_left h]; rfl⟩
  · wram_exec [addPrior, index, vertex, cfg.vertex, h]
    exact ⟨rfl, by rw [ite_eq_right h, Nat.xor_zero]; rfl⟩

/-- Agreement on the eight input registers preserves the query configuration. -/
theorem Ready.of_agree {x y : Data 16} {v : ℕ} (cfg : Ready T j v x)
    (eq : ∀ h : Fin 16, h.val < 8 → y.regs h = x.regs h) : Ready T j v y := by
  have atReg (i : Fin 16) (hi : i.val < 8 := by decide) := eq i hi
  exact ⟨(atReg 0).trans cfg.vertex, (atReg 1).trans cfg.degree, (atReg 2).trans cfg.targets,
    (atReg 3).trans cfg.inverse, (atReg 4).trans cfg.shifts, (atReg 5).trans cfg.offsets,
    (atReg 6).trans cfg.low, (atReg 7).trans cfg.palette⟩

private theorem ready_of_run {x y : Data 16} {c : Code .exact 16} {t v : ℕ}
    (cfg : Ready T j v x) (run : ExecWithin w c x y t) (keep : 8 ≤ c.writeStart) :
    Ready T j v y :=
  cfg.of_agree (fun _ hi => run.regs_eq (Code.preserves_of_writeStart keep hi))

private theorem local_keep {d : ℕ} (site : Fin 16) (a : Fin (d + 1)) :
    8 ≤ (addLocal site a).writeStart := by
  refine Fin.cases ?_ (fun i => ?_) a <;> rfl

/-- The query changes registers eight through twelve only. -/
theorem preserves {d : ℕ} (e : Entry d) (h : Fin 16) (outside : h.val < 8 ∨ 13 ≤ h.val) :
    (code e).Preserves h := by
  have bounds (c : Code .exact 16) (first : 8 ≤ c.writeStart) (last : c.writeEnd ≤ 13) :
      c.Preserves h := outside.elim (Code.preserves_of_writeStart first)
        (Code.preserves_of_writeEnd last)
  have loc (site : Fin 16) (a : Fin (d + 1)) : (addLocal site a).Preserves h := by
    apply bounds _ (local_keep _ _)
    refine Fin.cases ?_ (fun i => ?_) a <;> exact of_decide_eq_true rfl
  obtain ⟨i, choice⟩ := e
  refine ⟨?_, ?_⟩
  · cases i <;> apply bounds <;> exact of_decide_eq_true rfl
  · cases choice with
    | inl a => exact loc _ a
    | inr ab => exact ⟨loc _ ab.1, loc _ ab.2, bounds _ (by decide) (by decide)⟩

/-- Every row ordinal is evaluated in at most thirty native ticks. Only earlier
neighbor offsets must hold tag words, and the whole memory is preserved. -/
theorem exec (space : Space T n j r w) (v : Fin n) (e : Entry (2 ^ j)) (x : Data 16)
    (cfg : Ready T j v.val x) (graph : Graph A T x.mem)
    (earlier : ∀ u : Fin n, u < v → x.mem (T.offsets + u.val) < 2 ^ tagBits (2 ^ j)) :
    ∃ y, ExecWithin w (code e) x y 30 ∧ y.mem = x.mem ∧
      y.regs result = entryWord T j x.mem v.val e := by
  obtain ⟨i, choice⟩ := e
  obtain ⟨a, run, mem, value, adjacent⟩ := arc_exec space v i x cfg graph
  let arc := arcWord T j x.mem v.val i
  let u := (incidences A.base).neighbor v i
  have near : arc.2 = u.val := (arc_eq graph v i).2
  have cb := ready_of_run cfg run (by cases i <;> rfl)
  have graphA : Graph A T a.mem := mem ▸ graph
  have bounded : a.regs result < 2 ^ tagBits (2 ^ j) := by
    rw [value]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  cases choice with
  | inl b =>
    obtain ⟨y, go, my, res, _, _⟩ := local_exec space v v vertex b a cb graphA cb.vertex
      (by decide) bounded
    refine ⟨y, (run.seq go).mono (by decide), my.trans mem, ?_⟩
    simpa only [entryWord, value, mem] using res
  | inr pair =>
    obtain ⟨b, c⟩ := pair
    obtain ⟨y, go, my, res, ny, boundY⟩ := local_exec space v v vertex b a cb graphA cb.vertex
      (by decide) bounded
    have cy := ready_of_run cb go (local_keep _ _)
    have myx := my.trans mem
    obtain ⟨z, more, mz, both, nz, boundZ⟩ := local_exec space v u neighbor c y cy (myx ▸ graph)
      (ny.trans (adjacent.trans near)) (by decide) boundY
    have cz := ready_of_run cy more (local_keep _ _)
    have mzx := mz.trans myx
    obtain ⟨f, last, mf, total⟩ := prior_exec space v u z cz (nz.trans (ny.trans
      (adjacent.trans near))) boundZ (fun h => mzx ▸ earlier u h)
    refine ⟨f, (run.seq (go.seq (more.seq last))).mono (by decide), mf.trans mzx, ?_⟩
    dsimp only [entryWord]
    rw [show (arcWord T j x.mem v.val i).2 = u.val from near]
    simpa only [both, res, value, mem, myx, mzx] using total

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeEntry
