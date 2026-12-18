/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshShapeLookup
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegionAdmission
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.FinIndex
import Mathlib.Tactic.FinCases

/-!
# Native refresh admission with the actual public shape table

The program reads the computed copy count, derives each direction from the old width row,
selects the corresponding public bound, and then checks the private words and energy.

## Main results

* `exec` bounds the instruction count, proves that memory is preserved and characterizes
  the verdict by `LegalRaw` under the stated memory and word-size assumptions.
-/

public section

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeTableAdmission

open WordRAM RotationMap NativeRegionAdmission Finset

private abbrev query (i : Fin 6) : Fin 32 := ⟨i, by omega⟩
private abbrev checker (i : Fin 24) : Fin 32 := ⟨6 + i, by omega⟩

private abbrev head : Fin 32 := 1
private abbrev bound : Fin 32 := 5
private abbrev scanHead : Fin 32 := 18
private abbrev scanLimit : Fin 32 := 19
private abbrev copies : Fin 32 := 30
private abbrev power : Fin 32 := 31
/-- Register containing the binary acceptance flag. -/
abbrev result : Fin 32 := 25

private def setup : Code .exact 32 := ram_exact[
  copies ← *copies; head ← copies * power; scanHead ← head]

private def cap : Code .exact 32 := ram_exact[scanLimit ← copies * bound]

private def lookup (n B : ℕ) (table : (RefreshTie (Fin n) → Fin (B + 1)) → ℕ) :=
  NativeShapeLookup.code (B + 1) (2 * (n * n))
    (fun row => table (row ∘ tieOrder n))

/-- Query the public table, scale its entry and run the region checker. -/
def code (n B : ℕ) (table : (RefreshTie (Fin n) → Fin (B + 1)) → ℕ) : Code .exact 32 :=
  .seq setup (.seq ((lookup n B table).rename query)
    (.seq cap (NativeRegionAdmission.code.rename checker)))

/-- Reserve the lookup bank and initialize the region checker and copy-count address. -/
@[expose] def initial (oldBase oc oldLimit rawBase rc mass neg pos allowance copyAddr s : ℕ)
    (mem : ℕ → ℕ) : Data 32 :=
  ⟨Fin.append (![oldBase, 0, 1, 0, 0, 0] : Fin 6 → ℕ)
    (Fin.append (NativeRegionAdmission.initial oldBase oc oldLimit rawBase rc 0 0 mass neg pos
      allowance mem).regs ![copyAddr, s]), mem⟩

/-- The clock includes both full old-width scans and one candidate-width scan. -/
@[expose] def time (n edges B : ℕ) :=
  ((4 + 3 * (B + 1)) * (2 * (n * n)) + 1) + 11 * (2 * (n * n) + n * edges) + 26

/-- A public maximum bounds all the shape literals and both energy computations. -/
structure Capacity (w n edges degree B s C u oldBase rawBase W maxBound : ℕ) (rate : ℚ) : Prop where
  spanOld : Fits w (oldBase + 2 * (n * n))
  spanRaw : Fits w (rawBase + n * edges)
  digits : B + 1 ≤ 2 ^ w
  width : Fits w (u * s + u * maxBound)
  oldScore : Fits w ((2 * (n * n)) * W ^ 2)
  left : Fits w ((degree * rate.den) * ((n * edges) * (u * s + u * maxBound) ^ 2) +
    n * (-rate.num).toNat * ((2 * (n * n)) * W ^ 2))
  right : Fits w ((n * rate.num.toNat) * ((2 * (n * n)) * W ^ 2) + n * rate.den * C)

/-- One public capacity certificate applies to all smaller copy counts and row addresses. -/
theorem Capacity.mono {w n edges degree B s C u U oldBase oldEnd rawBase rawEnd W maxBound : ℕ}
    {rate : ℚ} (room : Capacity w n edges degree B s C U oldEnd rawEnd W maxBound rate)
    (cu : u ≤ U) (co : oldBase ≤ oldEnd) (cr : rawBase ≤ rawEnd) :
    Capacity w n edges degree B s C u oldBase rawBase W maxBound rate := by
  have width := Nat.add_le_add (Nat.mul_le_mul_right s cu) (Nat.mul_le_mul_right maxBound cu)
  have score := Nat.mul_le_mul_left (n * edges) (Nat.pow_le_pow_left width 2)
  exact ⟨room.spanOld.of_le (Nat.add_le_add_right co _),
    room.spanRaw.of_le (Nat.add_le_add_right cr _),
    room.digits, room.width.of_le width, room.oldScore,
    room.left.of_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ score) _), room.right⟩

/-- Decide legality using the copy-count cell and the old and private rows in one memory. -/
theorem exec {D : Type} [Fintype D] (n degree B s C : ℕ) (hn : 0 < n) (hd : 0 < degree)
    (hs : 0 < s) (rate : ℚ) (e : D ≃ Fin (Fintype.card D))
    (table : (RefreshTie (Fin n) → Fin (B + 1)) → ℕ) (dir : RefreshTie (Fin n) → Fin (B + 1))
    (src : RefreshTie (Fin n) → ℕ) (raw : Fin n × D → ℕ) (copyAddr oldBase rawBase W : ℕ)
    (mem : ℕ → ℕ) {w : ℕ} (oldReads : ∀ i, mem (oldBase + (tieOrder n i).val) = src i)
    (rawReads : ∀ i, mem (rawBase + (arcOrder e i).val) = raw i) (small : ∀ i, src i ≤ W)
    (direction : ∀ i, (dir i).val = WireEnergyGrid.direction (src i) (univ.sup src) B s)
    (copyAt : mem copyAddr = WireEnergyGrid.copies (univ.sup src) B s)
    (room : Capacity w n (Fintype.card D) degree B s C (mem copyAddr) oldBase rawBase W
      (univ.sup table) rate) :
    let x := initial oldBase (2 * (n * n)) W rawBase (n * Fintype.card D) (degree * rate.den)
      (n * (-rate.num).toNat) (n * rate.num.toNat) (n * rate.den * C) copyAddr s mem
    ∃ y, ExecWithin w (code n B table) x y (time n (Fintype.card D) B) ∧ y.mem = mem ∧
      (y.regs result = 1 ↔ LegalRaw src degree rate C (mem copyAddr) s (table dir) raw) ∧
      (y.regs result = 0 ∨ y.regs result = 1) := by
  classical
  intro x
  let u := mem copyAddr
  let h := u * s
  let limit := u * table dir
  let oc := 2 * (n * n)
  let rc := n * Fintype.card D
  let region (memory : ℕ → ℕ) := NativeRegionAdmission.initial oldBase oc W rawBase rc h limit
    (degree * rate.den) (n * (-rate.num).toNat) (n * rate.num.toNat) (n * rate.den * C) memory
  have hf : Fits w h := room.width.of_le (Nat.le_add_right ..)
  have sp : x.regs copies = copyAddr := rfl
  have pw : x.regs power = s := rfl
  have read : x.mem copyAddr = u := rfl
  obtain ⟨a, openRun, am, ua, ha, sa⟩ : ∃ a, ExecWithin w setup x a 3 ∧
      a.mem = mem ∧ a.regs copies = u ∧ a.regs head = h ∧ a.regs scanHead = h := by
    apply WP.exists_execWithin
    wram_exec [setup, sp, pw, read, hf, h]
    exact ⟨rfl, rfl, rfl, rfl⟩
  let order := tieOrder n
  let digits := dir ∘ order.symm
  let readTable (row : Fin oc → Fin (B + 1)) := table (row ∘ order)
  have atPtr : a.regs 0 = oldBase := openRun.regs_eq (by decide)
  have hOne : a.regs 2 = 1 := openRun.regs_eq (by decide)
  have pos : 0 < h := Nat.mul_pos (by rw [show u = _ from copyAt]; exact Nat.zero_lt_succ _) hs
  have fitCopies : 0 < u := Nat.pos_of_mul_pos_right pos
  have fitTable : Fits w (readTable digits) := room.width.of_le <|
    (le_sup (f := table) (mem_univ _)).trans <|
      (Nat.le_mul_of_pos_left _ fitCopies).trans (Nat.le_add_left ..)
  have scan := NativeShapeLookup.exec readTable digits (a.comap query) atPtr ha hOne pos
    room.spanOld room.digits fitTable (by
      intro j
      have srcAt := oldReads (order.symm j)
      rw [show tieOrder n (order.symm j) = j from order.apply_symm_apply j] at srcAt
      change (dir (order.symm j)).val = a.mem (oldBase + j.val) / h + 1
      rw [am, srcAt, direction]
      change _ / (WireEnergyGrid.copies (univ.sup src) B s * s) + 1 = _ / (u * s) + 1
      rw [show u = _ from copyAt])
  obtain ⟨b, lookupRun, ⟨bm, choice⟩, keep⟩ := ExecWithin.rename_post
    (by fin_index) scan
  have sameDir : digits ∘ order = dir := funext fun i => congrArg dir (order.symm_apply_apply i)
  change b.regs bound = table (digits ∘ order) at choice
  rw [sameDir] at choice
  have upper (i : Fin 32) (hi : 6 ≤ i.val := by decide) : b.regs i = a.regs i :=
    keep i fun j eq => by fin_index
  have ub := (upper copies).trans ua
  have lit := le_sup (f := table) (mem_univ dir)
  have limLe := Nat.mul_le_mul_left u lit
  have wideLe := Nat.add_le_add_left limLe h
  have limFit := room.width.of_le ((Nat.le_add_left ..).trans wideLe)
  obtain ⟨c, store, cm, value⟩ : ∃ c, ExecWithin w cap b c 1 ∧ c.mem = b.mem ∧
      c.regs scanLimit = limit := by
    apply WP.exists_execWithin
    wram_exec [cap, ub, choice, limFit, limit]
    exact ⟨rfl, rfl⟩
  have shared : c.mem = mem := cm.trans (bm.trans am)
  have init : c.comap checker = region mem := by
    apply Data.ext _ shared
    funext j
    by_cases d : checker j = scanLimit
    · have je : j = 13 := by fin_index [scanLimit]
      subst j
      exact value
    have ck := store.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun l => l ≠ scanLimit) (by decide) _ d)
    have copy := ck.trans (upper (checker j) (by fin_index))
    by_cases h₀ : checker j = scanHead
    · have je : j = 12 := by fin_index [scanHead]
      subst j
      exact copy.trans sa
    have other : checker j ≠ head ∧ checker j ≠ copies := by
      constructor <;> fin_index [checker, head, copies]
    have orig := openRun.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun l => l ≠ scanHead ∧ l ≠ head ∧ l ≠ copies) (by decide) _ ⟨h₀, other⟩)
    refine (copy.trans orig).trans ?_
    fin_cases j <;> first | rfl | contradiction
  have scoreLe := Nat.mul_le_mul_left rc (Nat.pow_le_pow_left wideLe 2)
  have validation := NativeRegionAdmission.exec hn hd e rate C u s (table dir) W oldBase rawBase
    mem src raw oldReads rawReads small room.spanOld room.spanRaw room.oldScore
    (room.left.of_le (Nat.add_le_add_right (Nat.mul_le_mul_left _ scoreLe) _)) room.right
  change ∃ y, ExecWithin w NativeRegionAdmission.code (region mem) y _ ∧ _ at validation
  rw [← init] at validation
  obtain ⟨y, check, ⟨ym, correct, bit⟩, _⟩ := ExecWithin.rename_post
    (by fin_index) validation
  exact ⟨y, (openRun.seq (lookupRun.seq (store.seq check))).mono (by
    dsimp only [time, oc, rc]; omega),
    ym, correct, bit⟩

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.NativeTableAdmission
