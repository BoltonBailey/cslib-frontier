/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryArcComparison
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeArcRecord
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryArcRanks
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native comparison keys for ranking bundle entries

Reuse the graph lookup's registers and its computed bundle and thickness bit.
Only the residual field is replaced in the original ordinal. CD identifiers
then receive an offset of one entire arc range.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeComparison

open WordRAM ShrinkVertexStep

private abbrev source : Fin 34 := 0
private abbrev span : Fin 34 := 1
private abbrev high : Fin 34 := 9
private abbrev lanes : Fin 34 := 11
private abbrev zero : Fin 34 := 13
private abbrev count : Fin 34 := 15
private abbrev rest : Fin 34 := 18
private abbrev old : Fin 34 := 19
private abbrev delta : Fin 34 := 20
/-- Register holding the comparison key. -/
abbrev score : Fin 34 := 21
private abbrev heavy : Fin 34 := NativeArc.heavy
private abbrev key : Fin 34 := NativeArc.key

private def finish : Code .exact 34 :=
  ram_exact[rest ← source % span; rest ← rest >>> high; rest ← rest % lanes;
    old ← rest <<< high; delta ← key % lanes; rest ← rest ^^^ delta; rest ← rest <<< high;
    score ← source - old; score ← score + rest;
    if heavy = zero then [score ← count + score] else [score ← score]]

/-- One fixed program computes a comparison key from the actual graph memory. -/
def lookup : Code .exact 34 := .seq NativeArc.lookup finish

/-- Both graph lookup and field replacement leave the scan's registers untouched. -/
theorem preserves (h : Fin 34) (lower : h.val < 18) : lookup.Preserves h :=
  ⟨NativeArc.preserves h lower,
    Code.preserves_of_writeStart (by decide : 18 ≤ finish.writeStart) lower⟩

/-- The shifts and subtraction used by both comparison programs fit in the
source word or the public lane span and compute the residual replacement. -/
theorem replaceResidual_steps {w j r : ℕ} (src key : ℕ) (input : Fits w src)
    (space : Fits w (2 ^ shrinkBits j r)) :
    let h := residualStart j
    let g := src % 2 ^ shrinkBits j r
    let a := (g >>> h) % 2 ^ r
    let t := key % 2 ^ r
    let b := a ^^^ t
    Fits w g ∧ Fits w (g >>> h) ∧ Fits w a ∧ Fits w t ∧ Fits w b ∧
      Fits w (a <<< h) ∧ Fits w (b <<< h) ∧ a <<< h ≤ src ∧
      Fits w (src - (a <<< h)) ∧ src - (a <<< h) + (b <<< h) = replaceResidual j r src key := by
  intro h g a t b
  have lane : Fits w g := input.of_le (Nat.mod_le ..)
  have old : a < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have delta : t < 2 ^ r := Nat.mod_lt _ (Nat.two_pow_pos _)
  have moved : b < 2 ^ r := Nat.xor_lt_two_pow old delta
  have shifted {m : ℕ} (hm : m < 2 ^ r) : Fits w (m <<< h) := by
    apply space.of_le
    rw [Nat.shiftLeft_eq]
    refine (Nat.mul_le_mul_right _ hm.le).trans_eq ?_
    rw [Nat.mul_comm, ← pow_add]
    simp only [shrinkBits, h, Nat.add_assoc]
  have raw {m : ℕ} (hm : m < 2 ^ r) := (shifted hm).of_le Nat.le_shiftLeft
  have subtract : a <<< h ≤ src := by
    rw [Nat.shiftLeft_eq]
    apply (Nat.mul_le_mul_right _ (Nat.mod_le (g >>> h) _)).trans
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_mul_le_self ..).trans (Nat.mod_le ..)
  refine ⟨lane, lane.of_le (Nat.shiftRight_le g h), raw old, raw delta, raw moved,
    shifted old, shifted moved, subtract, input.of_le (Nat.sub_le ..), ?_⟩
  simp only [replaceResidual, b, a, t, g, h, window, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.mul_comm]

private theorem finish_exec {w n j r : ℕ} (u : Fin (arcCount n j r))
    (v : Fin (bundleCount n j r)) (flag : Bool) (x : Data 34)
    (ru : x.regs source = u.val) (rs : x.regs span = 2 ^ shrinkBits j r)
    (rh : x.regs high = residualStart j) (rl : x.regs lanes = 2 ^ r)
    (rv : x.regs key = v.val) (rf : x.regs heavy = flag.toNat)
    (rz : x.regs zero = 0) (rc : x.regs count = arcCount n j r)
    (bound : Fits w (2 * arcCount n j r)) :
    ∃ y, ExecWithin w finish x y 12 ∧ y.mem = x.mem ∧
      y.regs score = comparisonWord (arcCount n j r) flag (relativeTicket j r u v) := by
  have uf := bound.of_le (u.isLt.le.trans (Nat.le_mul_of_pos_left _ Nat.zero_lt_two))
  have spanFit : Fits w (2 ^ shrinkBits j r) := bound.of_le
    ((Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right (Nat.zero_lt_of_lt u.isLt))).trans
      (Nat.le_mul_of_pos_left _ Nat.zero_lt_two))
  have residual := replaceResidual_steps u.val v.val uf spanFit
  have ticket := replaceResidual_eq j r u v.val
  have keyBound : relativeTicket j r u v < arcCount n j r := by
    obtain ⟨⟨edge, x⟩, rfl⟩ := (arcNumber n _ _).surjective u
    obtain ⟨bundle, rfl⟩ := (bundleNumber n j r).surjective v
    rw [relativeTicket_eq]
    exact Fin.isLt _
  have joined := bound.of_le ((Nat.add_le_add_left keyBound.le _).trans_eq (Nat.two_mul _).symm)
  have small := joined.of_le (Nat.le_add_left ..)
  cases flag <;> apply WP.exists_execWithin <;>
    wram_exec [finish, ru, rs, rh, rl, rv, rf, rz, rc, residual, ticket, joined, small] <;>
      exact ⟨rfl, rfl⟩

variable {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
  {B : Level (n * 2 ^ tagBits (2 ^ j)) out r} {T : Tables} (step : ShrinkVertexStep A B)

/-- All fields and both endpoint colors are read from the installed graph tables.
The key is exactly the one whose rank indexes the weighted contraction. -/
theorem lookup_exec {w limit : ℕ} (u : Fin (arcCount n j r)) (x : Data 34)
    (cfg : NativeArc.Ready T j r u.val x) (cnt : x.regs 15 = arcCount n j r)
    (alloc : T.Allocated n (2 ^ j) limit) (room : Fits w limit) (graph : T.Holds step x.mem)
    (src : Fits w (2 * arcCount n j r)) :
    ∃ y, ExecWithin w lookup x y 54 ∧ y.mem = x.mem ∧
      y.regs score = step.recordComparison (step.arcGroup u) u := by
  obtain ⟨⟨a, lane⟩, rfl⟩ := (arcNumber n _ _).surjective u
  let u := arcNumber n _ _ (a, lane)
  have query := NativeArc.lookup_exec step u x cfg alloc room graph
    (src.of_le (by omega))
  simp only [u, Equiv.symm_apply_apply] at query
  obtain ⟨z, run, zm, keyAt, flag⟩ := query
  have saved (h : Fin 34) (hh : h.val < 18 := by decide) :=
    run.regs_eq (NativeArc.preserves h hh)
  have arg (h : Fin 34) (hh : h.val < 15 := by decide) :=
    (saved h (by omega)).trans (cfg h hh)
  obtain ⟨y, calcKey, mem, value⟩ := finish_exec u (step.arcGroup u) (step.arcRecord a lane).1 z
    (arg 0) (arg 1) (arg 9) (arg 11) keyAt flag (arg 13) ((saved 15).trans cnt) src
  refine ⟨y, run.seq calcKey, mem.trans zm, ?_⟩
  simpa only [recordComparison, u, Equiv.symm_apply_apply] using value

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.PlacementTable.NativeComparison
