/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeBaseColors
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkBasePlacement
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeKeyRows
import CslibFrontier.Foundations.Data.Fin.Prod
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.PreservesMask
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Native incidence rows from the exact directed base arrays

For each dart in base-major order, write its outgoing and incoming neighbors
in the two consecutive words of the incidence table. The incoming neighbor
is the base of the source ordinal read from the inverse array.

`NativeIncidences.exec` produces the neighbor table expected by
`NativeBaseColors.exec`. The scan works for any degree and uses no lane data.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.NativeIncidences

open WordRAM

private def signedSlot (d : ℕ) : Fin d ⊕ Fin d ≃ Fin d × Fin 2 where
  toFun
    | .inl i => (i, 0)
    | .inr i => (i, 1)
  invFun a := if a.2 = 0 then .inl a.1 else .inr a.1
  left_inv := by rintro (i | i) <;> rfl
  right_inv := by rintro ⟨i, h⟩; fin_cases h <;> rfl

/-- The neighbor bank interleaves outgoing and incoming directions for each local slot. -/
def slotNumber (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (Fintype.card (Fin d ⊕ Fin d)) :=
  ((signedSlot d).trans finProdFinEquiv).trans (finCongr (by simp [Nat.mul_two]))

private theorem degree_eq (d : ℕ) : Fintype.card (Fin d ⊕ Fin d) = 2 * d := by
  simp [Nat.two_mul]

private theorem outIndex {d : ℕ} (i : Fin d) :
    (slotNumber d (.inl i)).val = 2 * i.val := by
  change 0 + 2 * i.val = _
  rw [Nat.zero_add]

private theorem inIndex {d : ℕ} (i : Fin d) :
    (slotNumber d (.inr i)).val = 2 * i.val + 1 := by
  change 1 + 2 * i.val = _
  rw [Nat.add_comm]

private abbrev cursor : Fin 10 := 0
private abbrev stop : Fin 10 := 1
private abbrev degree : Fin 10 := 2
private abbrev targets : Fin 10 := 3
private abbrev inverse : Fin 10 := 4
private abbrev table : Fin 10 := 5
private abbrev one : Fin 10 := 6
private abbrev ptr : Fin 10 := 7
private abbrev outWord : Fin 10 := 8
private abbrev inWord : Fin 10 := 9

private def visit : Code .exact 10 := ram_exact[
  ptr ← targets + cursor; outWord ← *ptr; ptr ← inverse + cursor; inWord ← *ptr;
  inWord ← inWord / degree; ptr ← cursor + cursor; ptr ← table + ptr; *ptr ← outWord;
  ptr ← ptr + one; *ptr ← inWord; cursor ← cursor + one]

/-- Fixed scan of outgoing and incoming base-neighbor words. -/
def code : Code .exact 10 := .loop (.lt cursor stop) visit

/-- The graph addresses, number of base darts, degree and output frontier. -/
@[expose] def initial (dst inv n d base : ℕ) (mem : ℕ → ℕ) : Data 10 :=
  ⟨![0, n * d, d, dst, inv, base, 1, 0, 0, 0], mem⟩

variable {n d w : ℕ}

private theorem holds_of_pairs (P : Equiv.Perm (Fin n × Fin d))
    (colors : NativeBaseColors.Arrays) (mem : ℕ → ℕ)
    (data : ∀ i : Fin (n * d),
      mem (colors.arcs + 2 * i.val) = (P (finProdFinEquiv.symm i)).1.val ∧
      mem (colors.arcs + 2 * i.val + 1) = (P.symm (finProdFinEquiv.symm i)).1.val) :
    NativeBaseColors.Holds (incidences P) (slotNumber d).symm colors mem := by
  intro v h
  obtain ⟨i, rfl⟩ := (slotNumber d).surjective h
  rw [Equiv.symm_apply_apply]
  have row (i : Fin d) : v.val * (2 * d) + 2 * i.val = 2 * (finProdFinEquiv (v, i)).val := by
    change _ = 2 * (i.val + d * v.val)
    ring
  cases i with
  | inl i =>
    rw [outIndex, degree_eq, Nat.add_assoc, row]
    simpa only [Equiv.symm_apply_apply, RotationMap.neighbor, incidences]
      using (data (finProdFinEquiv (v, i))).1
  | inr i =>
    rw [inIndex, degree_eq, ← Nat.add_assoc, Nat.add_assoc colors.arcs, row]
    simpa only [Equiv.symm_apply_apply, RotationMap.neighbor, incidences]
      using (data (finProdFinEquiv (v, i))).2

/-- Build the physical neighbor rows without changing any source cells. The target
array gives a vertex, while the inverse array stores a full source dart ordinal. -/
theorem exec (P : Equiv.Perm (Fin n × Fin d)) (dst inv : ℕ) (colors : NativeBaseColors.Arrays)
    (mem : ℕ → ℕ)
    (targetAt : ∀ p, mem (dst + (finProdFinEquiv p).val) = (P p).1.val)
    (inverseAt : ∀ p, mem (inv + (finProdFinEquiv p).val) = (finProdFinEquiv (P.symm p)).val)
    (targetsEnd : dst + n * d ≤ colors.arcs) (inverseEnd : inv + n * d ≤ colors.arcs)
    (room : Fits w (colors.arcs + 2 * (n * d))) :
    ∃ y, ExecWithin w code (initial dst inv n d colors.arcs mem) y (13 * (n * d) + 2) ∧
      NativeBaseColors.Holds (incidences P) (slotNumber d).symm colors y.mem ∧
      ∀ l, l < colors.arcs ∨ colors.arcs + 2 * (n * d) ≤ l → y.mem l = mem l := by
  let base := colors.arcs
  let count := n * d
  let x := initial dst inv n d base mem
  let old := (finProdFinEquiv (m := n) (n := d)).symm
  let target (i : Fin count) := (P (old i)).fst.val
  let source (i : Fin count) := (P.symm (old i)).fst.val
  let fixed (z : Data 10) := ∀ k : Fin 10, 1 ≤ k.val ∧ k.val ≤ 6 → z.regs k = x.regs k
  have advance (z : Data 10) (i : Fin count) (current : z.regs cursor = i.val)
      (cfg : fixed z) (frame : ∀ a < base, z.mem a = mem a) :
      ∃ y, ExecWithin w visit z y 11 ∧ y.regs cursor = i.val + 1 ∧ fixed y ∧
        y.mem = Function.update (Function.update z.mem (base + 2 * i.val) (target i))
          (base + 2 * i.val + 1) (source i) := by
    have atD : z.regs degree = d := cfg degree (by decide)
    have atT : z.regs targets = dst := cfg targets (by decide)
    have atI : z.regs inverse = inv := cfg inverse (by decide)
    have atBase : z.regs table = base := cfg table (by decide)
    have atOne : z.regs one = 1 := cfg one (by decide)
    let p := old i
    let incoming := P.symm p
    let word := (finProdFinEquiv incoming).val
    have wordEq : word / d = source i := finProdFinEquiv_val_div incoming
    have nonzero : d ≠ 0 := (Nat.zero_le _ |>.trans_lt p.snd.isLt).ne'
    have indexLt := i.isLt
    have readT : z.mem (dst + i.val) = target i := by
      rw [frame _ (by omega)]
      simpa only [p, old, Equiv.apply_symm_apply] using targetAt p
    have readI : z.mem (inv + i.val) = word := by
      rw [frame _ (by omega)]
      simpa only [p, old, Equiv.apply_symm_apply] using inverseAt p
    have fitT : Fits w (dst + i.val) := room.of_le (by omega)
    have fitI : Fits w (inv + i.val) := room.of_le (by omega)
    have fitWord : Fits w word := room.of_le (by have := (finProdFinEquiv incoming).isLt; omega)
    have fitIn : Fits w (base + (i.val + i.val) + 1) := room.of_le (by omega)
    have fitNext : Fits w (i.val + 1) := room.of_le (by omega)
    let written := Function.update (Function.update z.mem (base + 2 * i.val) (target i))
      (base + 2 * i.val + 1) (source i)
    obtain ⟨y, run, yIdx, ym⟩ : ∃ y, ExecWithin w visit z y 11 ∧
        y.regs cursor = i.val + 1 ∧ y.mem = written := by
      wram_exec [visit, current, atD, atT, atI, atBase, atOne, readT, readI, fitT, fitI,
        fitWord, wordEq, nonzero, fitIn, fitNext]
      exact ⟨rfl, by simp only [written, Nat.two_mul]; rfl⟩
    refine ⟨y, run, yIdx, ?_, ym⟩
    intro k hk
    exact (run.regs_eq (Code.preserves_of_preservesAllPred
      (P := fun k => 1 ≤ k.val ∧ k.val ≤ 6) (by decide) k hk)).trans (cfg k hk)
  obtain ⟨y, run, _, data, frame⟩ := BinaryLane.PlacementTable.scanPairs (base := base)
    cursor stop visit target source fixed x rfl (fun _ _ => rfl)
    (fun _ cfg => cfg stop (by decide)) advance
  exact ⟨y, run, holds_of_pairs P colors _ data, frame⟩

end Cslib.Circuits.Frontier.ShrinkPacking.NativeIncidences
