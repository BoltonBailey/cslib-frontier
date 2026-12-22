/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRoutedBase
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeNextShrinkLabels
public import CslibFrontier.Computability.WordRAM.CheckedChoice

/-!
# Initialize the next shrinking block only on acceptance

The preceding decision leaves its route tape in memory. On success
the writer extracts one base dart per lane fiber and computes the two
labels. The first counter of the extraction pass doubles as the zero
register for the guard. Rejection skips the entire writer.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeNextLabels

open WordRAM PlacementTable ShrinkVertexStep

/-- The route extraction and label passes use a fixed pair of register banks. -/
@[expose] def routeRegs (G : Arrays) (n j r rb : ℕ) : Fin (14 + 50) → ℕ :=
  let bd := n * 2 ^ j
  let args := NativeRoutedBase.initial G rb bd (2 ^ shrinkBits j r) (2 ^ j) 0
  (args.banks (initial G n j (G.inverse + bd) 0).regs).regs

/-- Route extraction followed by owner labeling, before the choice guard. -/
@[expose] def linkTime (n j : ℕ) := 15 * (n * 2 ^ j) + 2 + time n j

/-- At a fixed degree one copy of the single-vertex clock per vertex covers
the entire graph link, including the fixed overhead of all four passes. -/
theorem linkTime_le (n j : ℕ) (hn : 0 < n) : linkTime n j ≤ n * linkTime 1 j := by
  have eq : linkTime n j + n * 8 = n * linkTime 1 j + 8 := by
    simp only [linkTime, time]
    ring
  have fixed : 8 ≤ n * 8 := Nat.le_mul_of_pos_left _ hn
  omega

/-- Use a decoded route image to initialize the owner tables. The prefix below
the graph is unchanged on both branches, including the entire route tape. -/
theorem checked_route {I : Type*} {n j r out k w t rb : ℕ}
    {A : I → Level n (2 ^ j) (shrinkBits j r)}
    {B : I → Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (source : ∀ i, ShrinkVertexStep (A i) (B i))
    {p : Code .exact k} {x y : Data k} (run : ExecWithin w p x y t)
    (flag : Fin k) (choice : Option I) (bit : y.regs flag = choice.isSome.toNat)
    (G : Arrays)
    (routes : ∀ i, choice = some i → ∀ a : Fin (n * 2 ^ j),
      y.mem (rb + a.val * 2 ^ shrinkBits j r) = (A i).routedZero a)
    (routeEnd : rb + n * 2 ^ j * 2 ^ shrinkBits j r ≤ G.targets)
    (targets : G.targets + n * 2 ^ j ≤ G.shifts) (shifts : G.shifts + n * 2 ^ j ≤ G.inverse) :
    let bd := n * 2 ^ j
    let labels := G.inverse + bd
    let tables := output G n j labels
    let endAddr := frontier n j labels
    Fits w endAddr →
    ∃ z, ExecWithin w (CheckedChoice.writer p flag (NativeRoutedBase.code.followedBy (code j))
          (Fin.castAdd 50 (0 : Fin 14))) (x.banks (routeRegs G n j r rb)) z
        (t + (if choice.isSome then linkTime n j + 1 else 2)) ∧
      z.regs (flag.castAdd (14 + 50)) = choice.isSome.toNat ∧
      (choice = none → z.mem = y.mem) ∧
      (∀ b < G.targets, z.mem b = y.mem b) ∧
      ∀ i, choice = some i → tables.toTables.Allocated n (2 ^ j) endAddr ∧
        tables.toTables.Holds (source i) z.mem ∧ Graph (A i) tables z.mem := by
  intro bd labels tables endAddr room
  have lim : labels ≤ endAddr := by
    change labels ≤ labels + 2 * (n * 2 ^ j) + n + n + length (2 ^ j)
    omega
  have below : G.shifts + bd ≤ labels := shifts.trans (Nat.le_add_right ..)
  have first := targets.trans ((Nat.le_add_right ..).trans below)
  have lanes (hn : 0 < n) : Fits w (2 ^ shrinkBits j r) := by
    apply room.of_le
    have len := Nat.le_mul_of_pos_left (2 ^ shrinkBits j r) (Nat.mul_pos hn (Nat.two_pow_pos j))
    exact len.trans ((Nat.le_add_left ..).trans (routeEnd.trans
      ((Nat.le_add_right ..).trans (first.trans lim))))
  let P (i : I) (a : Data (14 + 50)) :=
    (∀ b < G.targets, a.mem b = y.mem b) ∧ tables.toTables.Allocated n (2 ^ j) endAddr ∧
      tables.toTables.Holds (source i) a.mem ∧ Graph (A i) tables a.mem
  obtain ⟨z, both, verdict, skip, ok⟩ := CheckedChoice.exec_writer
    (q := NativeRoutedBase.code.followedBy (code j)) (u := linkTime n j)
    flag (Fin.castAdd 50 (0 : Fin 14)) (routeRegs G n j r rb) run rfl choice bit P (by
      intro i hit
      obtain ⟨a, extract, graph, frame⟩ := NativeRoutedBase.exec (A i) G y.mem (routes i hit)
        routeEnd targets shifts (room.of_le lim)
      obtain ⟨b, label, ready, held, routed, keep⟩ :=
        exec (source i) G a.mem graph first le_rfl below room lanes
      obtain ⟨c, joined, view⟩ := extract.followedBy label rfl
      have same : c.mem = b.mem := congrArg Data.mem view
      refine ⟨c, joined, ?_, ready, same.symm ▸ held, same.symm ▸ routed⟩
      intro u hu
      exact (congrFun same u).trans ((keep u (hu.trans_le
        ((Nat.le_add_right ..).trans first))).trans (frame u (.inl hu))))
  refine ⟨z, both, verdict, fun h => congrArg Data.mem (skip h), ?_, fun i h => (ok i h).2⟩
  cases h : choice with
  | none => exact fun b _ => congrFun (congrArg Data.mem (skip h)) b
  | some i => exact (ok i h).1

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.ForbiddenRows.NativeNextLabels
