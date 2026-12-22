/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshRegionScan
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRefreshGridCopies
public import CslibFrontier.Computability.WordRAM.ClearExact

/-!
# The physical refresh shape from the exact terminal graph

The program `code` starts at `initial`, clears the maximum tape and visits both ends
of every numbered dart. It writes the grid copy counts to a second tape. The theorem
`exec` bounds the run by `time` and uses `regionMaximum_le` to bound the copy counts.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeShape

open WordRAM ShrinkVertexStep NativeIndexedPayload PlacementTable

/-- Four clear registers, fifteen scan registers and eight copy-count registers. -/
def code : Code .exact 27 :=
  (ClearExact.code.followedBy NativeRegionScan.code).followedBy NativeGridCopies.code

/-- The three bank configurations are public and depend only on tape bases and parameters. -/
@[expose] def initial (T : NativeRegionScan.Arrays) (copies n p r B s : ℕ)
    (mem : ℕ → ℕ) : Data 27 :=
  Data.banks
    (Data.banks (ClearExact.input T.maxima (n * 2 ^ r) mem)
      (NativeRegionScan.initial T n p r mem).regs)
    (NativeGridCopies.initial T.maxima copies (n * 2 ^ r) B s mem).regs

/-- A linear region cost in addition to the single pass over old numbered darts. -/
@[expose] def time (n p r : ℕ) : ℕ :=
  4 * (n * 2 ^ r) + 2 + (31 * (n * 2 ^ p * 2 ^ (p + r)) + 2) + (9 * (n * 2 ^ r) + 2)

variable {n p r : ℕ} {K : Type} {L : Level n (2 ^ p) (p + r)} {N : L.Network K}

/-- The dense maximum computed for each region obeys any bound on the actual old wires. -/
theorem regionMaximum_le (W : ℕ) (bounded : ∀ e, N.width e ≤ W) (v : Fin n) (g : BitString r) :
    Finset.univ.sup ((plan L N).blockWidth (v, g)) ≤ W := by
  rw [← incidentWidth_sup]
  apply Finset.sup_le
  intro e _
  unfold incidentWidth
  split
  · exact bounded e
  · exact Nat.zero_le _

/-- Compute each region's actual maximum and grid copy count from the numbered terminal graph.
Every memory cell outside the two output tapes is preserved. -/
theorem exec {w : ℕ} (T : NativeRegionScan.Arrays) (copies B s W : ℕ) (mem : ℕ → ℕ)
    (oldWidths : ∀ e, mem (T.width + (arcNumber _ _ _ e).val) = N.width e)
    (oldRoutes : ∀ e, mem (T.route + (arcNumber _ _ _ e).val) = (arcNumber _ _ _ (L.route e)).val)
    (layout : NativeRegionScan.Layout T (n * 2 ^ p * 2 ^ (p + r)))
    (before : T.maxima + n * 2 ^ r ≤ copies) (room : Fits w (copies + n * 2 ^ r))
    (den : s * B ≠ 0) (bound : ∀ e, N.width e ≤ W)
    (valueRoom : Fits w (WireEnergyGrid.copies W B s)) :
    ∃ y, ExecWithin w code (initial T copies n p r B s mem) y (time n p r) ∧
      (∀ v g, y.mem (T.maxima + regionNumber v g) =
        Finset.univ.sup ((plan L N).blockWidth (v, g))) ∧
      (∀ v g, y.mem (copies + regionNumber v g) =
        WireEnergyGrid.copies (Finset.univ.sup ((plan L N).blockWidth (v, g))) B s) ∧
      ∀ a, (a < T.maxima ∨ T.maxima + n * 2 ^ r ≤ a) →
        (a < copies ∨ copies + n * 2 ^ r ≤ a) → y.mem a = mem a := by
  let blocks := n * 2 ^ r
  have maxRoom := room.of_le (before.trans (Nat.le_add_right ..))
  obtain ⟨a, clearRun, cleared⟩ := ClearExact.exec T.maxima blocks mem maxRoom
  have clearWithin : ExecWithin w ClearExact.code
      (ClearExact.input T.maxima blocks mem) a (4 * blocks + 2) :=
    ⟨_, le_rfl, clearRun⟩
  have clearFrame (b : ℕ) (out : b < T.maxima ∨ T.maxima + blocks ≤ b) : a.mem b = mem b := by
    rw [cleared, clear_of_not_owns (by dsimp only [Block.Owns]; omega)]
  have aw (e : Arc n (2 ^ p) (p + r)) : a.mem (T.width + (arcNumber _ _ _ e).val) = N.width e :=
    (clearFrame _ (.inl ((Nat.add_lt_add_left (Fin.isLt _) _).trans_le layout.width))).trans
      (oldWidths e)
  have ar (e : Arc n (2 ^ p) (p + r)) : a.mem (T.route + (arcNumber _ _ _ e).val) =
      (arcNumber _ _ _ (L.route e)).val :=
    (clearFrame _ (.inl ((Nat.add_lt_add_left (Fin.isLt _) _).trans_le layout.route))).trans
      (oldRoutes e)
  have zero (k : ℕ) (hk : k < blocks) : a.mem (T.maxima + k) = 0 := by
    rw [cleared]
    exact clear_of_owns ⟨Nat.le_add_right .., Nat.add_lt_add_left hk _⟩
  obtain ⟨b, scan, maxima, scanFrame⟩ := NativeRegionScan.exec T a.mem aw ar layout maxRoom zero
  have valueFit (i : ℕ) (hi : i < blocks) :
      Fits w (WireEnergyGrid.copies (b.mem (T.maxima + i)) B s) := by
    obtain ⟨⟨v, g⟩, atI⟩ := (regionNumber_bijective n r).surjective ⟨i, hi⟩
    have i_eq : (regionNumber v g).val = i := congrArg Fin.val atI
    rw [← i_eq, maxima]
    exact valueRoom.of_le (Nat.add_le_add_right
      (Nat.div_le_div_right (regionMaximum_le W bound v g)) 1)
  obtain ⟨c, copyRun, copyCounts, copyFrame⟩ :=
    NativeGridCopies.exec T.maxima copies blocks B s b.mem before room den valueFit
  obtain ⟨ab, scanClear, view⟩ := clearWithin.followedBy scan rfl
  obtain ⟨y, run, copyView⟩ :=
    scanClear.followedBy copyRun (congrArg Data.mem view).symm
  have lastMem : y.mem = c.mem := congrArg Data.mem copyView
  have regionLt (v : Fin n) (g : BitString r) : (regionNumber v g).val < blocks :=
    (regionNumber v g).isLt
  refine ⟨y, run, ?_, ?_, ?_⟩
  · intro v g
    have below := (Nat.add_lt_add_left (regionLt v g) T.maxima).trans_le before
    rw [lastMem, copyFrame _ (.inl below), maxima]
  · intro v g
    rw [lastMem, copyCounts _ (regionLt v g), maxima]
  · intro a oldMax oldCopy
    rw [lastMem, copyFrame _ oldCopy, scanFrame _ oldMax, clearFrame _ oldMax]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering.NativeShape
