/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BlockScalarCatalog
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedShrinking
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedRefreshBank

/-!
# One scalar numbering for the two stages of a block

Each prepared shrinking map uses the grid at its motif. Each refresh
map uses the template at its region. Both kinds of bank agree with the
same numerical label function, even across different networks.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.ScalarCatalog

open Geometry PortRefresh RotationMap RefreshNumbering PreparedContraction

variable {K D : Type} [Fintype D]

/-- A total numbering for use in selectors. Only values in the catalog are queried. -/
noncomputable def label [Zero K] [One K] {B : BlockTables K D} (C : B.ScalarCatalog)
    (x : K) : ℕ :=
  letI : Nonempty (Fin C.size) := ⟨C.zero.choose⟩
  (Function.invFun C.scalar x).val

variable [CommSemiring K] {B : BlockTables K D} (C : B.ScalarCatalog)

/-- Any bank using this catalog gives the same numerical selector labels. -/
theorem label_parameter {V E W F : Type} [Finite V] {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K} {place : V → W}
    {A : W → Type} {eval : PreparedContraction N M place A} {v : W}
    (bank : eval.ScalarBank v C.scalar) (m : eval.Map v) (x : (eval.mapParameters v m).Parameter) :
    C.label ((eval.mapParameters v m).scalar x) = (bank.number m x).val := by
  let : Nonempty (Fin C.size) := ⟨C.zero.choose⟩
  rw [← bank.value_eq m x]
  exact congrArg Fin.val (Function.leftInverse_invFun C.scalar.injective _)

/-- The choice of direction at each motif selects entries of the shrinking grid. -/
noncomputable def shrinkBank {n j r out : ℕ} {A : Level n (2 ^ j) (shrinkBits j r)}
    {F : Level (n * 2 ^ tagBits (2 ^ j)) out r}
    (step : ShrinkVertexStep A F) (N : A.Network K)
    (term : step.geometry.PackedTerm (step.inputNetwork N) step.layout out
      (cyclicTag (BitString.zmodEquivFin (tagBits (2 ^ j)))))
    (grid : B.grid.SelectedGridTerm (step.inputNetwork N) term)
    (v : Fin (n * 2 ^ tagBits (2 ^ j)) × BitString r) :
    (step.preparedTerm N term B.grid grid).ScalarBank v C.scalar :=
  ScalarBank.ofCovers fun m x => C.shrink (grid.direction m.motif) x

/-- The table at the chosen region supplies all the parameters of the refresh map. -/
noncomputable def refreshBank {n r d pad : ℕ}
    {L : Level n (2 ^ B.port) (B.port + r)} {N : L.Network K}
    (hn : 2 ≤ 2 ^ B.port) (nl : ∀ v i, B.graph.neighbor v i ≠ v)
    (slots : Slot D pad ≃ Fin d) (t : (plan L N).PortTerm (G := B.graph) (K := K))
    {anchor : D}
    {dir : Fin n × BitString r → RefreshTie (Fin (2 ^ B.port)) → Fin (B.resolution + 1)}
    (grid : t.FollowsGrid anchor B.table dir)
    (v : Fin (n * 2 ^ B.port) × BitString r) :
    (preparedTerm (hn := hn) (nl := nl) (slots := slots) t).ScalarBank v C.scalar :=
  let x := ((output L B.graph hn nl slots).nodes.symm v).1
  Classical.choice ((scalarBank_iff_of_table t v (B.table (dir x))
    (grid.base x) (grid.table_eq x) C.scalar).mpr (C.refresh _))

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.BlockTables.ScalarCatalog
