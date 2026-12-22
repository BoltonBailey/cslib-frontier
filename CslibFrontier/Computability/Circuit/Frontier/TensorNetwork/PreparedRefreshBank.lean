/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryPreparedRefresh
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PreparedScalarBank

/-!
# Scalar coverage at a numbered refresh position

When the region uses a fixed grid table, the existence of a scalar bank
can be checked directly on that table, before selecting any incident words.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PartyTensor PortRefresh RotationMap

variable {K D : Type} [CommSemiring K] {n p r d₀ pad : ℕ}
  {L : Level n (2 ^ p) (p + r)} {N : L.Network K}
  {ports : RotationMap (Fin (2 ^ p)) D} {hn : 2 ≤ 2 ^ p}
  {nl : ∀ v i, ports.neighbor v i ≠ v} {slots : Slot D pad ≃ Fin d₀}
  (t : (plan L N).PortTerm (G := ports) (K := K))
  (v : Fin (n * 2 ^ p) × BitString r)

/-- The bank must cover all the entries of the reference table. Its base and table
equalities are the two local fields supplied by a term following a grid. -/
theorem scalarBank_iff_of_table {base : RefreshTie (Fin (2 ^ p)) → ℕ}
    (R : RefreshTable ports base K)
    (hb : (t.template ((output L ports hn nl slots).nodes.symm v).1).base = base)
    (ht : HEq (t.template ((output L ports hn nl slots).nodes.symm v).1).table R)
    {k : ℕ} (scalar : Fin k → K) :
    Nonempty ((preparedTerm (hn := hn) (nl := nl) (slots := slots) t).ScalarBank v scalar) ↔
      ∀ i u x y, R.entry i u x y ∈ Set.range scalar := by
  subst base
  obtain rfl := eq_of_heq ht
  rw [PreparedContraction.ScalarBank.nonempty_iff]
  exact ⟨fun h i u x y => h () ⟨i, u, x, y⟩,
    fun h _ a => h a.term a.port a.demand a.supply⟩

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
