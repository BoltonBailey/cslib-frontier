/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.PackedCheckerGraph

/-!
# The canonical packed checker contraction evaluates the Boolean circuit

The contraction sums over all vertex-port assignments with the emitted pair
equalities and the externally pinned values. For each fixed circuit input the
product of the native checker counts selects one complete assignment. Its
dedicated output ports give the exact evaluated circuit outputs.

## Main definitions

* `PortAssignment.raw` reads a three-port assignment by its flat address.
* `packedGraphContraction` weights each admissible assignment by the product of checker counts
  and a function of its `exteriorValues`.

* `PortAssignment.raw_port` recovers the original value at every vertex port.

## Main results

* `exists_packedGraphContraction` supplies one valid checker program for every circuit
  and integer-valued output weight, at widths that accommodate the checker description.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal Jobs.CheckerPins

variable {n o : ℕ} (c : Circuit signature n o)

/-- Assign a Boolean to each raw vertex port in the canonical graph. -/
abbrev PortAssignment := Fin (checkerVertexCount c) → BitString 3

/-- Read a valid raw port address, using false outside the allocated graph. -/
def PortAssignment.raw (a : PortAssignment c) (p : ℕ) : Bool :=
  if hv : p / 3 < checkerVertexCount c then
    a ⟨p / 3, hv⟩ ⟨p % 3, Nat.mod_lt _ (by decide)⟩
  else false

/-- Encoding and decoding the three ports of a vertex preserves all their values. -/
theorem PortAssignment.raw_port (a : PortAssignment c)
    (v : Fin (checkerVertexCount c)) (j : Fin 3) :
    a.raw c (3 * v.val + j.val) = a v j := by
  have hj := j.isLt
  have hd : (3 * v.val + j.val) / 3 = v.val := by omega
  have hm : (3 * v.val + j.val) % 3 = j.val := by omega
  simp only [PortAssignment.raw, hd, hm, v.isLt, dite_true]

private def evaluatedPorts (base : ℕ) (x : BitString n) : PortAssignment c :=
  fun v j => labels c (L := consumerLayout c base) (consumerOrder c) x (3 * v.val + j.val)

private theorem evaluatedPorts_raw (base : ℕ) (x : BitString n) :
    (evaluatedPorts c base x).raw c =
      labels c (L := consumerLayout c base) (consumerOrder c) x := by
  funext p
  unfold PortAssignment.raw
  split
  · change labels c (L := consumerLayout c base) (consumerOrder c) x (3 * (p / 3) + p % 3) = _
    rw [Nat.div_add_mod]
  · exact (labels_outside c (L := consumerLayout c base) (consumerOrder c) x p
      (Nat.le_of_not_lt ‹_›)).symm

/-- Read the output bits from the dedicated copy port of each output vertex. -/
@[expose] def exteriorValues (bits : ℕ → Bool) : BitString o :=
  fun j => bits (3 * (n + c.size + j.val) + 1)

open scoped Classical in
/-- Contract the actual fixed signed checker templates with the emitted raw matching and
the pinned exterior inputs. The continuation uses the literal exterior output slots. -/
@[expose] noncomputable def packedGraphContraction (program : Desc) (width base : ℕ)
    (rest : ℕ → ℕ) (x : BitString n) (value : BitString o → ℤ) : ℤ :=
  let L := consumerLayout c base
  let records := checkerRecords c
  let words := checkerWords program width records
  ∑ a : PortAssignment c,
    if (PairRelations L (circuitConsumerMemory c L (consumerOrder c) rest) (a.raw c) ∧
        ExteriorPins c x (a.raw c)) then
      (words.map (fun word => Signed.universalCount (word.map (Sum.elim id (a.raw c))))).prod *
        value (exteriorValues c (a.raw c))
    else 0

/-- A fixed signed checker family, with matching and exterior pins as generated from the
circuit, has the accepting multiplicity of the Boolean graph for every exterior weight. -/
theorem exists_packedGraphContraction :
    ∃ program : Desc, Signed.valid program ∧ ∀ {n o : ℕ} (c : Circuit signature n o)
      (width base : ℕ) (rest : ℕ → ℕ) (x : BitString n)
      (value : BitString o → ℤ),
      2 * ((delimit (eDesc program)).length + 1) ≤ width →
      packedGraphContraction c program width base rest x value =
        value (c.eval interpretation x) := by
  classical
  obtain ⟨program, hvalid, hcount⟩ := exists_checkerWords_count
  refine ⟨program, hvalid, fun {n o} c width base rest x value hh => ?_⟩
  let L := consumerLayout c base
  let order := consumerOrder c
  let a₀ := evaluatedPorts c base x
  have hW : L.wireCount = n + c.size + o := rfl
  have hcanon : CompleteChecks (L := L) c order rest x (a₀.raw c) := by
    rw [evaluatedPorts_raw]
    exact labels_complete c order rest x hW
  unfold packedGraphContraction
  dsimp only
  rw [Finset.sum_eq_single_of_mem a₀ (Finset.mem_univ _)]
  · obtain ⟨hp, hx, hall⟩ := (checkerRecords_iff c base rest x _).mp hcanon
    have hv : exteriorValues c (a₀.raw c) = c.eval interpretation x := by
      funext j
      exact hcanon.outputCopy_eq j
    rw [ite_eq_left ⟨hp, hx⟩, (hcount width _ _ hh).2, ite_eq_left hall, one_mul, hv]
  · intro a _ hne
    split
    next hp =>
      rw [(hcount width _ _ hh).2, ite_eq_right, zero_mul]
      intro hall
      have ha := (checkerRecords_iff c base rest x _).mpr ⟨hp.1, hp.2, hall⟩
      apply hne
      funext v j
      exact (PortAssignment.raw_port c a v j).symm.trans
        ((ha.port_eq hcanon hW v j).trans (PortAssignment.raw_port c a₀ v j))
    next => rfl

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
