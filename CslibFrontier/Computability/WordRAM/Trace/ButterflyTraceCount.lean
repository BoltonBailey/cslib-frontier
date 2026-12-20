/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BinaryJobs
public import CslibFrontier.Computability.WordRAM.Randomized.SampleBits
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyMemory

/-!
# Native binary paths counted through physical memory replay

A public binary path is generated from the registers alone, and its chronological memory
log, padded to `2 ^ (h + low)` rows, enters a physical butterfly sorter of that fixed size.
The sorter's bucket checks perform the memory-consistency part of the verification, so
weighting each generated path by the contracted network and by an arbitrary terminal weight
gives the weight that the Boolean sorting verifier `verifyJobs` assigns. Summed over all slot
assignments, this is the native binary execution sum.

## Main definitions

* `pathWeight`: the network contraction times the terminal weight of a generated path.
* `accepts`: the indicator of halting with output one.

## Main results

* `sum_native`: summing `pathWeight` over slot assignments gives the native path sum.
* `ordinary_path`: for an ordinary program, `pathWeight` with weight `accepts` is the
  acceptance indicator of native replay on that slot assignment.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 14,
  encoding a random access trace and compressing the larger clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Memory

open Jobs BinaryChoice Probe

variable {h low : ℕ} {B : Basis} {r : ℕ}

/-- A memory log that fits the reserved rows contracts to the indicator of its replay, even
from a dirty initial memory. -/
private theorem contraction_reservedRows (R : Type*) [CommSemiring R] (hh : 0 < h) (a w : ℕ)
    (log : List Probe) (m : ℕ → ℕ) (hl : log.length ≤ 2 ^ (h + low))
    (hs : ∀ q ∈ log, Fits a q.address ∧ Fits w q.value) (hm : ∀ i, Fits w (m i)) :
    (network R h low a w (reservedRows (h + low) log m) m).contraction =
      if (replayMemory log m).isSome then 1 else 0 := by
  have fit := reservedRows_fits (d := h + low) (m := m) hs (hm 0)
  simpa only [ofFn_reservedRows _ _ _ hl, replayMemory_padded] using
    contraction_replay R hh a w _ m (fun i => (fit i).1) (fun i => (fit i).2) (fun i => hm _)

/-- A locally generated history receives its terminal weight multiplied by its
physical butterfly contraction. Failed register checks have zero weight. -/
@[expose] noncomputable def pathWeight {R : Type*} [CommSemiring R] (h low w t : ℕ)
    (p : List (Instruction B r)) (s : Registers r) (m : ℕ → ℕ) (f : JobPath r → R)
    (xs : Fin t → Slot w) : R :=
  (generate w p t xs (.next s)).elim 0 fun z =>
    (network R h low w w (reservedRows (h + low) z.log m) m).contraction * f z.toJobPath

/-- On each slot assignment the physical replay tests give the weight of `verifyJobs`. -/
private theorem pathWeight_eq {R : Type*} [CommSemiring R] (hh : 0 < h) (w t : ℕ)
    (p : List (Instruction B r)) (s : Registers r) (m : ℕ → ℕ) (f : JobPath r → R)
    (xs : Fin t → Slot w) (ht : t ≤ 2 ^ (h + low)) (hb : (s.attach m).data.Bounded w) :
    pathWeight h low w t p s m f xs = (verifyJobs w p t xs s m).elim 0 f := by
  unfold pathWeight verifyJobs
  have bound := fun z hz => generate_log_bound w p t xs s hb.1 (z := z) hz
  rw [sortGenerated_eq_replay w t m _ hb.2 bound]
  cases hg : generate w p t xs (.next s) with
  | none => rfl
  | some z =>
    obtain ⟨hl, hs⟩ := bound z hg
    simp only [Option.elim_some, Option.bind_some,
      contraction_reservedRows R hh w w _ m (hl.trans ht) hs hb.2]
    split <;> simp

/-- Summing the physical path weights over all slot assignments gives the native binary
execution sum of the terminal weights, with multiplicities. -/
theorem sum_native {R : Type*} [CommSemiring R] (hh : 0 < h) (w t : ℕ)
    (p : List (Instruction B r)) (s : Registers r) (m : ℕ → ℕ) (f : JobPath r → R)
    (ht : t ≤ 2 ^ (h + low)) (hb : (s.attach m).data.Bounded w) :
    ∑ xs : Fin t → Slot w, pathWeight h low w t p s m f xs =
      ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w p t (.running (s.attach m)))).map (fun o => o.elim 0 f)).sum := by
  simp_rw [pathWeight_eq hh w t p s m f _ ht hb]
  exact sum_verifyJobs w p t s m hb f

/-- A terminal output of one accepts. Timeouts, faults, and all other outputs reject. -/
@[expose] def accepts (z : JobPath r) : ℕ :=
  match z.result with
  | .halt v => (decide (v = 1)).toNat
  | _ => 0

/-- For an ordinary program, the physical weight of each slot assignment under `accepts` is
one exactly when native replay along it accepts, and zero otherwise. -/
theorem ordinary_path (hh : 0 < h) (w t : ℕ) (p : Program B r) (x : Data r)
    (xs : Fin t → Slot w) (ht : t ≤ 2 ^ (h + low)) (hx : x.Bounded w) :
    pathWeight h low w t (p.map .native) ⟨0, x.regs⟩ x.mem accepts xs =
      (replay w p t xs (.running ⟨0, x⟩)).elim 0 (fun c => c.accepts.toNat) := by
  rw [pathWeight_eq hh w t (p.map .native) ⟨0, x.regs⟩ x.mem accepts xs ht hx,
    verifyJobs_map_native w p t xs ⟨0, x.regs⟩ x.mem hx]
  change ((replay w p t xs (.running ⟨0, x⟩)).map _).elim 0 accepts = _
  cases replay w p t xs (.running ⟨0, x⟩) with
  | none => rfl
  | some y => cases y <;> rfl

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Memory
