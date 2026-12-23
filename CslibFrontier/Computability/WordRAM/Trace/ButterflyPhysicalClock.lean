/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketTerminal
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyBucketRows
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalFinish
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyChronologicalRead
import CslibFrontier.Computability.WordRAM.Trace.ButterflyNativeContraction

/-!
# Native path sums and local evaluation of the physical clock

## Main definitions

* `physicalNetwork` uses the local tick histories as its hidden assignments.
* `BucketChecks` tests the occupied ports against the issued rows and terminal checks.

## Main results

* `contraction_paths` computes the weighted sum of the native terminal paths.
* `tensor_eq_issuedBucket` evaluates a cursor-zero entry without the global advice list
  on the right except for its length and the slice issued to this lane.
* `tensor_haltOne` reads the same Boolean value over the naturals and any
  commutative semiring, at both bucket and relay positions.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock

open Layers RowAdjacency BinaryChoice Jobs Circuits PublicWiring PublicBuses Probe

variable {h low t r k w : ℕ}

/-- The fixed closed four-port clock network. Every hidden assignment belongs to
one physical bucket, and the terminal weight depends on one state word. -/
@[expose] noncomputable def physicalNetwork {R : Type*} [CommSemiring R]
    (pre : List (BitString (EventOutput.outputWidth w))) (cap : pre.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (g : Result r → R) :
    Circuits.Frontier.TensorNetwork R (Port h low r k w → Bool) (Position h) (Arc h) :=
  Butterfly.network (Neighbors.mask (physicalSchedule h low r k w)) (fun _ _ => true)
    (FreeInput.localFactor (physicalSchedule h low r k w) (physicalRows pre cap.le start)
      (lastWeight pre.length cap start g)
      (physicalFinish (t := t) pre.length cmp family alu p start))

open Classical in
/-- The contraction counts the actual native terminal paths. Its only inputs are
the machine, initial state, literal advice image and a clock that fits the fixed
physical grid. Prefix padding and early termination preserve multiplicities. -/
theorem contraction_paths {R : Type*} [CommSemiring R] (hh : 0 < h)
    (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) (w : ℕ)
    (p : List (Instruction .exact r)) (hp : ∀ pc : ℕ, let f := fields p[pc]?
      Fits w f.first ∧ Fits w f.second ∧ Fits w f.third) (t : ℕ) (s : Registers r)
    (hs : ∀ i, Fits w (s.regs i)) (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (ha : adviceMemory advice (2 ^ w) = 0) (bound : advice.length + t ≤ 2 ^ (h + low))
    (g : Result r → R) :
    let k := busWidth r w s.pc t
    let start := initialRow k s
    (physicalNetwork (literals h low t advice) (length_literals advice bound) cmp family alu
      p start g).contraction = ((OracleComp.interpret (spec := unifSpec) answers
        (nativeJobs w p t (.running (s.attach (adviceMemory advice))))).map
          (fun o => o.elim 0 (fun z => g z.result))).sum := by
  intro k start
  let pre := literals h low t advice
  have cap : pre.length + t = 2 ^ (h + low) := length_literals advice bound
  let row := field pre.length cap.le (@Tick.row r k w) (fun _ => start)
  let slot := field pre.length cap.le (@Tick.slot r k w) (fun _ => (false, 0))
  let event := field pre.length cap.le (@Tick.event r k w) (literalAt pre)
  exact (contraction_native hh pre.length cap.le cmp family alu p start row slot event
    (lastWeight pre.length cap start g)).trans
      (sum_bucket_histories cmp family alu w p hp t s hs advice ha bound g)

/-- One candidate history is recovered from layer zero. Check the reconstructed
source, all schedule updates and carries, and the two terminal conditions. -/
@[expose] def BucketChecks (pre : ℕ) (cap : pre + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (l : Lane h)
    (literal : Offset low → BitString (EventOutput.outputWidth w))
    (out inc : Port h low r k w → Bool) : Prop :=
  let emitted := FreeInput.input out
  let z := recoverTicks pre cap.le l emitted
  let exit := fun o b => out (.inl (Fin.last ((h + low) * (h + low)), o, b))
  localRows pre cap.le start l literal z = emitted ∧
    Neighbors.checks (physicalSchedule h low r k w) (fun _ => emitted) l out inc ∧
    TerminalChecks pre t cmp family alu p start l exit (Neighbors.predecessor l inc)

open Classical in
private theorem tensor_bucket {R : Type*} [CommSemiring R]
    (rows : List (BitString (EventOutput.outputWidth w))) (cap : rows.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (g : Result r → R)
    (v : Position h) (hv : v.1.val = 0) (bits : Arc h → Port h low r k w → Bool) :
    let pre := rows.length
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let out := fun b => bits (v, b)
    let inc := fun b => bits (incoming v b)
    let literal := literalAt rows ∘ Batcher.row v.2
    let outBits := selected mask v.1 out
    let inBits := selected mask ((finRotate _).symm v.1) inc
    (physicalNetwork rows cap cmp family alu p start g).tensor v bits =
      if Butterfly.checks mask (fun _ _ => true) v out inc ∧
          BucketChecks pre cap cmp family alu p start v.2 literal outBits inBits
      then lastWeight pre cap start g v.2 (recoverTicks pre cap.le v.2 (FreeInput.input outBits))
      else 0 := by
  intro pre mask out inc literal outBits inBits
  rw [physicalNetwork, tensor_of_bucket _ _ _ v hv, ite_and]
  congr 1
  have gate := localFactor_eq_checks pre t cmp family alu p start (physicalSchedule h low r k w)
    (physicalRows _ cap.le start) (lastWeight pre cap start g) v.2 outBits inBits
    (recoverTicks pre cap.le v.2) (recoverTicks_localRows pre cap.le start v.2 _)
  exact gate.trans (ite_congr rfl (fun _ => rfl) (fun _ => rfl))

open Classical in
/-- At cursor zero only the issued literal slice is required. The tensor returns
the terminal weight if the physical ports and the unique readback pass. -/
theorem tensor_eq_issuedBucket {R : Type*} [CommSemiring R]
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w))) (bound : advice.length + t ≤ 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k) (g : Result r → R)
    (v : Position h) (hv : v.1.val = 0) (bits : Arc h → Port h low r k w → Bool) :
    let cap := length_literals advice bound
    let pre := (literals h low t advice).length
    let mask := Neighbors.mask (physicalSchedule h low r k w)
    let out := fun b => bits (v, b)
    let inc := fun b => bits (incoming v b)
    let pad := 2 ^ (h + low) - (advice.length + t)
    let base := v.2.val * 2 ^ low
    let literal := issuedLiteral (low := low) base pad (LiteralSlices.cut pad advice.length base)
      (bucketAdvice h low t advice v.2)
    let outBits := selected mask v.1 out
    let inBits := selected mask ((finRotate _).symm v.1) inc
    (physicalNetwork (literals h low t advice) cap cmp family alu p start g).tensor v bits =
      if Butterfly.checks mask (fun _ _ => true) v out inc ∧
          BucketChecks pre cap cmp family alu p start v.2 literal outBits inBits
      then lastWeight pre cap start g v.2 (recoverTicks pre cap.le v.2 (FreeInput.input outBits))
      else 0 := by
  intro cap pre mask out inc pad base literal outBits inBits
  have hl : literal = literalAt (literals h low t advice) ∘ Batcher.row v.2 :=
    issuedLiteral_eq advice v.2
  rw [hl]
  exact tensor_bucket _ cap cmp family alu p start g v hv bits

/-- Every position in the halt-one network carries the same bit in the native
natural-number computation and in the coefficient semiring. This applies to any
literal prefix, including an entirely inactive grid. -/
theorem tensor_haltOne {R : Type*} [CommSemiring R]
    (rows : List (BitString (EventOutput.outputWidth w))) (cap : rows.length + t = 2 ^ (h + low))
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    (p : List (Instruction .exact r)) (start : Row r k)
    (v : Position h) (bits : Arc h → Port h low r k w → Bool) :
    ∃ bit : Bool,
      (physicalNetwork rows cap cmp family alu p start BucketTerminal.haltOne).tensor v bits =
        bit.toNat ∧
      (physicalNetwork rows cap cmp family alu p start
        (fun x => (BucketTerminal.haltOne x : R))).tensor v bits = (bit.toNat : R) := by
  classical
  by_cases hv : v.1.val = 0
  · rw [tensor_bucket rows cap cmp family alu p start _ v hv bits,
      tensor_bucket rows cap cmp family alu p start _ v hv bits]
    split
    · dsimp only [lastWeight]
      split
      · generalize readRow _ = result
        cases result with
        | none => exact ⟨false, rfl, Nat.cast_zero.symm⟩
        | some result =>
          cases result with
          | halt n => exact ⟨decide (n = 1), rfl, rfl⟩
          | _ => exact ⟨false, rfl, rfl⟩
      · exact ⟨true, rfl, Nat.cast_one.symm⟩
    · exact ⟨false, rfl, Nat.cast_zero.symm⟩
  · unfold physicalNetwork
    rw [tensor_of_relay _ _ _ v hv, tensor_of_relay _ _ _ v hv]
    split
    · exact ⟨true, rfl, Nat.cast_one.symm⟩
    · exact ⟨false, rfl, Nat.cast_zero.symm⟩

end Cslib.WordRAM.RegisterTrace.Compiler.Butterfly.Clock
