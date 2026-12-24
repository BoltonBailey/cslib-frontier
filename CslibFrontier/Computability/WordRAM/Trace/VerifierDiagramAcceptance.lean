/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedFreeSites
public import CslibFrontier.Computability.WordRAM.Trace.PackedAugmentedCount
import CslibFrontier.Foundations.Data.Fin.Append
import CslibFrontier.Tactic.FinIndex

/-!
# The pins of the augmented verifier diagram are the writer's acceptance

`packedAugmentedOutputCount` gates its exterior weight on four tests: the main clock's check
bits and verdict together with a halt with value one in its last guessed row, the auxiliary
clock's check bits, a halt with value one in the auxiliary clock's last guessed row, and the
overall verdict. The exterior specification `augmentedExteriorSpec` moves the two halt tests to
input pins (`haltRowPins` on the status and value words of each clock's last row) and the bit
tests to output pins. When `0 < t`, both clocks have a last guessed row, and the two
formulations agree. At `t = 0` the main clock's terminal row is its public start row, so the
packed count vanishes while the halt pins are vacuous.

## Main results

* `packedAugmentedOutputCount_eq_sum_pinned`: the summand of `packedAugmentedOutputCount` with
  its tests moved to the pins.
* `sum_packedAugmentedOutputCount_eq_pinned`: summed over the main clock's witnesses, the
  packed augmented count is the packed graph contraction summed over the inputs that agree with
  the input pins, with the stream weight gated by the output pins.
-/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Turing.MultiTapeTM.Universal RegisterTrace RegisterTrace.Jobs RegisterTrace.Jobs.Writer
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep
open RegisterTrace.Compiler.PublicCount RegisterTrace.Compiler.RowAdjacency
open RegisterTrace.Compiler.PublicBuses RegisterTrace.Compiler.EventOutput
open RegisterTrace.Compiler.PublicClock RegisterTrace.Compiler.OutputBuses
open RegisterTrace.Compiler.PublicWiring

section Pins

/-- Agreement with concatenated pins is agreement with both parts. -/
private theorem pinned_append {m k : ℕ} (p : Fin m → Option Bool) (q : Fin k → Option Bool)
    (x : BitString m) (z : BitString k) :
    (∀ i, (Fin.append p q i).getD (Fin.append x z i) = Fin.append x z i) ↔
      (∀ i, (p i).getD (x i) = x i) ∧ ∀ i, (q i).getD (z i) = z i := by
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Agreement with pins that fix every bit is equality. -/
private theorem pinned_some {m : ℕ} (c x : BitString m) :
    (∀ i, (some (c i)).getD (x i) = x i) ↔ x = c := by
  simp only [Option.getD_some, funext_iff, eq_comm]

/-- Check bits stored as one-bit words of blocks are all set exactly when every bit is set. -/
private theorem blockChecks_iff {t q : ℕ} (v : BitString (t * (q * 1))) :
    (∀ j i, BitString.block (BitString.block v j) i 0 = true) ↔ ∀ m, v m = true := by
  rw [← finProdFinEquiv.forall_congr_right]
  simp only [Prod.forall, ← finProdFinEquiv.forall_congr_right, Unique.forall_iff,
    BitString.block_apply]
  rfl

/-- The main clock's exterior decodes to a halt with value one exactly when its check bits and
final verdict are set and its last guessed row halts with value one. -/
private theorem exteriorPath_halt_iff {r : ℕ} (w t : ℕ) (s : Registers r)
    (y : BitString (t * rowWidth r (busWidth r w s.pc t)))
    (e : BitString (t * ((r + 2) * 1) + t * outputWidth w + 1)) :
    (∃ z, exteriorPath w t s y e = some z ∧ z.result = .halt 1) ↔
      (∀ m, e (Fin.castSucc (Fin.castAdd (t * outputWidth w) m)) = true) ∧
        e (Fin.last _) = true ∧
        readRow (terminalRow (initialRow (busWidth r w s.pc t) s)
          (rowBits r (busWidth r w s.pc t) t y)) = some (.halt 1) := by
  unfold exteriorPath
  dsimp only
  rw [← blockChecks_iff]
  split_ifs <;> simp_all [Option.map_eq_some_iff]

end Pins

section Acceptance

variable {r : ℕ} (w n t : ℕ) (s : Registers r)

/-- The augmented output pins hold exactly when both clocks' check bits, the main verdict and
the overall verdict are set. -/
private theorem augmented_outputPinned_iff
    (out : BitString (((t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1) +
      (writerTicks (w + 1) n t * ((40 + 2) * 1) +
        writerTicks (w + 1) n t * outputWidth (w + 1))) +
      StreamPipeline.bitCount (w + 1) n t + 1)) :
    let u := writerTicks (w + 1) n t
    let clocks := out ∘ Fin.castSucc ∘ Fin.castAdd (StreamPipeline.bitCount (w + 1) n t)
    let main := clocks ∘ Fin.castAdd (u * ((40 + 2) * 1) + u * outputWidth (w + 1))
    let aux := clocks ∘ Fin.natAdd (t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1)
    (augmentedExteriorSpec w n t s).OutputPinned (augmentedReadOutputIndex r (w + 1) n t) out ↔
      ((∀ m, main (Fin.castSucc (Fin.castAdd (t * outputWidth (w + 1)) m)) = true) ∧
        main (Fin.last _) = true) ∧
      (∀ m, aux (Fin.castAdd (u * outputWidth (w + 1)) m) = true) ∧ out (Fin.last _) = true := by
  intro u clocks main aux
  have append_last {α : Type} {m : ℕ} (u : Fin m → α) (v : Fin 1 → α) :
      Fin.append u v (Fin.last m) = v 0 :=
    Fin.append_right u v 0
  have append_castSucc {α : Type} {m : ℕ} (u : Fin m → α) (v : Fin 1 → α) (i : Fin m) :
      Fin.append u v (Fin.castSucc i) = u i :=
    Fin.append_left u v i
  have hne (j : Fin _) (i) : ¬ augmentedReadOutputIndex r (w + 1) n t i =
      Fin.castSucc (Fin.castAdd (StreamPipeline.bitCount (w + 1) n t) j) := by
    fin_index [augmentedReadOutputIndex]
  have hlast (i) : augmentedReadOutputIndex r (w + 1) n t i ≠ Fin.last _ := by
    fin_index [augmentedReadOutputIndex]
  change (∀ j, _) ↔ _
  rw [Fin.forall_iff_castSucc, Fin.forall_fin_add]
  have hstream (j) : ¬ ∀ i, ¬ augmentedReadOutputIndex r (w + 1) n t i =
      Fin.castSucc (Fin.natAdd _ j) := fun h => h j rfl
  simp only [hne, hlast, hstream, ne_eq, not_false_eq_true, implies_true, forall_const,
    false_imp_iff, and_true, augmentedExteriorSpec, append_last, append_castSucc, Fin.append_left,
    Option.getD_some]
  rw [Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [Fin.forall_iff_castSucc]
  simp only [append_last, append_castSucc]
  rw [Fin.forall_fin_add, Fin.forall_fin_add]
  simp only [Fin.append_left, Fin.append_right, Option.getD_some, Option.getD_none,
    implies_true, and_true, main, aux, clocks, Function.comp_apply, eq_comm]
  tauto

/-- The augmented input pins hold on the inputs of both clocks exactly when the last guessed
row of each clock carries the halt pins: the public start rows always agree with theirs. -/
private theorem augmented_inputPinned_iff (xs : Fin t → BinaryChoice.Slot (w + 1))
    (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (slots : Fin (writerTicks (w + 1) n t) → BinaryChoice.Slot (w + 1))
    (ys : WriterRows (w + 1) n t) (bs : BitString (StreamPipeline.bitCount (w + 1) n t)) :
    (augmentedExteriorSpec w n t s).InputPinned (Fin.append (Fin.append (graphInput s xs y)
        (graphInput (writerInitial r (w + 1) n t) slots ys)) bs) ↔
      (∀ i, (haltRowPins r (busWidth r (w + 1) s.pc t) t i).getD (y i) = y i) ∧
        ∀ i, (haltRowPins 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))
          (writerTicks (w + 1) n t) i).getD (ys i) = ys i := by
  change (∀ i, _) ↔ _
  simp only [augmentedExteriorSpec, graphInput, clockInputPins, pinned_append, Option.getD_none,
    Option.getD_some, implies_true, and_true, true_and]

/-- Moving two conjuncts of a test to an outer test. -/
private theorem ite_accept {α : Type*} [Zero α] (A B C D Y Z : Prop)
    [Decidable ((A ∧ B ∧ Y) ∧ C ∧ Z ∧ D)] [Decidable (Y ∧ Z)] [Decidable ((A ∧ B) ∧ C ∧ D)]
    (x : α) :
    (if (A ∧ B ∧ Y) ∧ C ∧ Z ∧ D then x else 0) =
      if Y ∧ Z then (if (A ∧ B) ∧ C ∧ D then x else 0) else 0 := by
  by_cases hY : Y <;> by_cases hZ : Z <;> simp [hY, hZ]

open scoped Classical in
/-- For `0 < t`, the exterior weight of `packedAugmentedOutputCount` vanishes unless both clocks'
last rows carry the halt pins. Then it is the stream weight, gated by the augmented output pins. -/
private theorem exteriorWeight_eq (ht : 0 < t)
    (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (ys : WriterRows (w + 1) n t) (f : BitString (StreamPipeline.bitCount (w + 1) n t) → ℤ)
    (out : BitString (((t * ((r + 2) * 1) + t * outputWidth (w + 1) + 1) +
      (writerTicks (w + 1) n t * ((40 + 2) * 1) +
        writerTicks (w + 1) n t * outputWidth (w + 1))) +
      StreamPipeline.bitCount (w + 1) n t + 1)) :
    exteriorWeight s y ys f out =
      if (∀ i, (haltRowPins r (busWidth r (w + 1) s.pc t) t i).getD (y i) = y i) ∧
          ∀ i, (haltRowPins 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))
            (writerTicks (w + 1) n t) i).getD (ys i) = ys i then
        if (augmentedExteriorSpec w n t s).OutputPinned (augmentedReadOutputIndex r (w + 1) n t)
            out then f (out ∘ augmentedReadOutputIndex r (w + 1) n t) else 0
      else 0 := by
  have hu : 0 < writerTicks (w + 1) n t := by
    unfold writerTicks
    omega
  have hk (r' pc u : ℕ) : 0 < busWidth r' (w + 1) pc u := by
    unfold busWidth
    omega
  have e3 := augmented_outputPinned_iff w n t s out
  dsimp only at e3
  simp only [exteriorWeight, exteriorPath_halt_iff, blockChecks_iff,
    ← haltRowPins_iff (hk _ _ _) ht (initialRow _ s) y,
    ← haltRowPins_iff (hk _ _ _) hu (initialRow _ (writerInitial r (w + 1) n t)) ys, e3]
  exact ite_accept _ _ _ _ _ _ _

end Acceptance

section Count

/-- **The augmented count with the verifier pins.** For `0 < t`, the summand of
`packedAugmentedOutputCount` at the auxiliary witness `(slots, ys, bs)` is the packed graph
contraction at the augmented input if that input agrees with the input pins of
`augmentedExteriorSpec`, and zero otherwise. Its exterior weight is the stream weight, gated by
the output pins. That is, the halt test of both clocks' last rows moves to the input pins, and
the check bits and verdicts move to the output pins. -/
theorem packedAugmentedOutputCount_eq_sum_pinned (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (program : Desc) (width base : ℕ) (rest : ℕ → ℕ)
    (xs : Fin t → BinaryChoice.Slot (w + 1))
    (y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)))
    (f : BitString (StreamPipeline.bitCount (w + 1) n t) → ℤ) (ht : 0 < t) :
    let G := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let spec := augmentedExteriorSpec w n t s
    let pins := augmentedReadOutputIndex r (w + 1) n t
    packedAugmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h
        program width base rest xs y f =
      ∑ slots : Fin (writerTicks (w + 1) n t) → BinaryChoice.Slot (w + 1),
        ∑ ys : WriterRows (w + 1) n t, ∑ bs : BitString (StreamPipeline.bitCount (w + 1) n t),
          let x := Fin.append (Fin.append (graphInput s xs y)
            (graphInput (writerInitial r (w + 1) n t) slots ys)) bs
          if spec.InputPinned x then
            packedGraphContraction G program width base rest x fun out =>
              if spec.OutputPinned pins out then f (out ∘ pins) else 0
          else 0 := by
  intro G spec pins
  unfold packedAugmentedOutputCount
  dsimp only
  refine Finset.sum_congr rfl fun slots _ => Finset.sum_congr rfl fun ys _ =>
    Finset.sum_congr rfl fun bs _ => ?_
  have hiff := augmented_inputPinned_iff w n t s xs y slots ys bs
  split_ifs with hpin
  · congr 1 with out
    rw [exteriorWeight_eq w n t s ht, ite_eq_left (hiff.mp hpin)]
  · have hzero : exteriorWeight s y ys f = fun _ => 0 :=
      funext fun out => by rw [exteriorWeight_eq w n t s ht, ite_eq_right (mt hiff.mpr hpin)]
    simp [hzero, packedGraphContraction]

/-- The bits of the slots are a bijection. -/
private theorem slotBits_bijective (w t : ℕ) :
    Function.Bijective (slotBits (w := w) (t := t)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun xs xs' hx => funext fun j => ?_, ?_⟩
  · have hj := congrArg (fun z => BitString.block z j) hx
    simp only [slotBits, BitString.block_blocksEquiv_symm] at hj
    obtain ⟨h2, h1⟩ := Cslib.ForMathlib.Fin.append_inj.mp hj
    exact Prod.ext (congrFun h1 0) ((BitString.equivFin w).symm.injective h2)
  · simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_succ', ← pow_mul, mul_comm]

/-- Summing a summand gated by the input pins of `augmentedExteriorSpec` over the augmented
inputs is summing it over both clocks' slots and guessed rows and the stream bits, at the
assembled input. The gate remains: inputs whose public start rows differ from the pinned ones
fail the input pins, and the slot bits are a bijection. -/
private theorem sum_augmented_inputPinned {r : ℕ} (w n t : ℕ) (s : Registers r)
    (F : BitString ((clockWidth (rowWidth r (busWidth r (w + 1) s.pc t)) ((w + 1) + 1) t +
        clockWidth (rowWidth 40 (busWidth 40 (w + 1) 0 (writerTicks (w + 1) n t))) ((w + 1) + 1)
          (writerTicks (w + 1) n t)) + StreamPipeline.bitCount (w + 1) n t) → ℤ) :
    let spec := augmentedExteriorSpec w n t s
    ∑ x, (if spec.InputPinned x then F x else 0) =
      ∑ xs : Fin t → BinaryChoice.Slot (w + 1),
        ∑ y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)),
          ∑ slots : Fin (writerTicks (w + 1) n t) → BinaryChoice.Slot (w + 1),
            ∑ ys : WriterRows (w + 1) n t, ∑ bs : BitString (StreamPipeline.bitCount (w + 1) n t),
              let x := Fin.append (Fin.append (graphInput s xs y)
                (graphInput (writerInitial r (w + 1) n t) slots ys)) bs
              if spec.InputPinned x then F x else 0 := by
  intro spec
  let start := writerInitial r (w + 1) n t
  let E (q : (Fin t → BinaryChoice.Slot (w + 1)) ×
      BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)) ×
      (Fin (writerTicks (w + 1) n t) → BinaryChoice.Slot (w + 1)) ×
      WriterRows (w + 1) n t × BitString (StreamPipeline.bitCount (w + 1) n t)) :=
    Fin.append (Fin.append (graphInput s q.1 q.2.1) (graphInput start q.2.2.1 q.2.2.2.1))
      q.2.2.2.2
  have hE : Function.Injective E := by
    rintro ⟨xs, y, slots, ys, bs⟩ ⟨xs', y', slots', ys', bs'⟩ he
    simp only [E, graphInput, Cslib.ForMathlib.Fin.append_inj,
      (slotBits_bijective _ _).1.eq_iff, true_and] at he
    obtain ⟨⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl⟩ := he
    rfl
  have split {α : Type} {m k : ℕ} (x : Fin (m + k) → α) : ∃ u v, Fin.append u v = x :=
    ⟨_, _, Fin.append_castAdd_natAdd⟩
  let g (x : BitString _) : ℤ := if spec.InputPinned x then F x else 0
  have hzero (x) (hx : x ∉ Set.range E) : g x = 0 := by
    refine ite_eq_right fun hpin => hx ?_
    obtain ⟨x12, bs, rfl⟩ := split x
    obtain ⟨x1, x2, rfl⟩ := split x12
    obtain ⟨x1, sx, rfl⟩ := split x1
    obtain ⟨a1, y, rfl⟩ := split x1
    obtain ⟨x2, sy, rfl⟩ := split x2
    obtain ⟨a2, ys, rfl⟩ := split x2
    change (∀ i, _) at hpin
    simp only [spec, augmentedExteriorSpec, clockInputPins, pinned_append, pinned_some] at hpin
    obtain ⟨⟨⟨⟨rfl, -⟩, -⟩, ⟨rfl, -⟩, -⟩, -⟩ := hpin
    obtain ⟨xs, rfl⟩ := (slotBits_bijective _ _).2 sx
    obtain ⟨slots, rfl⟩ := (slotBits_bijective _ _).2 sy
    exact ⟨(xs, y, slots, ys, bs), rfl⟩
  refine (Fintype.sum_of_injective E hE _ g hzero fun _ => rfl).symm.trans ?_
  simp only [Fintype.sum_prod_type]
  rfl

/-- **The packed augmented count with the verifier pins.** For `0 < t`, summing
`packedAugmentedOutputCount` over the main clock's slots and rows is summing the packed graph
contraction of the augmented circuit over the inputs that agree with the input pins of
`augmentedExteriorSpec`, with the stream weight gated by its output pins. -/
theorem sum_packedAugmentedOutputCount_eq_pinned (emit : EventOutput.Family)
    (addr : AddressFamily) (sel : SelectFamily) (cmp : RowAdjacency.Family)
    (family : PublicControl.Family) (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ)
    (p : List (Instruction .exact r)) (s : Registers r)
    (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (h : WriterFits r (w + 1) n t)
    (program : Desc) (width base : ℕ) (rest : ℕ → ℕ)
    (f : BitString (StreamPipeline.bitCount (w + 1) n t) → ℤ) (ht : 0 < t) :
    let G := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let spec := augmentedExteriorSpec w n t s
    let pins := augmentedReadOutputIndex r (w + 1) n t
    (∑ xs : Fin t → BinaryChoice.Slot (w + 1),
      ∑ y : BitString (t * rowWidth r (busWidth r (w + 1) s.pc t)),
        packedAugmentedOutputCount emit addr sel cmp family alu w n t p s advice dst h
          program width base rest xs y f) =
      ∑ x, if spec.InputPinned x then
        packedGraphContraction G program width base rest x fun out =>
          if spec.OutputPinned pins out then f (out ∘ pins) else 0
      else 0 := by
  intro G spec pins
  rw [sum_augmented_inputPinned]
  exact Finset.sum_congr rfl fun xs _ => Finset.sum_congr rfl fun y _ =>
    packedAugmentedOutputCount_eq_sum_pinned emit addr sel cmp family alu w n t p s advice dst h
      program width base rest xs y f ht

end Count

end Cslib.WordRAM.Probe.NativeTraceCheck

end
