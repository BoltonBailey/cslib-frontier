/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeDiagramEvaluator
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.PhysicalButterflyWidthNetwork
public import CslibFrontier.Computability.WordRAM.Trace.ButterflyPhysicalClock
public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords.FreeInstallation
import CslibFrontier.Computability.WordRAM.Trace.ButterflyTraceCount

/-!
# Native coefficient extraction for a diagram with free exterior sites

A `FreeDiagram` adds free exterior sites to a wiring diagram. Each free site is written on the
endpoint tape as one extra self-linked record, so the unchanged 115-register coefficient program
`RecordWords.NativeLinked.program` draws one fair bit per link and one per free site. A single run
therefore sums the wiring-polynomial coefficient over all link and free-site assignments. The
initial memory does not depend on the free-site assignment, and the program's register history
is evaluated by the padded butterfly network of the physical clock.

## Main definitions

* `freeDiagramInput`: the initial memory of a `FreeDiagram`, with its free sites self-linked.
* `freeCoefficientClock`: the physical clock of the coefficient program on that memory, on the
  padded numbered butterfly level.

## Main results

* `coeff_eq_freeDiagram_count`: the coefficient over all link and free-site assignments is the
  number of accepting native paths.
* `card_wiringRecords_freeWord`: the checked records of a `FreeDiagram` are counted by summing
  over the free-site assignments of the assigned diagrams.
* `coeff_cast_eq_freeCoefficientClock_value`: the same coefficient, cast to a commutative ring,
  is the value of `freeCoefficientClock`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §16.2, proof of Lemma 16.2 (p. 66), and §14.3, proof of Theorem 14.1(2)
  (p. 61)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace BinaryChoice
open Cslib.WordRAM.RegisterTrace.Compiler LinkerWords NativeVerifier Butterfly Butterfly.Clock
open Cslib.Circuits.Frontier.ShrinkPacking BinaryLane

section Input

variable {p n links free s : ℕ} (k : ℕ) (F : FreeDiagram p n links free)
  (ν : Param (n * 2) s n →₀ ℕ)

/-- The initial memory of a `FreeDiagram`: the endpoint coordinates of the links in
`[0, 4 * links)`, the coordinates of the self-linked free sites in
`[4 * links, 4 * (links + free))`, then the template literals and the dense monomial query `ν` at
their places in `diagramImage`. -/
@[expose] def freeDiagramInput (a : ℕ) : ℕ :=
  diagramImage k F.endpointSlot F.diagram.literal ν a

private theorem freeDiagramInput_tape : F.EndpointTape 0 (freeDiagramInput k F ν) :=
  ⟨fun u => diagramImage.coordinate k F.endpointSlot F.diagram.literal ν u 0,
    fun u => diagramImage.coordinate k F.endpointSlot F.diagram.literal ν u 1⟩

/-- A cell of a link record holds a coordinate of the link's endpoint. -/
theorem freeDiagramInput_of_div_lt_links (a : ℕ) (ha : a / 4 < links) :
    freeDiagramInput k F ν a =
      let u : Fin links × Fin 2 := (⟨a / 4, ha⟩, ⟨(a / 2) % 2, Nat.mod_lt _ (by decide)⟩)
      if a % 2 = 0 then (F.diagram.endpoint u).1.val else (F.diagram.endpoint u).2.val := by
  have hlt : a / 4 < links + free := by omega
  have hcast : (⟨a / 4, hlt⟩ : Fin (links + free)) = Fin.castAdd free ⟨a / 4, ha⟩ := rfl
  simp only [freeDiagramInput, diagramImage, hlt, ↓reduceDIte, hcast,
    FreeDiagram.endpointSlot_castAdd]

/-- A cell of a free-site record holds a coordinate of the free site, in both halves. -/
theorem freeDiagramInput_of_div_site (a : ℕ) (hlo : links ≤ a / 4) (hhi : a / 4 < links + free) :
    freeDiagramInput k F ν a =
      let site := F.site ⟨a / 4 - links, by omega⟩
      if a % 2 = 0 then site.1.val else site.2.val := by
  have hnat : (⟨a / 4, hhi⟩ : Fin (links + free)) = Fin.natAdd links ⟨a / 4 - links, by omega⟩ := by
    ext; dsimp; omega
  simp only [freeDiagramInput, diagramImage, hhi, ↓reduceDIte, hnat,
    FreeDiagram.endpointSlot_natAdd]

end Input

section Evaluation

/-- **The coefficient of a `FreeDiagram` is a trace count.** The wiring-polynomial coefficient
summed over all link and free-site assignments is the number of accepting runs of the unchanged
115-register program from `freeDiagramInput`, under numerical width and clock bounds and a
word-sized query. -/
theorem coeff_eq_freeDiagram_count {w s n p links free : ℕ} (F : FreeDiagram p n links free)
    (ν : Param (n * 2) s n →₀ ℕ) (hp : Fits w p) (hc : Fits w (space s n (2 * n - 1) p))
    (hq : ∀ a, Fits w (ν a)) (clock : ℕ)
    (ht : pathTicks w s n (2 * n - 1) p (links + free) ≤ clock) :
    (wiringPolynomial s F.word).coeff ν =
      (traceCount w s n (2 * n - 1) p (links + free) 0 clock
        (freeDiagramInput (2 * n - 1) F ν) true : ℤ) := by
  let k := 2 * n - 1
  let mem := freeDiagramInput k F ν
  have hsplt := F.endpoint_tape_le
  have hsep : 0 + 4 * (links + free) ≤ (packedLayout s n k p).wires :=
    (Nat.zero_add _).le.trans hsplt
  have hlit : F.LiteralTape (packedLayout s n k p).wires mem :=
    fun a _ => diagramImage.wire k F.endpointSlot F.diagram.literal ν hsplt a.1 a.2
  exact coeff_eq_traceCount_of_install ν mem 0 clock F.word F.endpointSlot (F.install _ mem) hp hc
    (diagramImage.fits_of_space w k F.endpointSlot F.diagram.literal ν hp hc hq) hsep
    (diagramImage.query k F.endpointSlot F.diagram.literal ν hsplt) ht
    (F.exec w 0 _ mem hsep (hc.of_le (packedLayout_query_le_space ..))
      (freeDiagramInput_tape k F ν))
    (F.install_word _ mem hlit) (F.install_unlinked _ mem)

/-- The checked records of a `FreeDiagram` have the same number as those of the family that
first fixes the free-site bits `τ` and then the link bits `β` of `assignedDiagram`. -/
theorem card_wiringRecords_freeWord {p n links free s : ℕ} (F : FreeDiagram p n links free)
    (ν : Param (n * 2) s n →₀ ℕ) :
    (wiringRecords s F.word ν).card =
      (wiringRecords s
        (fun a : (Σ _ : BitString free, BitString links) =>
          LinkerWords.word (ExteriorChoices.assignedDiagram F.diagram F.site a.1) a.2)
        ν).card := by
  let e : (Σ _ : BitString free, BitString links) ≃ BitString (links + free) :=
    ((Equiv.sigmaEquivProd _ _).trans (Equiv.prodComm _ _)).trans (Fin.appendEquiv links free)
  have heq (a : Σ _ : BitString free, BitString links) :
      F.word (e a) = LinkerWords.word (ExteriorChoices.assignedDiagram F.diagram F.site a.1) a.2 :=
    F.word_append a.2 a.1
  apply Nat.cast_injective (R := ℤ)
  rw [← coeff_wiringPolynomial, ← coeff_wiringPolynomial, wiringPolynomial, wiringPolynomial]
  congr 2
  refine Eq.symm (Fintype.sum_equiv e _ _ fun a => ?_)
  rw [heq]

end Evaluation

section Butterfly

/-- The physical clock of the unchanged 115-register program started on `freeDiagramInput`, as a
network on the padded numbered butterfly level. Its slots are numbered by
`SlotDirection.ordinalEquiv`. -/
@[expose] noncomputable def freeCoefficientClock {w s n p links free high low degree : ℕ}
    {R : Type*} [CommSemiring R] (F : FreeDiagram p n links free) (ν : Param (n * 2) s n →₀ ℕ)
    (hh : 2 ≤ high) (hd : 2 ≤ degree) (clock : ℕ)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (cap : advice.length + clock ≤ 2 ^ (high + low))
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family) :
    (paddedButterflyLevel hh degree).Network R :=
  let x := start w s n (2 * n - 1) p (links + free) 0 (freeDiagramInput (2 * n - 1) F ν)
  let r := RowAdjacency.busWidth 115 w 0 clock
  let row := PublicBuses.initialRow r (⟨0, x.regs⟩ : Registers 115)
  let pre := Clock.literals high low clock advice
  let total : pre.length + clock = 2 ^ (high + low) := Clock.length_literals advice cap
  paddedButterflyNetwork hh hd (SlotDirection.ordinalEquiv high low _)
    (Neighbors.mask (physicalSchedule high low 115 r w)) (fun _ _ => true)
    (FreeInput.localFactor (physicalSchedule high low 115 r w) (physicalRows pre total.le row)
      (lastWeight pre.length total row (fun a => (BucketTerminal.haltOne a : R)))
      (physicalFinish (t := clock) pre.length cmp control alu
        (program.map Jobs.Instruction.native) row))

/-- **The coefficient of a `FreeDiagram` is the value of its physical clock.** The
wiring-polynomial coefficient summed over all link and free-site assignments, cast to a
commutative ring `R`, is the value of `freeCoefficientClock`, when the literal advice is the
initial memory. -/
theorem coeff_cast_eq_freeCoefficientClock_value {w s n p links free high low degree : ℕ}
    {R : Type*} [CommRing R] (F : FreeDiagram p n links free) (ν : Param (n * 2) s n →₀ ℕ)
    (hh : 2 ≤ high) (hd : 2 ≤ degree)
    (hop : Fits w (maxOperand (program.map Jobs.Instruction.native)))
    (hp : Fits w p) (hc : Fits w (space s n (2 * n - 1) p)) (hq : ∀ a, Fits w (ν a))
    (clock : ℕ) (ht : pathTicks w s n (2 * n - 1) p (links + free) ≤ clock)
    (advice : List (Fin (2 ^ (w + 1)) × Fin (2 ^ w)))
    (cap : advice.length + clock ≤ 2 ^ (high + low))
    (hm : Probe.adviceMemory advice =
      (start w s n (2 * n - 1) p (links + free) 0 (freeDiagramInput (2 * n - 1) F ν)).mem)
    (cmp : RowAdjacency.Family) (control : PublicControl.Family) (alu : ExactArithmetic.Family) :
    ((wiringPolynomial s F.word).coeff ν : R) =
      (freeCoefficientClock F ν hh hd clock advice cap cmp control alu).value := by
  let x := start w s n (2 * n - 1) p (links + free) 0 (freeDiagramInput (2 * n - 1) F ν)
  let regs : Registers 115 := ⟨0, x.regs⟩
  have hhigh : 0 < high := (by decide : 0 < 2).trans_le hh
  have hb : x.Bounded w := diagramImage.start_bounded F.endpointSlot F.diagram.literal ν
    F.endpoint_tape_le hp hc (stride_fit_of_space hc) hq
  have live : clock ≤ 2 ^ (high + low) := by omega
  have ha : Probe.adviceMemory advice (2 ^ w) = 0 := by
    have hlt : space s n (2 * n - 1) p < 2 ^ w := hc
    rw [space_eq] at hlt
    rw [hm, start_mem]
    refine diagramImage.zero _ F.endpointSlot F.diagram.literal ν F.endpoint_tape_le _ ?_
    generalize 2 * n - 1 = k at hlt ⊢
    nlinarith [Nat.zero_le (p * k), Nat.zero_le (counterSpan (n * 2) s n)]
  have hcount : (wiringPolynomial s F.word).coeff ν =
      ((∑ xs : Fin clock → BinaryChoice.Slot w, Butterfly.Memory.pathWeight high low w clock
        (program.map Jobs.Instruction.native) regs x.mem Butterfly.Memory.accepts xs : ℕ) : ℤ) := by
    rw [coeff_eq_freeDiagram_count F ν hp hc hq clock ht]
    apply congrArg Nat.cast
    unfold traceCount
    apply Finset.sum_congr rfl
    intro xs _
    rw [Butterfly.Memory.ordinary_path hhigh w clock program x xs live hb]
    cases replay w program clock xs (.running ⟨0, x⟩) with
    | none => rfl
    | some y => cases h : y.accepts <;> simp [h]
  have hsum := Butterfly.Memory.sum_native hhigh w clock (program.map Jobs.Instruction.native)
    regs x.mem Butterfly.Memory.accepts live hb
  have red := Clock.contraction_paths hhigh cmp control alu w _ (fields_fit_of_maxOperand hop)
    clock regs hb.1 advice ha cap (fun a => (BucketTerminal.haltOne a : R))
  rw [hcount, Int.cast_natCast, hsum, freeCoefficientClock, paddedButterflyNetwork_value]
  change _ = (Clock.physicalNetwork _ _ cmp control alu _ _ _).contraction
  dsimp only [x, regs] at red ⊢
  rw [red, hm, Nat.cast_list_sum, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  cases a with
  | none => simp
  | some cfg =>
    cases cfg with
    | mk u cmds => cases u <;> rfl

end Butterfly

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
