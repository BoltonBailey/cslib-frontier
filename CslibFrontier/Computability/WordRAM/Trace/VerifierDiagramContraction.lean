/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.SignedWiring
public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramAcceptance
public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramProducts
import CslibFrontier.Foundations.Data.List.FlatMapPositions
import Mathlib.Tactic.FinCases

/-!
# Contracting the verifier diagram

Fix the exterior bits `τ` and the link bits `β` of the verifier diagram. The bits at the packed
incidence cells form a port labelling `verifierPorts … τ β` of the canonical circuit graph. When
the spec leaves no stream output free, this reading is a bijection from the pairs `(τ, β)` onto
the labellings that satisfy

* the emitted pair relations: the two ends of every internal link carry the same bit;
* the unused-port clauses of `ExteriorPins`: an unlinked cell that is neither a site nor a
  pinned input or output cell reads its template literal `false`;
* the spec's pins on the input cells and on the non-stream output cells.

Every exterior bit is a site that the labelling reads, and every link bit is read at the first
end of its link, which is a packed incidence cell: an internal pair word, or the copy port of a
stream output. So no bit is invisible, and the reindexing involves no multiplicity factor.

The summand of `packedGraphContraction` is guarded by the same pair relations and `ExteriorPins`,
and `prod_verifierDiagram_rows` writes the signed row product of the diagram as a function of
`verifierPorts … τ β`. With this reindexing, summing the signed contraction of the verifier
diagram over its exterior bits is the packed graph contraction, summed over the inputs that agree
with the spec's input pins. For the augmented public graph,
`sum_packedAugmentedOutputCount_eq_pinned` and `exists_packedAugmented_with_processor` then
identify that sum with the native accepting multiplicity; the blank processor word, which fills
the unused processor rows, counts one by `chunkCount_zero`.

## Main results

* `Cslib.WordRAM.Probe.NativeTraceCheck.sum_verifierPorts`: summing a function of
  `verifierPorts` over the exterior and link bits is summing it over the port labellings with
  the pair relations, the unused-port clauses and the spec's pins.
* `Cslib.WordRAM.Probe.NativeTraceCheck.sum_verifierDiagram_signedContraction`: for a spec that
  leaves no stream output free, the signed contraction of the verifier diagram, summed over the
  exterior bits, is the packed graph contraction summed over the inputs that agree with the
  spec's input pins.
* `Cslib.WordRAM.Probe.NativeTraceCheck.exists_verifierDiagram_publicCount`: one fixed signed
  checker and processor make the summed signed contraction of the augmented verifier diagram
  equal to the native accepting multiplicity, for every augmented public graph with
  `threshold ≤ n` and `0 < t` whose program fields and registers fit in `w + 1` bits and whose
  advice leaves the cell `2 ^ (w + 1)` zero.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram

open LinkerWords ExteriorChoices

section Cells

variable {p n links k : ℕ} {V K : Type*}

/-- The bits that a two-stage assigned diagram places on the cells `P`. -/
private noncomputable def assignedCellBits (D : Diagram p n links)
    (pin : Slot p n → Option Bool) (sites : Fin k ↪ Slot p n) (P : V × K ↪ Slot p n)
    (τ : BitString k) (β : BitString links) : V → K → Bool := fun v c =>
  LinkerWords.word (assignedDiagram (pinnedDiagram D pin) sites τ) β (P (v, c)).1 (P (v, c)).2

/-- A labelling of the cells `P` in which the two ends of every link between two cells carry the
same bit, and every unlinked cell that is not a site reads its pinned or template literal. -/
private def CellsAdmissible (D : Diagram p n links) (pin : Slot p n → Option Bool)
    (sites : Fin k ↪ Slot p n) (P : V × K ↪ Slot p n) (ι : V → K → Bool) : Prop :=
  (∀ u q q', D.endpoint (u, 0) = P q → D.endpoint (u, 1) = P q' → ι q.1 q.2 = ι q'.1 q'.2) ∧
    ∀ q, P q ∉ Set.range D.endpoint → P q ∉ Set.range sites →
      ι q.1 q.2 = (pin (P q)).getD (D.literal (P q))

private theorem word_assigned_endpoint (D : Diagram p n links) (pin : Slot p n → Option Bool)
    (sites : Fin k ↪ Slot p n) (τ : BitString k) (β : BitString links)
    (u : Fin links × Fin 2) :
    LinkerWords.word (assignedDiagram (pinnedDiagram D pin) sites τ) β (D.endpoint u).1
        (D.endpoint u).2 =
      β u.1 := by
  have h := word_endpoint (assignedDiagram (pinnedDiagram D pin) sites τ) β u
  rwa [assignedDiagram_endpoint, pinnedDiagram_endpoint] at h

private theorem word_assigned_site (D : Diagram p n links) (pin : Slot p n → Option Bool)
    (sites : Fin k ↪ Slot p n) (τ : BitString k) (β : BitString links) (x : Fin k)
    (hx : sites x ∉ Set.range D.endpoint) :
    LinkerWords.word (assignedDiagram (pinnedDiagram D pin) sites τ) β (sites x).1 (sites x).2 =
      τ x := by
  rw [word_assigned_pinnedDiagram D pin sites τ β (sites x) hx]
  exact sites.injective.extend_apply τ _ x

private theorem word_assigned_free (D : Diagram p n links) (pin : Slot p n → Option Bool)
    (sites : Fin k ↪ Slot p n) (τ : BitString k) (β : BitString links) (s : Slot p n)
    (hl : s ∉ Set.range D.endpoint) (hs : s ∉ Set.range sites) :
    LinkerWords.word (assignedDiagram (pinnedDiagram D pin) sites τ) β s.1 s.2 =
      (pin s).getD (D.literal s) := by
  rw [word_assigned_pinnedDiagram D pin sites τ β s hl]
  exact Function.extend_apply' _ _ _ hs

open scoped Classical in
/-- Reading the cells `P` is a bijection from the exterior and link bits onto the admissible
labellings, provided every link has a cell at its first end and every site is an unlinked
cell. -/
private theorem sum_assignedCellBits [Fintype V] [Fintype K] [DecidableEq V] [DecidableEq K]
    {M : Type*} [AddCommMonoid M]
    (D : Diagram p n links) (pin : Slot p n → Option Bool) (sites : Fin k ↪ Slot p n)
    (P : V × K ↪ Slot p n) (hsrc : ∀ u, D.endpoint (u, 0) ∈ Set.range P)
    (hsite : ∀ x, sites x ∈ Set.range P) (hfree : ∀ x, sites x ∉ Set.range D.endpoint)
    (f : (V → K → Bool) → M) :
    ∑ τ : BitString k, ∑ β : BitString links, f (assignedCellBits D pin sites P τ β) =
      ∑ ι : V → K → Bool, if CellsAdmissible D pin sites P ι then f ι else 0 := by
  rw [← Finset.sum_filter, ← Fintype.sum_prod_type']
  let dec (ι : V → K → Bool) : BitString k × BitString links :=
    (fun x => ι (hsite x).choose.1 (hsite x).choose.2,
      fun u => ι (hsrc u).choose.1 (hsrc u).choose.2)
  refine Finset.sum_nbij' (fun x => assignedCellBits D pin sites P x.1 x.2) dec ?_
    (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨τ, β⟩ -
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun u q q' hq hq' => ?_, fun q => word_assigned_free D pin sites τ β (P q)⟩
    simp only [assignedCellBits, ← hq, ← hq', word_assigned_endpoint]
  · rintro ⟨τ, β⟩ -
    refine Prod.ext (funext fun x => ?_) (funext fun u => ?_)
    · simp only [dec, assignedCellBits, (hsite x).choose_spec]
      exact word_assigned_site D pin sites τ β x (hfree x)
    · simp only [dec, assignedCellBits, (hsrc u).choose_spec]
      exact word_assigned_endpoint D pin sites _ β (u, 0)
  · intro ι hι
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hι
    funext v c
    dsimp only [assignedCellBits]
    by_cases hl : P (v, c) ∈ Set.range D.endpoint
    · obtain ⟨⟨u, j⟩, hu⟩ := hl
      rw [← hu, word_assigned_endpoint]
      fin_cases j
      · exact congrArg (fun p => ι p.1 p.2) (P.injective ((hsrc u).choose_spec.trans hu))
      · exact hι.1 u _ (v, c) (hsrc u).choose_spec.symm hu
    · by_cases hs : P (v, c) ∈ Set.range sites
      · obtain ⟨x, hx⟩ := hs
        rw [← hx, word_assigned_site D pin sites _ _ x (hx ▸ hl)]
        exact congrArg (fun p => ι p.1 p.2) (P.injective ((hsite x).choose_spec.trans hx))
      · rw [word_assigned_free D pin sites _ _ _ hl hs]
        exact (hι.2 (v, c) hl hs).symm

end Cells

end Cslib.WordRAM.RegisterTrace.Compiler.VerifierDiagram

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Jobs RegisterTrace.Jobs.CheckerPins
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.VerifierDiagram

section Graph

variable {a o : ℕ} (C : Circuit signature a o)

/-- The terminal port of an output vertex is its own third port: no consumer reads an output
vertex. -/
private theorem upstream_output (base : ℕ) (rest : ℕ → ℕ) (j : Fin o) :
    let G := consumerLayout C base
    upstream G (circuitConsumerMemory C G (consumerOrder C) rest) (a + C.size + j.val) G.count =
      3 * (a + C.size + j.val) + 2 := by
  intro G
  rcases upstream_last G (circuitConsumerMemory C G (consumerOrder C) rest) (a + C.size + j.val)
    G.count with ⟨h, -⟩ | ⟨z, hz, hm, -⟩
  · exact h
  · rw [(circuitConsumerMemory_pair C G (consumerOrder C) rest ⟨z, hz⟩).1] at hm
    have hlt : circuitWire C (consumerOrder C ⟨z, hz⟩) < a + C.size := by
      rcases consumerOrder C ⟨z, hz⟩ with ⟨g, i⟩ | i
      · exact ((C.program.lines g).wires i).toNat_lt
      · exact (C.outputs i).toNat_lt
    exact absurd hm (hlt.trans_le (Nat.le_add_right _ _)).ne

/-- The receiving port of a consumer is in the original vertex region, at port zero or one of a
gate within its arity, or at port zero of an output vertex. -/
private theorem circuitOwner_cases (c : CircuitConsumer C) :
    (∃ g : Fin C.size, ∃ j < signature.Arity (C.program.lines g).op,
      circuitOwner C c = 3 * (a + g.val) + j) ∨
      ∃ j : Fin o, circuitOwner C c = 3 * (a + C.size + j.val) := by
  rcases c with ⟨g, j⟩ | j
  · exact .inl ⟨g, j.val, j.isLt, rfl⟩
  · exact .inr ⟨j, rfl⟩

end Graph

section Cells

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}

/-- The consumer layout of the rectangle's checker graph. -/
private abbrev rectLayout (C : Circuit signature a o) (checker processor : Desc) (src n : ℕ) :
    PairSweep.Layout :=
  consumerLayout C (nativeLayout C (checkerCircuitBase checker processor src n)).consumers

/-- The canonical consumer rows of the rectangle's checker graph. -/
private abbrev rectMemory (C : Circuit signature a o) (checker processor : Desc) (src n : ℕ) :
    ℕ → ℕ :=
  circuitConsumerMemory C (rectLayout C checker processor src n) (consumerOrder C) fun _ => 0

private theorem rectTable (C : Circuit signature a o) (checker processor : Desc) (src n : ℕ) :
    ConsumerTable (rectLayout C checker processor src n) (rectMemory C checker processor src n) :=
  circuitConsumerMemory_valid C (rectLayout C checker processor src n) (consumerOrder C)
    (fun _ => 0) le_rfl

/-- The packed incidence cells of the canonical graph, in the full rectangle. -/
private def incidenceCells (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hcap : checkerWordCount C n + count ≤ R) :
    (Fin (checkerVertexCount C) × Fin 3) ↪ LinkerWords.Slot R n :=
  (packedIncidenceSlot checker n (checkerVertexCount C) (by omega) hh).trans
    (liftSlots ((Nat.le_add_right ..).trans hcap))

variable {hn : 4096 ≤ n} {hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n}
  {hcap : checkerWordCount C n + count ≤ R}

private theorem incidenceCells_row (q : Fin (checkerVertexCount C) × Fin 3) :
    (incidenceCells hn hh hcap q).1.val < checkerWordCount C n :=
  (packedIncidenceSlot checker n _ (by omega) hh q).1.isLt

private theorem rawCoordinates_eq_iff {V : ℕ} (x : Fin (3 * V)) (q : Fin V × Fin 3) :
    rawCoordinates 3 V x = q ↔ x.val = 3 * q.1.val + q.2.val := by
  obtain ⟨y, rfl⟩ := (rawCoordinates 3 V).surjective q
  rw [(rawCoordinates 3 V).injective.eq_iff, rawCoordinates_val, Fin.val_inj]

/-- A packed incidence cell is an exterior site exactly when it is a terminal port of an input
or a gate, or a free exterior input or output cell. -/
private theorem incidenceCells_mem_range_sites_iff (spec : ExteriorSpec a o)
    (q : Fin (checkerVertexCount C) × Fin 3) :
    incidenceCells hn hh hcap q ∈ Set.range (rectangleExteriorSites (processor := processor)
        (src := src) spec (by omega) hh ((Nat.le_add_right ..).trans hcap)) ↔
      (∃ w : Fin (a + C.size), rectangleTerminalSites C checker processor src n R (by omega) hh
        ((Nat.le_add_right ..).trans hcap) w = incidenceCells hn hh hcap q) ∨
      (∃ i : Fin a, spec.input i = none ∧ q.2.val = 0 ∧ q.1.val = i.val) ∨
      (∃ j : Fin o, spec.output j = none ∧ q.2.val = 1 ∧ q.1.val = a + C.size + j.val) := by
  let P := incidenceCells hn hh hcap
  constructor
  · rintro ⟨w | i | j, hx⟩
    · exact .inl ⟨w, by rwa [rectangleExteriorSites, ExteriorSpec.sites_terminal] at hx⟩
    · obtain rfl := P.injective ((ExteriorSpec.sites_input ..).symm.trans hx)
      exact .inr (.inl ⟨i.val, i.property, rfl, rfl⟩)
    · obtain rfl := P.injective ((ExteriorSpec.sites_output ..).symm.trans hx)
      exact .inr (.inr ⟨j.val, j.property, rfl, rfl⟩)
  · rintro (⟨w, hw⟩ | ⟨i, hi, h2, h1⟩ | ⟨j, hj, h2, h1⟩)
    · exact ⟨.inl w, by rwa [rectangleExteriorSites, ExteriorSpec.sites_terminal]⟩
    · exact ⟨.inr (.inl ⟨i, hi⟩), (ExteriorSpec.sites_input ..).trans
        (congrArg P (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))⟩
    · exact ⟨.inr (.inr ⟨j, hj⟩), (ExteriorSpec.sites_output ..).trans
        (congrArg P (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))⟩

/-- A packed incidence cell that is neither an input's port zero nor an output's port one is
unpinned. -/
private theorem rectanglePin_none (spec : ExteriorSpec a o)
    (q : Fin (checkerVertexCount C) × Fin 3)
    (h0 : q.2.val = 0 → a ≤ q.1.val)
    (h1 : q.2.val = 1 → q.1.val < a + C.size ∨ a + C.size + o ≤ q.1.val) :
    rectanglePin spec (by omega) hh ((Nat.le_add_right ..).trans hcap)
      (incidenceCells hn hh hcap q) = none := by
  apply ExteriorSpec.pin_of_not_mem
  · rintro ⟨i, hi⟩
    obtain rfl := (incidenceCells hn hh hcap).injective hi
    exact i.isLt.not_ge (h0 rfl)
  · rintro ⟨j, hj⟩
    have hj' : incidenceCells hn hh hcap (outputVertex C j, 1) = incidenceCells hn hh hcap q := hj
    obtain rfl := (incidenceCells hn hh hcap).injective hj'
    have hv := h1 rfl
    have := j.isLt
    simp only [outputVertex] at hv
    omega

/-- The template literal of every incidence cell is `false`. -/
private theorem rectangleLiteral_incidence (q : Fin (checkerVertexCount C) × Fin 3) :
    rectangleLiteral C checker processor (checkerWordCount C n)
      (incidenceCells hn hh hcap q) = false := by
  have hinc : ((checkerWords checker n (checkerRecords C))[
      (incidenceCells hn hh hcap q).1.val]?).bind
        (fun word => word[(incidenceCells hn hh hcap q).2.val]?) =
        some (.inr (3 * q.1.val + q.2.val)) :=
    checkerWords_incidence (c := C) checker n (by omega) hh q.1 q.2
  unfold rectangleLiteral checkerLiteral
  rw [ite_eq_left (incidenceCells_row q)]
  obtain ⟨w, hw, hc⟩ := Option.bind_eq_some_iff.mp hinc
  simp [hw, hc]

end Cells

section Rectangle

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}

/-- The condition at the cell `(v, k)`: if it is neither linked nor an exterior site, then the
labelling reads its pin there, or `false` when it is unpinned. -/
private def CellFixed (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (hcap : checkerWordCount C n + count ≤ R) (ι : PortAssignment C)
    (v : Fin (checkerVertexCount C)) (k : Fin 3) : Prop :=
  incidenceCells hn hh hcap (v, k) ∉
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        hcap).endpoint →
    incidenceCells hn hh hcap (v, k) ∉ Set.range (rectangleExteriorSites
      (processor := processor) (src := src) spec (by omega) hh ((Nat.le_add_right ..).trans hcap)) →
    ι.raw C (3 * v.val + k.val) = (rectanglePin spec (by omega) hh
      ((Nat.le_add_right ..).trans hcap) (incidenceCells hn hh hcap (v, k))).getD false

variable {hn : 4096 ≤ n} {hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n}
  {hp : 16 * (eDesc processor).length + 64 ≤ n}
  {pins : Fin (count * (n / 8)) → Fin o} {hpin : Function.Injective pins}
  {hcap : checkerWordCount C n + count ≤ R}

/-- The two ends of the internal link `(i, pair)` are the packed cells of two emitted pair
words. -/
private theorem endpoint_castAdd (i : Fin (rectLayout C checker processor src n).count)
    (pair side : Fin 2) :
    (rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap).endpoint
        (Fin.castAdd _ ((rawCoordinates 2 _).symm (i, pair)), side) =
      incidenceCells hn hh hcap (rawCoordinates 3 _ (matchedPorts _ _
        (rectTable C checker processor src n) (i, finProdFinEquiv (pair, side)))) := by
  dsimp only [rectangleDiagram]
  rw [appendEndpoints_left, Function.Embedding.trans_apply]
  exact congrArg (liftSlots _) (LinkerWords.packedDiagram_endpoint _ _ _ _ _ _ _ _ i pair side)

/-- The cell of a pair word is the end of an internal link. -/
private theorem endpoint_castAdd_eq_iff (i : Fin (rectLayout C checker processor src n).count)
    (pair side : Fin 2) (q : Fin (checkerVertexCount C) × Fin 3) :
    (rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap).endpoint
        (Fin.castAdd _ ((rawCoordinates 2 _).symm (i, pair)), side) =
          incidenceCells hn hh hcap q ↔
      pairWords (rectLayout C checker processor src n) (rectMemory C checker processor src n)
        i.val (finProdFinEquiv (pair, side)) = 3 * q.1.val + q.2.val := by
  rw [endpoint_castAdd, (incidenceCells hn hh hcap).injective.eq_iff]
  exact (rawCoordinates_eq_iff _ q).trans (by rw [matchedPorts_val])

/-- The second end of a stream link is in a private row, never at an incidence cell. -/
private theorem endpoint_natAdd_one_ne (i : Fin (count * (n / 8)))
    (q : Fin (checkerVertexCount C) × Fin 3) :
    (rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap).endpoint
      (Fin.natAdd _ i, 1) ≠ incidenceCells hn hh hcap q := by
  intro hu
  have hlt := incidenceCells_row (hn := hn) (hh := hh) (hcap := hcap) q
  rw [← hu, rectangleDiagram_endpoint_natAdd_one_fst_val hn hh hp pins hpin hcap i] at hlt
  exact (Nat.not_lt_of_ge (Nat.le_add_right ..)) hlt

/-- A packed incidence cell is linked exactly when it carries an emitted pair word or it is the
copy port of a stream output. -/
private theorem incidenceCells_mem_range_endpoint_iff (q : Fin (checkerVertexCount C) × Fin 3) :
    incidenceCells hn hh hcap q ∈
        Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
          hcap).endpoint ↔
      (∃ e : Fin (rectLayout C checker processor src n).count × Fin 4,
        pairWords (rectLayout C checker processor src n) (rectMemory C checker processor src n)
          e.1.val e.2 = 3 * q.1.val + q.2.val) ∨
        ∃ i, q.2.val = 1 ∧ q.1.val = a + C.size + (pins i).val := by
  have hsrc (i) := rectangleDiagram_endpoint_natAdd_zero (src := src) hn hh hp pins hpin hcap i
  constructor
  · rintro ⟨⟨u, j⟩, hu⟩
    induction u using Fin.addCases with
    | left u =>
      obtain ⟨⟨i, pair⟩, rfl⟩ := (rawCoordinates 2 _).symm.surjective u
      exact .inl ⟨(i, finProdFinEquiv (pair, j)), (endpoint_castAdd_eq_iff i pair j q).mp hu⟩
    | right i =>
      fin_cases j
      · have he := (incidenceCells hn hh hcap).injective (hu.symm.trans (hsrc i))
        exact .inr ⟨i, congrArg (·.2.val) he, congrArg (·.1.val) he⟩
      · exact (endpoint_natAdd_one_ne i q hu).elim
  · rintro (⟨⟨i, k⟩, he⟩ | ⟨i, h2, h1⟩)
    · obtain ⟨⟨pair, side⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).surjective k
      exact ⟨(Fin.castAdd _ ((rawCoordinates 2 _).symm (i, pair)), side),
        (endpoint_castAdd_eq_iff i pair side q).mpr he⟩
    · exact ⟨(Fin.natAdd _ i, 0), (hsrc i).trans
        (congrArg (incidenceCells hn hh hcap) (Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)))⟩

/-- The receiving port of a consumer is linked. -/
private theorem incidenceCells_mem_range_endpoint_of_owner (c : CircuitConsumer C)
    (q : Fin (checkerVertexCount C) × Fin 3) (hq : circuitOwner C c = 3 * q.1.val + q.2.val) :
    incidenceCells hn hh hcap q ∈
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        hcap).endpoint := by
  refine (incidenceCells_mem_range_endpoint_iff q).mpr (.inl ⟨((consumerOrder C).symm c, 3), ?_⟩)
  have h := (circuitConsumerMemory_pair C (rectLayout C checker processor src n) (consumerOrder C)
    (fun _ => 0) ((consumerOrder C).symm c)).2
  calc _ = circuitOwner C (consumerOrder C ((consumerOrder C).symm c)) := h
    _ = circuitOwner C c := by rw [Equiv.apply_symm_apply]
    _ = _ := hq

/-- The two ends of every link carry the same bit exactly when the emitted pair relations
hold. -/
private theorem linkAgree_iff (ι : PortAssignment C) :
    (∀ u q q',
      (rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap).endpoint
          (u, 0) = incidenceCells hn hh hcap q →
        (rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap).endpoint
          (u, 1) = incidenceCells hn hh hcap q' →
        ι q.1 q.2 = ι q'.1 q'.2) ↔
      PairRelations (rectLayout C checker processor src n) (rectMemory C checker processor src n)
        (ι.raw C) := by
  have hval (x : Fin (3 * checkerVertexCount C)) :
      ι (rawCoordinates 3 _ x).1 (rawCoordinates 3 _ x).2 = ι.raw C x.val := by
    rw [← PortAssignment.raw_port C ι, rawCoordinates_val]
  constructor
  · intro h i
    have key (pair : Fin 2) :
        ι.raw C (pairWords (rectLayout C checker processor src n)
          (rectMemory C checker processor src n) i.val (finProdFinEquiv (pair, (0 : Fin 2)))) =
          ι.raw C (pairWords (rectLayout C checker processor src n)
            (rectMemory C checker processor src n) i.val
              (finProdFinEquiv (pair, (1 : Fin 2)))) := by
      simpa only [matchedPorts_val] using (hval _).symm.trans ((h _ _ _ (endpoint_castAdd i pair 0)
        (endpoint_castAdd i pair 1)).trans (hval _))
    exact ⟨key 0, key 1⟩
  · intro h u q q' hq hq'
    induction u using Fin.addCases with
    | left u =>
      obtain ⟨⟨i, pair⟩, rfl⟩ := (rawCoordinates 2 _).symm.surjective u
      have h0 := (endpoint_castAdd_eq_iff i pair 0 q).mp hq
      have h1 := (endpoint_castAdd_eq_iff i pair 1 q').mp hq'
      rw [← PortAssignment.raw_port C ι, ← PortAssignment.raw_port C ι, ← h0, ← h1]
      fin_cases pair
      · exact (h i).1
      · exact (h i).2
    | right i => exact (endpoint_natAdd_one_ne i q' hq').elim

/-- At port zero or one, a packed incidence cell is an exterior site exactly when it is a free
input or output cell: the terminal ports sit at third ports. -/
private theorem incidenceCells_mem_range_sites_iff_of_lt_two (spec : ExteriorSpec a o)
    (v : Fin (checkerVertexCount C)) (k : Fin 3) (hk : k.val < 2) :
    incidenceCells hn hh hcap (v, k) ∈ Set.range (rectangleExteriorSites (processor := processor)
        (src := src) spec (by omega) hh ((Nat.le_add_right ..).trans hcap)) ↔
      (∃ i : Fin a, spec.input i = none ∧ k.val = 0 ∧ v.val = i.val) ∨
      (∃ j : Fin o, spec.output j = none ∧ k.val = 1 ∧ v.val = a + C.size + j.val) := by
  rw [incidenceCells_mem_range_sites_iff, or_iff_right]
  rintro ⟨w, hw⟩
  obtain ⟨u, hu⟩ := packedTerminalFanoutPorts_third (rectLayout C checker processor src n)
    (rectMemory C checker processor src n) checker n (by omega) hh (Fin.castAdd o w)
  have he : (2 : Fin 3) = k := congrArg Prod.snd ((incidenceCells hn hh hcap).injective
    ((congrArg (liftSlots ((Nat.le_add_right ..).trans hcap)) hu).symm.trans hw))
  subst k
  exact (by decide : ¬ (2 : Fin 3).val < 2) hk

/-- At an unlinked cell whose site membership and pin are known, the condition reads the pin. -/
private theorem cellFixed_iff_of_pin (spec : ExteriorSpec a o) (ι : PortAssignment C)
    {v : Fin (checkerVertexCount C)} {k : Fin 3} {u : Option Bool}
    (hl : incidenceCells hn hh hcap (v, k) ∉
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        hcap).endpoint)
    (hs : incidenceCells hn hh hcap (v, k) ∈ Set.range (rectangleExteriorSites
      (processor := processor) (src := src) spec (by omega) hh ((Nat.le_add_right ..).trans hcap))
        ↔ u = none)
    (hcell : rectanglePin spec (by omega) hh ((Nat.le_add_right ..).trans hcap)
      (incidenceCells hn hh hcap (v, k)) = u) :
    CellFixed (src := src) spec hn hh hp pins hpin hcap ι v k ↔
      u.getD (ι.raw C (3 * v.val + k.val)) = ι.raw C (3 * v.val + k.val) := by
  unfold CellFixed
  rw [hcell]
  cases u with
  | none => exact iff_of_true (fun _ hs' => (hs' (hs.mpr rfl)).elim) rfl
  | some b => exact ⟨fun h => (h hl fun hm => Option.some_ne_none b (hs.mp hm)).symm,
      fun h _ _ => h.symm⟩

/-- An unread port zero or one of an input or a gate is unlinked, is not a site, and is
unpinned, so the condition says it reads `false`. -/
private theorem cellFixed_iff_of_unused (spec : ExteriorSpec a o) (ι : PortAssignment C)
    (v : Fin (checkerVertexCount C)) (k : Fin 3) (hk : k.val < 2) (hv : v.val < a + C.size)
    (h0 : k.val = 0 → a ≤ v.val) (free : ∀ c, circuitOwner C c ≠ 3 * v.val + k.val) :
    CellFixed (src := src) spec hn hh hp pins hpin hcap ι v k ↔
      ι.raw C (3 * v.val + k.val) = false := by
  have hl : incidenceCells hn hh hcap (v, k) ∉
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        hcap).endpoint := by
    rw [incidenceCells_mem_range_endpoint_iff]
    rintro (⟨e, he⟩ | ⟨i, _, h1⟩)
    · dsimp only [rectLayout, rectMemory] at he
      rcases pairWords_cases C _ (fun _ => 0) e.1 e.2 with h | h | ⟨c, hc⟩
      · omega
      · omega
      · exact free c (hc ▸ he)
    · dsimp only at h1
      omega
  have hs : incidenceCells hn hh hcap (v, k) ∉ Set.range (rectangleExteriorSites
      (processor := processor) (src := src) spec (by omega) hh
        ((Nat.le_add_right ..).trans hcap)) := by
    rw [incidenceCells_mem_range_sites_iff_of_lt_two spec v k hk]
    rintro (⟨i, _, h, hi⟩ | ⟨j, _, _, hj⟩)
    · exact i.isLt.not_ge (hi ▸ h0 h)
    · omega
  simp only [CellFixed, hl, hs, rectanglePin_none spec (v, k) h0 (fun _ => .inl hv),
    Option.getD_none, not_false_eq_true, true_implies]

/-- Port one of an input vertex reads `false`. -/
private theorem cellFixed_input_one (spec : ExteriorSpec a o) (ι : PortAssignment C)
    (i : Fin a) :
    CellFixed (src := src) spec hn hh hp pins hpin hcap ι
        (Fin.castAdd _ (Fin.castAdd o (Fin.castAdd C.size i))) 1 ↔
      ι.raw C (3 * i.val + 1) = false := by
  apply cellFixed_iff_of_unused spec ι _ 1 (by decide)
    (i.isLt.trans_le (Nat.le_add_right ..)) (by simp)
  intro c
  rcases circuitOwner_cases C c with ⟨g, j, hj, hc⟩ | ⟨j, hc⟩ <;> simp only [Fin.val_castAdd] <;>
    omega

/-- Port `j` of a gate vertex reads `false` when the gate has fewer than `j + 1` arguments. -/
private theorem cellFixed_gate (spec : ExteriorSpec a o) (ι : PortAssignment C)
    (g : Fin C.size) (j : Fin 2) :
    CellFixed (src := src) spec hn hh hp pins hpin hcap ι
        (Fin.castAdd _ (Fin.castAdd o (Fin.natAdd a g))) j.castSucc ↔
      (signature.Arity (C.program.lines g).op ≤ j.val →
        ι.raw C (3 * (a + g.val) + j.val) = false) := by
  by_cases hj : j.val < signature.Arity (C.program.lines g).op
  · refine iff_of_true (fun h => (h ?_).elim) (fun h => (hj.not_ge h).elim)
    exact incidenceCells_mem_range_endpoint_of_owner (.inl ⟨g, ⟨j.val, hj⟩⟩) _ rfl
  rw [imp_iff_right (Nat.le_of_not_lt hj)]
  apply cellFixed_iff_of_unused spec ι _ _ j.isLt (by simp) (fun _ => by simp)
  intro c
  simp only [Fin.val_castAdd, Fin.val_natAdd, Fin.val_castSucc]
  rcases circuitOwner_cases C c with ⟨g', k, hk, hc⟩ | ⟨i, hc⟩
  · intro he
    have hk2 := hk.trans_le (arity_le_two (C.program.lines g').op)
    have : g' = g := Fin.ext (by omega)
    subst g'
    omega
  · omega

/-- Port zero of an input vertex reads the spec's input pin. -/
private theorem cellFixed_input_zero (spec : ExteriorSpec a o) (ι : PortAssignment C)
    (i : Fin a) :
    CellFixed (src := src) spec hn hh hp pins hpin hcap ι
        (Fin.castAdd _ (Fin.castAdd o (Fin.castAdd C.size i))) 0 ↔
      (spec.input i).getD (ι.raw C (3 * i.val)) = ι.raw C (3 * i.val) :=
  cellFixed_iff_of_pin spec ι (rectangleInputCell_not_linked hn hh hp pins hpin hcap i)
    (by rw [incidenceCells_mem_range_sites_iff_of_lt_two spec _ _ (by decide)]
        simp [← Fin.ext_iff])
    (spec.pin_input _ (rectangleInputCell C checker n R _ hh _).injective i)

/-- Port one of an output vertex reads the spec's output pin, unless it is a stream output. -/
private theorem cellFixed_output_one (spec : ExteriorSpec a o) (ι : PortAssignment C)
    (j : Fin o) :
    CellFixed (src := src) spec hn hh hp pins hpin hcap ι
        (Fin.castAdd _ (Fin.natAdd (a + C.size) j)) 1 ↔
      ((∀ i, pins i ≠ j) →
        (spec.output j).getD (exteriorValues C (ι.raw C) j) = exteriorValues C (ι.raw C) j) := by
  by_cases hst : ∃ i, pins i = j
  · obtain ⟨i, rfl⟩ := hst
    exact iff_of_true
      (fun h => (h ((incidenceCells_mem_range_endpoint_iff _).mpr (.inr ⟨i, rfl, rfl⟩))).elim)
      (fun h => (h i rfl).elim)
  push Not at hst
  rw [imp_iff_right hst]
  exact cellFixed_iff_of_pin spec ι
    (rectangleOutputCell_not_linked hn hh hp pins hpin hcap j (by simpa using hst))
    (by rw [incidenceCells_mem_range_sites_iff_of_lt_two spec _ _ (by decide)]
        simp [← Fin.ext_iff])
    (spec.pin_output (rectangleOutputCell C checker n R _ hh _).injective j
      fun i => rectangleInputCell_ne_outputCell _ hh _ i j)

/-- The third ports: the condition holds at every third port exactly when the third port of
every output vertex reads `false`. The other third ports are linked or terminal sites. -/
private theorem cellFixed_third_iff (spec : ExteriorSpec a o) (ι : PortAssignment C) :
    (∀ v, CellFixed (src := src) spec hn hh hp pins hpin hcap ι v 2) ↔
      ∀ j : Fin o, ι.raw C (3 * (a + C.size + j.val) + 2) = false := by
  let terminals := rectangleTerminalPorts C checker processor src n R (by omega) hh
    ((Nat.le_add_right ..).trans hcap)
  have hterm (j : Fin o) :
      terminals (Fin.natAdd (a + C.size) j) = incidenceCells hn hh hcap (outputVertex C j, 2) := by
    refine congrArg (liftSlots _) (congrArg (packedIncidenceSlot checker n _ (by omega) hh)
      ((rawCoordinates_eq_iff _ _).mpr ?_))
    exact (terminalFanoutPorts_val _ _ _).trans (upstream_output C _ _ j)
  have pin (v : Fin (checkerVertexCount C)) : rectanglePin spec (by omega) hh
      ((Nat.le_add_right ..).trans hcap) (incidenceCells hn hh hcap (v, 2)) = none :=
    rectanglePin_none spec (v, 2) (by simp) (by simp)
  constructor
  · intro h j
    have hl : incidenceCells hn hh hcap (outputVertex C j, 2) ∉
        Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
          hcap).endpoint :=
      hterm j ▸ rectangleTerminalPorts_not_linked C checker processor src n R count hn hh hp pins
        hpin hcap _
    have hs : incidenceCells hn hh hcap (outputVertex C j, 2) ∉ Set.range (rectangleExteriorSites
        (processor := processor) (src := src) spec (by omega) hh
          ((Nat.le_add_right ..).trans hcap)) := by
      rw [incidenceCells_mem_range_sites_iff]
      rintro (⟨w, hw⟩ | ⟨_, _, he, _⟩ | ⟨_, _, he, _⟩)
      · exact Fin.castAdd_ne_natAdd w j (terminals.injective (hw.trans (hterm j).symm))
      all_goals simp at he
    have eq := h (outputVertex C j) hl hs
    rwa [pin] at eq
  · intro h v hl hs
    rw [pin, Option.getD_none]
    obtain ⟨w, hw⟩ := (rectangleDiagram_unmatched_third_iff C checker processor src n R count hn hh
      hp pins hpin hcap v).mp hl
    induction w using Fin.addCases with
    | left w =>
      exact (hs ((incidenceCells_mem_range_sites_iff spec (v, 2)).mpr (.inl ⟨w, hw⟩))).elim
    | right j =>
      have hv : outputVertex C j = v :=
        congrArg Prod.fst ((incidenceCells hn hh hcap).injective ((hterm j).symm.trans hw))
      exact hv ▸ h j

/-- The unlinked cells that are not exterior sites are exactly the unused ports, the pinned
input cells and the pinned non-stream output cells; they read `false` or their pin. -/
private theorem fixed_iff (spec : ExteriorSpec a o) (ι : PortAssignment C) :
    (∀ q, incidenceCells hn hh hcap q ∉
        Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
          hcap).endpoint →
      incidenceCells hn hh hcap q ∉ Set.range (rectangleExteriorSites (processor := processor)
        (src := src) spec (by omega) hh ((Nat.le_add_right ..).trans hcap)) →
      ι q.1 q.2 = (rectanglePin spec (by omega) hh ((Nat.le_add_right ..).trans hcap)
        (incidenceCells hn hh hcap q)).getD
          ((rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap).literal
            (incidenceCells hn hh hcap q))) ↔
      ExteriorPins C (fun i => ι.raw C (3 * i.val)) (ι.raw C) ∧
        spec.InputPinned (fun i => ι.raw C (3 * i.val)) ∧
        spec.OutputPinned pins (exteriorValues C (ι.raw C)) := by
  suffices (∀ v k, CellFixed (src := src) spec hn hh hp pins hpin hcap ι v k) ↔
      ExteriorPins C (fun i => ι.raw C (3 * i.val)) (ι.raw C) ∧
        spec.InputPinned (fun i => ι.raw C (3 * i.val)) ∧
        spec.OutputPinned pins (exteriorValues C (ι.raw C)) by
    rw [← this, Prod.forall]
    refine forall_congr' fun v => forall_congr' fun k => ?_
    rw [show (rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap).literal
      (incidenceCells hn hh hcap (v, k)) = false from rectangleLiteral_incidence (v, k), CellFixed,
      PortAssignment.raw_port]
  refine ⟨fun h => ⟨⟨fun _ => rfl, fun i => (cellFixed_input_one spec ι i).mp (h _ _),
      fun g j => (cellFixed_gate spec ι g j).mp (h _ _),
      (cellFixed_third_iff spec ι).mp (fun v => h v 2)⟩,
      fun i => (cellFixed_input_zero spec ι i).mp (h _ _),
      fun j => (cellFixed_output_one spec ι j).mp (h _ _)⟩, ?_⟩
  rintro ⟨⟨_, h1, h2, h3⟩, h4, h5⟩ v k
  refine Fin.lastCases ((cellFixed_third_iff spec ι).mpr h3 v) (fun j => ?_) k
  induction v using Fin.addCases with
  | left v =>
    induction v using Fin.addCases with
    | left v =>
      induction v using Fin.addCases with
      | left i =>
        fin_cases j
        · exact (cellFixed_input_zero spec ι i).mpr (h4 i)
        · exact (cellFixed_input_one spec ι i).mpr (h1 i)
      | right g => exact (cellFixed_gate spec ι g j).mpr (h2 g j)
    | right i =>
      fin_cases j
      · exact fun hl => (hl (incidenceCells_mem_range_endpoint_of_owner (.inr i) _ rfl)).elim
      · exact (cellFixed_output_one spec ι i).mpr (h5 i)
  | right i =>
    exact fun hl => (hl ((incidenceCells_mem_range_endpoint_iff _).mpr
      (.inl ⟨(i, j.succ.castSucc), by fin_cases j <;> rfl⟩))).elim

end Rectangle

section Ports

variable {a o : ℕ} {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}

open scoped Classical in
/-- **Summing over the verifier diagram's bits is summing over port labellings.** Fix a spec
that leaves no stream output free. Summing a function of the port labelling `verifierPorts`
over the exterior bits `τ` and the link bits `β` of the verifier diagram is summing it over the
port labellings of the canonical circuit graph that satisfy the emitted pair relations, the
clauses of `ExteriorPins` (its `pinned` clause holds by definition), and the spec's pins on the
input cells and on the non-stream output cells. Every exterior bit is a site that the labelling
reads, and every link bit is read at the first end of its link, so the reading is a bijection
onto these labellings. -/
theorem sum_verifierPorts {M : Type*} [AddCommMonoid M] (spec : ExteriorSpec a o)
    (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (hcap : checkerWordCount C n + count ≤ R)
    (hfree : ∀ j, spec.output j = none → j ∉ Set.range pins) (f : PortAssignment C → M) :
    let G := consumerLayout C
      (nativeLayout C (checkerCircuitBase checker processor src n)).consumers
    ∑ τ, ∑ β, f (verifierPorts (src := src) spec hn hh hp pins hpin hcap τ β) =
      ∑ ι : PortAssignment C,
        if PairRelations G (circuitConsumerMemory C G (consumerOrder C) fun _ => 0) (ι.raw C) ∧
            ExteriorPins C (fun i => ι.raw C (3 * i.val)) (ι.raw C) ∧
            spec.InputPinned (fun i => ι.raw C (3 * i.val)) ∧
            spec.OutputPinned pins (exteriorValues C (ι.raw C)) then f ι
        else 0 := by
  intro G
  let S := rectangleExteriorSites (processor := processor) (src := src) spec (by omega) hh
    ((Nat.le_add_right ..).trans hcap)
  let sites := (Fintype.equivFin (spec.Site (a + C.size))).symm.toEmbedding.trans S
  let D := rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap
  have hsrc (u) : D.endpoint (u, 0) ∈ Set.range (incidenceCells hn hh hcap) := by
    induction u using Fin.addCases with
    | left u =>
      obtain ⟨⟨i, pair⟩, rfl⟩ := (rawCoordinates 2 _).symm.surjective u
      exact ⟨_, (endpoint_castAdd i pair 0).symm⟩
    | right i => exact ⟨_, (rectangleDiagram_endpoint_natAdd_zero hn hh hp pins hpin hcap i).symm⟩
  have hsite (x) : sites x ∈ Set.range (incidenceCells hn hh hcap) :=
    (rectangleExteriorSites_incidence spec (by omega) hh _ _).imp fun _ hq => hq.symm
  have hfree' (x) : sites x ∉ Set.range D.endpoint :=
    rectangleExteriorSites_not_linked spec hn hh hp pins hpin hcap hfree _
  refine (sum_assignedCellBits D (rectanglePin spec (by omega) hh _) sites
    (incidenceCells hn hh hcap) hsrc hsite hfree' f).trans
      (Finset.sum_congr rfl fun ι _ => if_congr ?_ rfl rfl)
  unfold CellsAdmissible
  rw [show Set.range sites = Set.range S from (Fintype.equivFin _).symm.surjective.range_comp S]
  exact and_congr (linkAgree_iff ι) (fixed_iff spec ι)

end Ports

section Contraction

variable {a o : ℕ}

open scoped Classical in
/-- Summing the packed graph contraction over the inputs that agree with the spec's input pins
is summing its summand over the port labellings whose port-zero input bits agree with them. -/
private theorem sum_inputPinned_packedGraphContraction (C : Circuit signature a o)
    (spec : ExteriorSpec a o) (program : Desc) (width base : ℕ)
    (rest : ℕ → ℕ) (value : BitString o → ℤ) :
    ∑ x : BitString a, (if spec.InputPinned x then
        packedGraphContraction C program width base rest x value else 0) =
      ∑ ι : PortAssignment C,
        if PairRelations (consumerLayout C base)
            (circuitConsumerMemory C (consumerLayout C base) (consumerOrder C) rest) (ι.raw C) ∧
            ExteriorPins C (fun i => ι.raw C (3 * i.val)) (ι.raw C) ∧
            spec.InputPinned (fun i => ι.raw C (3 * i.val)) then
          ((checkerWords program width (checkerRecords C)).map
            (fun word => Signed.universalCount (word.map (Sum.elim id (ι.raw C))))).prod *
              value (exteriorValues C (ι.raw C))
        else 0 := by
  unfold packedGraphContraction
  dsimp only
  simp only [Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Finset.sum_eq_single_of_mem (fun i => ι.raw C (3 * i.val)) (Finset.mem_univ _)]
  · rw [← ite_and]
    exact if_congr (and_comm.trans and_assoc) rfl rfl
  · intro x _ hx
    rw [← ite_and]
    exact ite_eq_right fun h => hx (funext fun i => (h.2.2.pinned i).symm)

variable {C : Circuit signature a o} {checker processor : Desc} {src n R count : ℕ}

/-- **The verifier diagram contracts to the packed graph contraction.** Fix a spec that leaves
no stream output free. Summing the signed contraction of the verifier diagram over its
exterior bits gives the packed graph contraction of the circuit, summed over the inputs that
agree with the spec's input pins. The exterior weight is the product of the signed counts of the
processor words that read the stream outputs, chunk by chunk, and of the blank processor rows; it
vanishes unless the non-stream outputs agree with the spec's output pins. -/
theorem sum_verifierDiagram_signedContraction (spec : ExteriorSpec a o) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (hcap : checkerWordCount C n + count ≤ R)
    (hfree : ∀ j, spec.output j = none → j ∉ Set.range pins) :
    let N := nativeLayout C (checkerCircuitBase checker processor src n)
    ∑ τ, Circuits.Arithmetic.ParseTable.signedContraction
        (LinkerWords.word (verifierDiagram (src := src) spec hn hh hp pins hpin hcap τ)) =
      ∑ x : BitString a, if spec.InputPinned x then
        packedGraphContraction C checker n N.consumers (fun _ => 0) x fun out =>
          if spec.OutputPinned pins out then
            (∏ c : Fin count, Signed.universalCount (processorWord processor n
              (List.ofFn fun b : Fin (n / 8) => out (pins (finProdFinEquiv (c, b)))))) *
              Signed.universalCount (processorWord processor n (List.replicate (n / 8) false)) ^
                (R - (checkerWordCount C n + count))
          else 0
      else 0 := by
  intro N
  rw [sum_inputPinned_packedGraphContraction]
  let K (ι : PortAssignment C) : ℤ :=
    ((checkerWords checker n (checkerRecords C)).map
      (fun word => Signed.universalCount (word.map (Sum.elim id (ι.raw C))))).prod
  let V (out : BitString o) : ℤ :=
    (∏ c : Fin count, Signed.universalCount (processorWord processor n
      (List.ofFn fun b : Fin (n / 8) => out (pins (finProdFinEquiv (c, b)))))) *
      Signed.universalCount (processorWord processor n (List.replicate (n / 8) false)) ^
        (R - (checkerWordCount C n + count))
  refine Eq.trans ?_ ((sum_verifierPorts (src := src) spec hn hh hp pins hpin hcap hfree
    fun ι => K ι * V (exteriorValues C (ι.raw C))).trans ?_)
  · refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun β _ => ?_
    rw [prod_verifierDiagram_rows spec hn hh hp pins hpin hcap τ β, mul_assoc]
  · classical
    refine Finset.sum_congr rfl fun ι _ => ?_
    rw [mul_ite, mul_zero, ← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [and_assoc]
    rfl

/-- The fixed-width blocks of a flat stream, indexed by chunk and bit. -/
private theorem blocks_ofFn (k m : ℕ) (bits : Fin (m * k) → Bool) :
    (List.replicate m k).splitLengths (List.ofFn bits) =
      List.ofFn fun c : Fin m => List.ofFn fun b : Fin k => bits (finProdFinEquiv (c, b)) := by
  apply List.ext_getElem (by simp)
  intro c hc _
  have hc' : c < m := by simpa using hc
  rw [Cslib.ForMathlib.List.getElem_splitLengths_replicate _ hc', List.getElem_ofFn,
    Nat.mul_comm k c]
  exact BitString.listBlock_ofFn bits ⟨c, hc'⟩

/-- The reserved private processors of `streamProcessorWeight`, chunk by chunk. -/
private theorem streamProcessorWeight_eq_prod (processor : Desc) (w n t : ℕ)
    (bits : BitString (Writer.StreamPipeline.bitCount w n t)) :
    PublicCount.streamProcessorWeight processor w n t bits =
      ∏ c : Fin (processorCount w n t), Signed.universalCount (processorWord processor n
        (List.ofFn fun b : Fin (n / 8) => bits (finProdFinEquiv (c, b)))) := by
  unfold PublicCount.streamProcessorWeight
  rw [blocks_ofFn, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply]

/-- `sum_verifierDiagram_signedContraction` when the private chunks carry the stream bits of
`streamProcessorWeight` and the blank processor word counts one. -/
private theorem sum_verifierDiagram_signedContraction_stream (spec : ExteriorSpec a o)
    (w t : ℕ) (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (processorCount w n t * (n / 8)) → Fin o)
    (hpin : Function.Injective pins)
    (hcap : checkerWordCount C n + processorCount w n t ≤ R)
    (hfree : ∀ j, spec.output j = none → j ∉ Set.range pins)
    (hblank : Signed.universalCount
      (processorWord processor n (List.replicate (n / 8) false)) = 1) :
    let N := nativeLayout C (checkerCircuitBase checker processor src n)
    ∑ τ, Circuits.Arithmetic.ParseTable.signedContraction
        (LinkerWords.word (verifierDiagram (src := src) spec hn hh hp pins hpin hcap τ)) =
      ∑ x : BitString a, if spec.InputPinned x then
        packedGraphContraction C checker n N.consumers (fun _ => 0) x fun out =>
          if spec.OutputPinned pins out then
            PublicCount.streamProcessorWeight processor w n t (out ∘ pins)
          else 0
      else 0 := by
  intro N
  rw [sum_verifierDiagram_signedContraction spec hn hh hp pins hpin hcap hfree]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine congrArg (ite _ · _) (congrArg (packedGraphContraction C checker n N.consumers
    (fun _ => 0) x) (funext fun out => congrArg (ite _ · _) ?_))
  rw [hblank, one_pow, mul_one, streamProcessorWeight_eq_prod]
  simp only [Function.comp_apply]

end Contraction

section Count

open Turing.SignedReplay.PrivateBatch (privateWeight)
open RegisterTrace RegisterTrace.BinaryChoice RegisterTrace.Compiler.PublicCount
open RegisterTrace.Compiler.PublicWiring

/-- **The augmented verifier diagram counts the native accepting multiplicity.** One fixed
valid signed checker and processor serve every augmented public graph with `threshold ≤ n` and
`0 < t` whose program fields and registers fit in `w + 1` bits and whose advice leaves the cell
`2 ^ (w + 1)` zero: summing the signed contraction of the verifier diagram of
`augmentedExteriorSpec` over its exterior bits gives the native multiplicity of
`exists_packedAugmented_with_processor`. The threshold dominates the size bounds that
`verifierDiagram` needs; the rectangle has any number `R` of rows that holds the checker and the
private processors. -/
theorem exists_verifierDiagram_publicCount (d : Desc) :
    ∃ (checker processor : Desc) (threshold : ℕ),
      Signed.valid checker ∧ Signed.valid processor ∧
      ∃ (hn : 4096 ≤ threshold) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ threshold)
        (hp : 16 * (eDesc processor).length + 64 ≤ threshold),
      ∀ (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
        (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
        {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
        (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
        (dst : Fin 23) (h : WriterFits r (w + 1) n t) (hT : threshold ≤ n), 0 < t →
        (∀ pc : ℕ, let f := fields p[pc]?
          Fits (w + 1) f.first ∧ Fits (w + 1) f.second ∧ Fits (w + 1) f.third) →
        (∀ i, Fits (w + 1) (s.regs i)) → Probe.adviceMemory advice (2 ^ (w + 1)) = 0 →
        ∀ (src R : ℕ),
        let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
        ∀ hcap : checkerWordCount C n + processorCount (w + 1) n t ≤ R,
        ∑ τ, Circuits.Arithmetic.ParseTable.signedContraction
            (LinkerWords.word (verifierDiagram (src := src) (augmentedExteriorSpec w n t s)
              (hn.trans hT) (hh.trans hT) (hp.trans hT) (augmentedReadOutputIndex r (w + 1) n t)
              (augmentedReadOutputIndex_injective r (w + 1) n t) hcap τ)) =
          ((OracleComp.interpret (spec := unifSpec) answers
              (nativeJobs (w + 1) p t (.running (s.attach (Probe.adviceMemory advice))))).map
            (fun out => (out.bind (JobPath.accepted n.sqrt)).elim 0 (privateWeight n d))).sum := by
  obtain ⟨checker, hc, hd⟩ := exists_packedAugmented_with_processor
  obtain ⟨processor, T, hp, words, hcount⟩ := hd d
  refine ⟨checker, processor,
    max T (max 4096 (max (2 * ((delimit (eDesc checker)).length + 1))
      (16 * (eDesc processor).length + 64))), hc, hp, by omega, by omega, by omega, ?_⟩
  intro emit addr sel cmp family alu r w n t p s advice dst h hT ht hpf hs ha src R C hcap
  have hTn : T ≤ n := (le_max_left ..).trans hT
  rw [sum_verifierDiagram_signedContraction_stream (augmentedExteriorSpec w n t s) (w + 1) t _ _ _
    _ _ hcap (augmentedExteriorSpec_output_not_stream w n t s)
    ((words n hTn _ List.length_replicate).trans (chunkCount_zero n d))]
  rw [← sum_packedAugmentedOutputCount_eq_pinned emit addr sel cmp family alu w n t p s advice dst
    h checker n _ _ _ ht]
  exact hcount emit addr sel cmp family alu w n t p s advice dst h hTn hpf hs ha _ _

end Count

end Cslib.WordRAM.Probe.NativeTraceCheck

end
