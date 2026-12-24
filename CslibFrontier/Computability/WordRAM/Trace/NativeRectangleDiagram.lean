/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.LinkerWords.PackedGraph
public import CslibFrontier.Computability.WordRAM.Trace.PackedCheckerGraph
public import CslibFrontier.Computability.WordRAM.Trace.PackedExteriorLinks
public import CslibFrontier.Computability.WordRAM.Trace.TerminalFanoutPorts
import Mathlib.Tactic.FinCases

/-!
# The linker diagram of the checker and private processor rectangle

The native verifier reserves a rectangle of processor words. Its first rows hold the packed
checker words of a Boolean circuit's checker graph, and the remaining rows hold the private
processor's chunks. This file assembles the canonical wiring diagram over the whole rectangle.
It is determined by the circuit `C` and the rectangle's layout alone.

The diagram has two kinds of links. The internal links are the pairs that the native pair sweep
matches on the canonical consumer rows of `C`: main's
`Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.circuitConsumerMemory`, with zero outside the
rows. The stream links join the exterior copy port of each reserved output to one payload slot
of a private chunk. The checker's exterior ports are never endpoints of an internal link, so the
two families do not collide, and the whole wiring is one injective endpoint map.

Nothing here is about a particular run of the verifier. A caller that relates the diagram to an
actual run must show that the run's consumer table is the canonical one, for example from the
normalized circuit source.

The free slots are what the verifier must control. A third port of a checker vertex is free
exactly when it is the terminal port of an original wire after the fan-out sweep, and such a
terminal port is never linked.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.Compiler.PairSweep.checkerCircuitBase`: the base of the circuit
  source rows.
* `Cslib.WordRAM.Probe.NativeTraceCheck.writtenCheckerDiagram`: the internal links over the
  checker rows, from the canonical consumer rows, with the checker words as literals.
* `Cslib.WordRAM.Probe.NativeTraceCheck.checkerBoundary`: the exterior input and output ports of
  the checker graph.
* `Cslib.WordRAM.Probe.NativeTraceCheck.rectangleDiagram`: the internal links followed by the
  stream links, over the full rectangle.
* `Cslib.WordRAM.Probe.NativeTraceCheck.rectangleTerminalPorts`: the terminal port of every
  original wire, in the full rectangle.

## Main results

* `Cslib.WordRAM.Probe.NativeTraceCheck.checkerBoundary_not_linked`: no exterior port is an
  endpoint of an internal link.
* `Cslib.WordRAM.Probe.NativeTraceCheck.rectangleDiagram_unmatched_third_iff`: a third port is
  free in the full diagram exactly when it is the terminal port of some original wire.
* `Cslib.WordRAM.Probe.NativeTraceCheck.rectangleTerminalPorts_not_linked`: no terminal port is
  linked in the full diagram.
-/

@[expose] public section

namespace Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

open Circuits Circuits.Boolean Jobs Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- The base address of the normalized circuit source rows. They follow the source, the private
processor's slot prefix and the checker header. -/
def checkerCircuitBase (checker processor : Desc) (src width : ℕ) : ℕ :=
  src + (processorSlotPrefix processor width).length + (delimit (eDesc checker)).length

end Cslib.WordRAM.RegisterTrace.Compiler.PairSweep

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Jobs
open RegisterTrace.Jobs.CheckerPins
open scoped Nat

section Links

variable {p n : ℕ}

/-- Embed the slots of the first `p` processors in a rectangle of `R` processors. -/
def liftSlots {R : ℕ} (h : p ≤ R) : LinkerWords.Slot p n ↪ LinkerWords.Slot R n :=
  (Fin.castLEEmb h).prodMap (Function.Embedding.refl _)

/-- The endpoints of `a` links followed by those of `b` further links, when no slot is an
endpoint in both families. The link index is split by `finSumFinEquiv.symm` and the side index is
distributed over the sum, which lands in the domain of `Sum.elim left right`. -/
def appendEndpoints {a b : ℕ} (left : (Fin a × Fin 2) ↪ LinkerWords.Slot p n)
    (right : (Fin b × Fin 2) ↪ LinkerWords.Slot p n) (h : ∀ l r, left l ≠ right r) :
    (Fin (a + b) × Fin 2) ↪ LinkerWords.Slot p n where
  toFun := Sum.elim left right ∘
    (finSumFinEquiv.symm.prodCongr (.refl _)).trans (.sumProdDistrib _ _ _)
  inj' := (left.injective.sumElim right.injective h).comp (Equiv.injective _)

variable {a b : ℕ} (left : (Fin a × Fin 2) ↪ LinkerWords.Slot p n)
  (right : (Fin b × Fin 2) ↪ LinkerWords.Slot p n) (h : ∀ l r, left l ≠ right r)

/-- The first `a` links are those of `left`. -/
theorem appendEndpoints_left (i : Fin a) (j : Fin 2) :
    appendEndpoints left right h (Fin.castAdd b i, j) = left (i, j) := by
  simp [appendEndpoints]

/-- The last `b` links are those of `right`. -/
theorem appendEndpoints_right (i : Fin b) (j : Fin 2) :
    appendEndpoints left right h (Fin.natAdd a i, j) = right (i, j) := by
  simp [appendEndpoints]

/-- The endpoints of the appended links are those of the two families. -/
theorem range_appendEndpoints :
    Set.range (appendEndpoints left right h) = Set.range left ∪ Set.range right :=
  ((finSumFinEquiv.symm.prodCongr (.refl _)).trans (.sumProdDistrib _ _ _)).surjective.range_comp
    (Sum.elim left right) |>.trans (Set.Sum.elim_range left right)

end Links

variable {a o : ℕ} (C : Circuit signature a o) (checker processor : Desc)

/-- The literal bit at row `s.1` and offset `s.2` of the checker words, with the exterior and
linker positions blank. -/
def checkerLiteral (n : ℕ) (s : ℕ × ℕ) : Bool :=
  ((((checkerWords checker n (checkerRecords C)).map
    (List.map (Sum.elim id fun _ => false)))[s.1]?).bind fun word => word[s.2]?).getD false

/-- The internal links of the checker rows: the pairs of the native pair sweep on the canonical
consumer rows of `C` (`circuitConsumerMemory`, zero elsewhere), with the checker words as
literals. The diagram depends only on `C` and the layout. -/
def writtenCheckerDiagram (src n : ℕ) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) :
    LinkerWords.Diagram (checkerWordCount C n) n
      (2 * (consumerLayout C
        (nativeLayout C (checkerCircuitBase checker processor src n)).consumers).count) :=
  let N := nativeLayout C (checkerCircuitBase checker processor src n)
  let G := consumerLayout C N.consumers
  LinkerWords.packedDiagram G (circuitConsumerMemory C G (consumerOrder C) fun _ => 0)
    (circuitConsumerMemory_valid C G (consumerOrder C) (fun _ => 0) le_rfl) checker n hn hh
    fun s => checkerLiteral C checker n (s.1.val, s.2.val)

/-- The exterior ports of the checker graph: port `0` of each input vertex and port `1` of each
designated output vertex. -/
def checkerBoundary (n : ℕ) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) :
    Fin a ⊕ Fin o ↪ LinkerWords.Slot (checkerWordCount C n) n :=
  let input : Fin a → Fin (checkerVertexCount C) :=
    Fin.castLE (by unfold checkerVertexCount; omega)
  let vertex : Fin a ⊕ Fin o ↪ Fin (checkerVertexCount C) × Fin 3 :=
    ⟨Sum.elim (fun i => (input i, 0)) fun j => (outputVertex C j, 1), by
      refine Function.Injective.sumElim (fun i j he => ?_) (fun i j he => ?_) fun i j he => ?_
      · exact Fin.ext (by simpa [input] using congrArg (fun q => q.1.val) he)
      · have hv := congrArg (fun q => q.1.val) he
        exact Fin.ext (by simpa [outputVertex] using hv)
      · exact absurd (congrArg Prod.snd he) (by simp)⟩
  vertex.trans (packedIncidenceSlot checker n _ hn hh)

/-- Every word of the canonical pair tape is the third port of a vertex, a port of a junction
vertex (beyond the original vertices), or the receiving port of a consumer. -/
theorem pairWords_cases (base : ℕ) (rest : ℕ → ℕ) (i : Fin (consumerLayout C base).count)
    (j : Fin 4) :
    let w := pairWords (consumerLayout C base)
      (circuitConsumerMemory C (consumerLayout C base) (consumerOrder C) rest) i.val j
    w % 3 = 2 ∨ 3 * (a + C.size + o) ≤ w ∨ ∃ c : CircuitConsumer C, w = circuitOwner C c := by
  have ht := circuitConsumerMemory_valid C (consumerLayout C base) (consumerOrder C) rest le_rfl
  fin_cases j
  · exact .inl (upstream_bound _ _ _ i.val (ht.wire i.val i.isLt) i.isLt.le).2
  · exact .inr (.inl (Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)))
  · exact .inr (.inl ((Nat.mul_le_mul_left 3 (Nat.le_add_right _ _)).trans (Nat.le_succ _)))
  · exact .inr (.inr ⟨_, (circuitConsumerMemory_pair C (consumerLayout C base)
      (consumerOrder C) rest i).2⟩)

/-- No word of the pair tape names an exterior port: an input's port `0` or an output's
port `1`. -/
private theorem pairWords_ne_boundary (base : ℕ) (rest : ℕ → ℕ)
    (i : Fin (consumerLayout C base).count) (j : Fin 4) (v q : ℕ)
    (hq : q = 0 ∧ v < a ∨ q = 1 ∧ a + C.size ≤ v ∧ v < a + C.size + o)
    (he : pairWords (consumerLayout C base) (circuitConsumerMemory C (consumerLayout C base)
      (consumerOrder C) rest) i.val j = 3 * v + q) : False := by
  rcases pairWords_cases C base rest i j with h | h | ⟨c, hc⟩
  · omega
  · omega
  rw [hc] at he
  obtain ⟨g, k⟩ | z := c
  · have := k.isLt.trans_le (arity_le_two (C.program.lines g).op)
    change 3 * (a + g.val) + k.val = _ at he
    omega
  · change 3 * (a + C.size + z.val) = _ at he
    omega

/-- No exterior port is an endpoint of an internal link. -/
theorem checkerBoundary_not_linked (src n : ℕ) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (q : Fin a ⊕ Fin o) :
    checkerBoundary C checker n hn hh q ∉
      Set.range (writtenCheckerDiagram C checker processor src n hn hh).endpoint := by
  rintro ⟨u, hu⟩
  unfold writtenCheckerDiagram checkerBoundary at hu
  dsimp only [LinkerWords.packedDiagram, matchedPackedPorts, Function.Embedding.trans_apply] at hu
  have hr := congrArg (fun v => 3 * v.1.val + v.2.val)
    ((packedIncidenceSlot checker n _ hn hh).injective hu)
  generalize LinkerWords.endpointOrder _ u = z at hr
  obtain ⟨k, j⟩ := z
  simp only [Equiv.toEmbedding_apply, rawCoordinates_val, matchedPorts_val] at hr
  rcases q with i | i
  · exact pairWords_ne_boundary C _ _ k j i.val 0 (.inl ⟨rfl, i.isLt⟩) (hr.trans (by simp))
  · exact pairWords_ne_boundary C _ _ k j (a + C.size + i.val) 1
      (.inr ⟨rfl, Nat.le_add_right .., Nat.add_lt_add_left i.isLt _⟩)
      (hr.trans (by simp [outputVertex]))

/-- The stream links: link `i` joins the exterior copy port of output `pins i`, in the checker
rows, to one payload slot of a private chunk, in the rows after them. -/
def streamEndpoints (n count R : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (hcap : checkerWordCount C n + count ≤ R) :
    (Fin (count * (n / 8)) × Fin 2) ↪ LinkerWords.Slot R n where
  toFun x :=
    let e := finalStreamLink C checker processor n count (by omega) hh pins x.1
    have hb := finalStreamLink_bounds C checker processor n count hn hh hp pins x.1
    if x.2 = 0 then
      (⟨e.sourceProcessor, hb.1.trans_le ((Nat.le_add_right ..).trans hcap)⟩,
        ⟨e.sourceSlot, hb.2.2.2.1⟩)
    else (⟨e.privateProcessor, hb.2.2.1.trans_le hcap⟩, ⟨e.privateSlot, hb.2.2.2.2⟩)
  inj' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ he
    have hb := finalStreamLink_bounds C checker processor n count hn hh hp pins i
    have hb' := finalStreamLink_bounds C checker processor n count hn hh hp pins i'
    dsimp only at hb hb'
    have hv := congrArg (fun q : LinkerWords.Slot R n => (q.1.val, q.2.val)) he
    fin_cases j <;> fin_cases j' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      ↓reduceIte, one_ne_zero] at hv
    · exact Prod.ext (finalStreamLink_sources_injective C checker processor n count
        (by omega) hh pins hpin hv) rfl
    · have := congrArg Prod.fst hv
      omega
    · have := congrArg Prod.fst hv
      omega
    · exact Prod.ext (finalStreamLink_targets_injective C checker processor n count
        (by omega) hh pins hv) rfl

/-- The literal bit of every slot of the full rectangle: the checker words in the first `k` rows,
and the private processor's slot template, with blank payloads, in every later row. -/
def rectangleLiteral {p n : ℕ} (k : ℕ) (s : LinkerWords.Slot p n) : Bool :=
  if s.1.val < k then checkerLiteral C checker n (s.1.val, s.2.val)
  else (((processorSlots processor n).map (Sum.elim id fun _ => false))[s.2.val]?).getD false

/-- The wiring of the full rectangle: the internal links of the checker rows, followed by the
stream links to the private rows. -/
def rectangleDiagram (src n R count : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (hcap : checkerWordCount C n + count ≤ R) :
    LinkerWords.Diagram R n (2 * (consumerLayout C
      (nativeLayout C (checkerCircuitBase checker processor src n)).consumers).count +
        count * (n / 8)) where
  endpoint := appendEndpoints
    ((writtenCheckerDiagram C checker processor src n (by omega) hh).endpoint.trans
      (liftSlots ((Nat.le_add_right ..).trans hcap)))
    (streamEndpoints C checker processor n count R hn hh hp pins hpin hcap) (
    -- An internal link stays in the checker rows and avoids the exterior ports. A stream link
    -- starts at an exterior port and ends after the checker rows.
    fun x y he => by
      obtain ⟨i, j⟩ := y
      fin_cases j
      · refine checkerBoundary_not_linked C checker processor src n (by omega) hh (.inr (pins i))
          ⟨x, (liftSlots ((Nat.le_add_right ..).trans hcap)).injective ?_⟩
        exact he.trans (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
      · have hb := (finalStreamLink_bounds C checker processor n count hn hh hp pins i).2.1
        have hrow := ((writtenCheckerDiagram C checker processor src n (by omega) hh).endpoint
          x).1.isLt
        have hpos : ((writtenCheckerDiagram C checker processor src n (by omega) hh).endpoint
            x).1.val =
            (finalStreamLink C checker processor n count (by omega) hh pins i).privateProcessor :=
          congrArg (fun s : LinkerWords.Slot R n => s.1.val) he
        omega)
  literal := rectangleLiteral C checker processor (checkerWordCount C n)

section StreamEnds

variable {C checker processor} {src n R count : ℕ} (hn : 4096 ≤ n)
  (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
  (hp : 16 * (eDesc processor).length + 64 ≤ n)
  (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
  (hcap : checkerWordCount C n + count ≤ R)

/-- The checker end of stream link `i` is the copy port of its output vertex. -/
theorem rectangleDiagram_endpoint_natAdd_zero (i : Fin (count * (n / 8))) :
    (rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap).endpoint
        (Fin.natAdd _ i, 0) =
      liftSlots ((Nat.le_add_right ..).trans hcap)
        (packedIncidenceSlot checker n (checkerVertexCount C) (by omega) hh
          (outputVertex C (pins i), 1)) := by
  dsimp only [rectangleDiagram]
  rw [appendEndpoints_right]
  exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)

/-- The private end of stream link `i` sits in the private row of its chunk. -/
theorem rectangleDiagram_endpoint_natAdd_one_fst_val (i : Fin (count * (n / 8))) :
    ((rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap).endpoint
        (Fin.natAdd _ i, 1)).1.val =
      checkerWordCount C n + (finProdFinEquiv.symm i).1.val := by
  dsimp only [rectangleDiagram]
  rw [appendEndpoints_right]
  rfl

/-- The private end of stream link `i` sits at the slot address of its bit. -/
theorem rectangleDiagram_endpoint_natAdd_one_snd_val (i : Fin (count * (n / 8))) :
    ((rectangleDiagram C checker processor src n R count hn hh hp pins hpin hcap).endpoint
        (Fin.natAdd _ i, 1)).2.val =
      processorSlotAddress processor n (finProdFinEquiv.symm i).2 := by
  dsimp only [rectangleDiagram]
  rw [appendEndpoints_right]
  rfl

end StreamEnds

/-- The terminal port of every original wire after the fan-out sweep on the canonical consumer
rows of `C`, in the full rectangle. -/
def rectangleTerminalPorts (src n R : ℕ) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (hR : checkerWordCount C n ≤ R) :
    Fin (a + C.size + o) ↪ LinkerWords.Slot R n :=
  let N := nativeLayout C (checkerCircuitBase checker processor src n)
  let G := consumerLayout C N.consumers
  (packedTerminalFanoutPorts G (circuitConsumerMemory C G (consumerOrder C) fun _ => 0) checker n
    hn hh).trans (liftSlots hR)

/-- The third port of checker vertex `v`, in the full rectangle. -/
def rectangleThirdPort (n R : ℕ) (hn : 24 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n) (hR : checkerWordCount C n ≤ R)
    (v : Fin (checkerVertexCount C)) : LinkerWords.Slot R n :=
  liftSlots hR (packedIncidenceSlot checker n _ hn hh (v, 2))

/-- A third port is free in the full diagram exactly when it is the terminal port of an original
wire. The stream links use only second ports and private rows. -/
theorem rectangleDiagram_unmatched_third_iff (src n R count : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (hcap : checkerWordCount C n + count ≤ R) (v : Fin (checkerVertexCount C)) :
    let hR := (Nat.le_add_right ..).trans hcap
    rectangleThirdPort C checker n R (by omega) hh hR v ∉
        Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
          hcap).endpoint ↔
      ∃ w, rectangleTerminalPorts C checker processor src n R (by omega) hh hR w =
        rectangleThirdPort C checker n R (by omega) hh hR v := by
  intro hR
  let N := nativeLayout C (checkerCircuitBase checker processor src n)
  let G := consumerLayout C N.consumers
  let left := (writtenCheckerDiagram C checker processor src n (by omega) hh).endpoint.trans
    (liftSlots hR)
  let right := streamEndpoints C checker processor n count R hn hh hp pins hpin hcap
  let place := packedIncidenceSlot checker n (G.wireCount + G.count) (by omega) hh
  have hright : liftSlots hR (place (v, 2)) ∉ Set.range right := by
    rintro ⟨⟨i, j⟩, hj⟩
    fin_cases j
    · have he : right (i, 0) = liftSlots hR (place (outputVertex C (pins i), 1)) := rfl
      exact absurd (congrArg Prod.snd (place.injective ((liftSlots hR).injective
        (he.symm.trans hj)))) (by simp)
    · have hb := (finalStreamLink_bounds C checker processor n count hn hh hp pins i).2.1
      exact (place (v, 2)).1.isLt.not_ge
        (congrArg (fun s : LinkerWords.Slot R n => s.1.val) hj ▸ hb)
  have hsplit : liftSlots hR (place (v, 2)) ∈ Set.range (rectangleDiagram C checker processor
      src n R count hn hh hp pins hpin hcap).endpoint ↔
      liftSlots hR (place (v, 2)) ∈ Set.range left ∨
        liftSlots hR (place (v, 2)) ∈ Set.range right := by
    dsimp only [rectangleDiagram]
    rw [range_appendEndpoints, Set.mem_union]
  change liftSlots hR (place (v, 2)) ∉ _ ↔ ∃ w, _ = liftSlots hR (place (v, 2))
  rw [hsplit, or_iff_left hright]
  let m := circuitConsumerMemory C G (consumerOrder C) fun _ => 0
  let table := circuitConsumerMemory_valid C G (consumerOrder C) (fun _ => 0) le_rfl
  let E := matchedPackedPorts G m table checker n (by omega) hh
  let e := LinkerWords.endpointOrder G.count
  have hleft : liftSlots hR (place (v, 2)) ∈ Set.range left ↔ place (v, 2) ∈ Set.range E :=
    ⟨fun ⟨z, hz⟩ => ⟨e z, (liftSlots hR).injective hz⟩, fun ⟨z, hz⟩ =>
      ⟨e.symm z, congrArg (liftSlots hR) ((congrArg E (e.apply_symm_apply z)).trans hz)⟩⟩
  rw [hleft, packed_unmatched_third_port_iff G m table checker n (by omega) hh v]
  exact exists_congr fun w => (liftSlots hR).injective.eq_iff.symm

/-- No terminal port is an endpoint of a link of the full rectangle diagram. -/
theorem rectangleTerminalPorts_not_linked (src n R count : ℕ) (hn : 4096 ≤ n)
    (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (pins : Fin (count * (n / 8)) → Fin o) (hpin : Function.Injective pins)
    (hcap : checkerWordCount C n + count ≤ R) (w : Fin (a + C.size + o)) :
    rectangleTerminalPorts C checker processor src n R (by omega) hh
        ((Nat.le_add_right ..).trans hcap) w ∉
      Set.range (rectangleDiagram C checker processor src n R count hn hh hp pins hpin
        hcap).endpoint := by
  let hR := (Nat.le_add_right ..).trans hcap
  let N := nativeLayout C (checkerCircuitBase checker processor src n)
  let G := consumerLayout C N.consumers
  let m := circuitConsumerMemory C G (consumerOrder C) fun _ => 0
  obtain ⟨v, hv⟩ := packedTerminalFanoutPorts_third G m checker n (by omega) hh w
  have he : rectangleTerminalPorts C checker processor src n R (by omega) hh hR w =
      rectangleThirdPort C checker n R (by omega) hh hR v :=
    congrArg (liftSlots hR) hv
  exact he ▸ (rectangleDiagram_unmatched_third_iff C checker processor src n R count hn hh hp
    pins hpin hcap v).mpr ⟨w, he⟩

end Cslib.WordRAM.Probe.NativeTraceCheck

end
