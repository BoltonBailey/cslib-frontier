/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.FreeDiagramEvaluator
public import CslibFrontier.Computability.WordRAM.Trace.AugmentedFreeSites
public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramRows

/-!
# The augmented verifier diagram with free exterior sites

The verifier diagram of the augmented public graph is a family of diagrams, indexed by the bits
`τ` written at its exterior sites. Its words, indexed by `τ` and the link bits, form one word
family `LinkerWords.diagramWords`. Leaving the exterior sites free instead gives the `FreeDiagram`
`augmentedFreeDiagram`, whose sites are numbered by the explicit bijection `augmentedSiteEquiv`
rather than by `Fintype.equivFin`. Renumbering the sites only renumbers the exterior bits, so both
word families have the same checked records, and `FreeDiagramEvaluator` counts them with a single
run of the coefficient program.

## Main definitions

* `augmentedFreeDiagram`: the augmented verifier diagram as a `FreeDiagram`, with its sites
  numbered by `augmentedSiteEquiv`.

## Main results

* `cast_card_wiringRecords_diagramWords_eq_freeCoefficientClock_value`: cast to a commutative
  ring, the number of checked records of the words of the augmented verifier diagram is the value
  of the coefficient clock of `augmentedFreeDiagram`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  §16.2, proof of Lemma 16.2 (p. 66)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.WordRAM.Probe.NativeTraceCheck

open Circuits Circuits.Boolean Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open RegisterTrace RegisterTrace.Jobs RegisterTrace.Jobs.Writer
open RegisterTrace.Compiler RegisterTrace.Compiler.PairSweep RegisterTrace.Compiler.VerifierDiagram
open RegisterTrace.Compiler.PublicCount RegisterTrace.Compiler.RowAdjacency
open RegisterTrace.Compiler.PublicWiring
open RegisterTrace.Compiler.LinkerWords
open Circuits.Arithmetic.ParseTable Circuits.Arithmetic.ParseTable.RecordWords
open Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

/-- Assigning the free sites of `F` in another order does not change the number of checked
records: if the sites of `F` are `sites` renumbered by `σ`, the words of the diagrams that assign
the bits `τ` at `sites` have as many checked records as the words of `F`. -/
private theorem card_wiringRecords_diagramWords_assignedDiagram {p n links free k sz : ℕ}
    (F : FreeDiagram p n links free) (sites : Fin k ↪ Slot p n) (σ : Fin free ≃ Fin k)
    (hs : F.site = σ.toEmbedding.trans sites) (ν : Param (n * 2) sz n →₀ ℕ) :
    (wiringRecords sz (diagramWords (ExteriorChoices.assignedDiagram F.diagram sites)) ν).card =
      (wiringRecords sz F.word ν).card := by
  let e : (Σ _ : BitString k, BitString links) ≃ (Σ _ : BitString free, BitString links) :=
    (Equiv.sigmaEquivProd _ _).trans
      ((Equiv.prodCongr (σ.symm.arrowCongr (Equiv.refl Bool)) (Equiv.refl _)).trans
        (Equiv.sigmaEquivProd _ _).symm)
  rw [card_wiringRecords_freeWord F ν]
  apply Nat.cast_injective (R := ℤ)
  rw [← coeff_wiringPolynomial, ← coeff_wiringPolynomial, wiringPolynomial, wiringPolynomial]
  congr 2
  refine Fintype.sum_equiv e _ _ fun a => ?_
  rcases a with ⟨τ, β⟩
  simp only [diagramWords, e, hs, Equiv.trans_apply, Equiv.sigmaEquivProd_apply,
    Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.sigmaEquivProd_symm_apply]
  rw [← assignedDiagram_reindex F.diagram sites σ τ]
  rfl

/-- The augmented verifier diagram as a `FreeDiagram`: the pinned rectangle diagram of the
augmented public graph, with its free exterior sites numbered by `augmentedSiteEquiv`. -/
@[expose] noncomputable def augmentedFreeDiagram (emit : EventOutput.Family) (addr : AddressFamily)
    (sel : SelectFamily) (cmp : RowAdjacency.Family) (family : PublicControl.Family)
    (alu : ExactArithmetic.Family) {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r))
    (s : Registers r) (advice : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (ht : 1 ≤ t) (h : WriterFits r (w + 1) n t) (checker processor : Desc)
    (src R : ℕ) (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (hcap : checkerWordCount (augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice
      dst h) n + processorCount (w + 1) n t ≤ R) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s advice dst h
    let N := nativeLayout C (checkerCircuitBase checker processor src n)
    FreeDiagram R n
      (2 * (consumerLayout C N.consumers).count + processorCount (w + 1) n t * (n / 8))
      (augmentedFreeSiteCount r (w + 1) n t s.pc C.size) where
  diagram :=
    pinnedDiagram
      (rectangleDiagram _ checker processor src n R (processorCount (w + 1) n t) hn hh hp
        (augmentedReadOutputIndex r (w + 1) n t)
        (augmentedReadOutputIndex_injective r (w + 1) n t) hcap)
      (rectanglePin (augmentedExteriorSpec w n t s) (by omega) hh
        ((Nat.le_add_right ..).trans hcap))
  site :=
    (augmentedSiteEquiv w n t s _ ht).toEmbedding.trans
      (rectangleExteriorSites (processor := processor) (src := src) (augmentedExteriorSpec w n t s)
        (by omega) hh ((Nat.le_add_right ..).trans hcap))
  disjoint i u heq :=
    rectangleExteriorSites_not_linked (src := src) _ hn hh hp
      (augmentedReadOutputIndex r (w + 1) n t) (augmentedReadOutputIndex_injective r (w + 1) n t)
      hcap (augmentedExteriorSpec_output_not_stream w n t s) (augmentedSiteEquiv w n t s _ ht i)
      ⟨u, heq.symm⟩

/-- **The checked records of the augmented verifier diagram are counted by one clock.** Cast to
a commutative ring, the number of checked records of `diagramWords` of the augmented verifier
diagram, over all exterior and link bits, is the value of the coefficient clock of
`augmentedFreeDiagram`, when the clock runs for at least `pathTicks` steps, the literal advice is
the initial memory, and the program's operands, the memory size and every exponent of `ν` fit in
`wc` bits. -/
theorem cast_card_wiringRecords_diagramWords_eq_freeCoefficientClock_value
    {R₀ : Type*} [CommRing R₀]
    (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {r : ℕ} (w n t : ℕ) (p : List (Instruction .exact r)) (s : Registers r)
    (adviceV : List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (dst : Fin 23) (ht : 1 ≤ t) (h : WriterFits r (w + 1) n t) (checker processor : Desc)
    (src R : ℕ) (hn : 4096 ≤ n) (hh : 2 * ((delimit (eDesc checker)).length + 1) ≤ n)
    (hp : 16 * (eDesc processor).length + 64 ≤ n)
    (hcap : checkerWordCount (augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV
      dst h) n + processorCount (w + 1) n t ≤ R)
    {wc sz high low degree : ℕ} (ν : Param (n * 2) sz n →₀ ℕ) (hhigh : 2 ≤ high)
    (hdeg : 2 ≤ degree) (hop : Fits wc (maxOperand (program.map Jobs.Instruction.native)))
    (hspace : Fits wc (NativeVerifier.space sz n (2 * n - 1) R)) (hq : ∀ a, Fits wc (ν a))
    (clock : ℕ) (adviceC : List (Fin (2 ^ (wc + 1)) × Fin (2 ^ wc)))
    (cap : adviceC.length + clock ≤ 2 ^ (high + low))
    (cmpC : RowAdjacency.Family) (controlC : PublicControl.Family)
    (aluC : ExactArithmetic.Family) :
    let C := augmentedGraphCircuit emit addr sel cmp family alu w n t p s adviceV dst h
    let N := nativeLayout C (checkerCircuitBase checker processor src n)
    let links := 2 * (consumerLayout C N.consumers).count + processorCount (w + 1) n t * (n / 8)
    let free := augmentedFreeSiteCount r (w + 1) n t s.pc C.size
    let F := augmentedFreeDiagram emit addr sel cmp family alu w n t p s adviceV dst ht h
      checker processor src R hn hh hp hcap
    pathTicks wc sz n (2 * n - 1) R (links + free) ≤ clock →
    Probe.adviceMemory adviceC =
      (start wc sz n (2 * n - 1) R (links + free) 0 (freeDiagramInput (2 * n - 1) F ν)).mem →
    ((wiringRecords sz (diagramWords (verifierDiagram (src := src) (augmentedExteriorSpec w n t s)
        hn hh hp (augmentedReadOutputIndex r (w + 1) n t)
        (augmentedReadOutputIndex_injective r (w + 1) n t) hcap)) ν).card : R₀) =
      (freeCoefficientClock F ν hhigh hdeg clock adviceC cap cmpC controlC aluC).value := by
  intro C N links free F hclock hm
  have hR : Fits wc R := hspace.of_le <| by
    rw [NativeVerifier.space_eq]
    have := Nat.le_mul_of_pos_left R (show 0 < 7 * (2 * n - 1) + n by omega)
    omega
  have hcard := card_wiringRecords_diagramWords_assignedDiagram F
    ((Fintype.equivFin _).symm.toEmbedding.trans
      (rectangleExteriorSites (processor := processor) (src := src) (augmentedExteriorSpec w n t s)
        (by omega) hh ((Nat.le_add_right ..).trans hcap)))
    ((augmentedSiteEquiv w n t s _ ht).trans (Fintype.equivFin _))
    (Function.Embedding.ext fun i => congrArg (rectangleExteriorSites _ _ hh _)
      ((Fintype.equivFin _).symm_apply_apply (augmentedSiteEquiv w n t s _ ht i)).symm) ν
  refine (congrArg Nat.cast hcard).trans ?_
  rw [← Int.cast_natCast, ← coeff_wiringPolynomial]
  exact coeff_cast_eq_freeCoefficientClock_value F ν hhigh hdeg hop hR hspace hq clock hclock
    adviceC cap hm cmpC controlC aluC

end Cslib.WordRAM.Probe.NativeTraceCheck

end
