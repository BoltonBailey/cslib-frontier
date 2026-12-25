/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.AugmentedFreeSites
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BinaryColumn
public import CslibFrontier.Computability.WordRAM.Trace.BinaryJobs
public import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramRows
import CslibFrontier.Computability.WordRAM.Trace.VerifierDiagramContraction

/-!
# Agreement of the diagonal verifier with the binary column

The diagonal verifier is a public program `p` that runs on the advice written for one source
`src`. Its signed accepting multiplicity is to agree modulo `q`, at every target, with the
binary-guess column `BinaryProcessorColumn` of a family of words. This file isolates two
identities modulo `q`, as the statement `DiagonalOutput`, and proves that they give such a
family.

The first identity decomposes the verifier's signed multiplicity at each target: the seed
contributes the weight of the empty job, and each pair of a source and an exponent contributes
the number of matrix entry choices times a coefficient `inner src m`. The second identity says
that `inner src m` is the number of checked records of `LinkerWords.diagramWords` of the source's
augmented verifier diagram at the exponent `m`, whenever `n` satisfies the size bounds of
`verifierDiagram`. The proof takes the words of each source's verifier diagram as the family:
`exists_verifierDiagram_publicCount` turns the verifier's multiplicity into the summed signed
contraction of the diagram, and `cast_card_binaryProcessorColumn` expands the column in the same
coefficients.

## Main definitions

* `DiagonalOutput`: the advice of each source, with the decomposition of the verifier's signed
  multiplicity and the record count of each source's verifier diagram, both modulo `q`.
* `HasDiagonalAgreement`: from `DiagonalOutput`, some family of words whose signed contraction
  agrees modulo `q` with the binary column at every target.

## Main results

* `exists_diagonal_agreement`: for every private processor `d`, one fixed checker and
  processor, with a threshold that bounds the checker's description, have the agreement
  property `HasDiagonalAgreement`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 19,
  proof of Theorem 12.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

open Turing.SignedReplay.PrivateBatch
open Turing.MultiTapeTM.Universal
open Cslib.WordRAM Cslib.WordRAM.RegisterTrace
open Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.RegisterTrace.Jobs
open Cslib.WordRAM.RegisterTrace.Compiler.PublicCount
open Cslib.WordRAM.RegisterTrace.Compiler.PairSweep
open Cslib.WordRAM.RegisterTrace.Compiler.PublicWiring
open Cslib.WordRAM.RegisterTrace.BinaryChoice
open Cslib.WordRAM.Probe.NativeTraceCheck
open CartierRow

/-- The two identities of a diagonal verifier at the seed `seed`, modulo `q`. There are advice
writes `advice src` for every source, which leave the cell `2 ^ (w + 1)` zero, and coefficients
`inner src m` in `ZMod q`, such that

* at every target, modulo `q`, the verifier's signed accepting multiplicity on the advice of the
  target is the seed's weight of the empty job plus the sum, over sources and exponents `m` of
  degree at most `L`, of the number of matrix entry choices times `inner src m`;
* the checker rows and the private processors fit in `R` rows for every source, and, whenever
  `n` satisfies the size bounds of `verifierDiagram`, `inner src m` is the number of checked
  records modulo `q` of `LinkerWords.diagramWords` of the source's augmented verifier diagram at
  the exponent `m`. -/
@[expose] def DiagonalOutput (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {q : ℕ} [Fact q.Prime] {k : Type} [Field k] [Finite k] [CharP k q] [Algebra (ZMod q) k]
    {n sz h a r w t : ℕ}
    (B : Module.Basis (Fin a) (ZMod q) k) (param : Param (n * 2) sz n ≃ Fin h)
    (g : Param (n * 2) sz n → MvPolynomial (Option (Param (n * 2) sz n)) k) (u : ℕ)
    (p : List (Instruction .exact r)) (regs : Fin r → ℕ) (dst : Fin 23)
    (hfit : WriterFits r (w + 1) n t)
    (checker processor d : Desc) (R S L H : ℕ)
    (seed : Index (Param (n * 2) sz n) (Fin a) H) : Prop :=
  let J := Index (Param (n * 2) sz n) (Fin a) H
  let s : Registers r := ⟨0, regs⟩
  ∃ (advice : J → List (Fin (2 ^ ((w + 1) + 1)) × Fin (2 ^ (w + 1))))
    (inner : J → (Param (n * 2) sz n → Fin (L + 1)) → ZMod q),
    let mem := fun src => Probe.adviceMemory (advice src)
    let C := fun src =>
      augmentedGraphCircuit emit addr sel cmp family alu w n t p s (advice src) dst hfit
    (∀ src, mem src (2 ^ (w + 1)) = 0) ∧
    (∀ target,
      ((∑ slots : Fin t → Slot (w + 1),
        (verifyJobs (w + 1) p t slots s (mem target)).elim 0
          (fun z => (z.accepted n.sqrt).elim 0 (privateWeight n d)) : ℤ) : ZMod q) =
        ((if target = seed then privateWeight n d [] else 0 : ℤ) : ZMod q) +
          ∑ pair : J × {m : Fin h → Fin (L + 1) // InDegree m},
            let m := fun j => pair.2.val (param j)
            (Nat.card (MatrixEntryChoices B u S H (polynomialAmbient (∏ i, g i))
              (ambientExponent m) pair.1 target) : ZMod q) * inner pair.1 m) ∧
    ∃ (hcap : ∀ src, checkerWordCount (C src) n + processorCount (w + 1) n t ≤ R),
      ∀ src (hn : 4096 ≤ n) (hh : 2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ n)
        (hp : 16 * (eDesc processor).length + 64 ≤ n),
        let Dg := verifierDiagram (src := 0) (augmentedExteriorSpec w n t s) hn hh hp
          (augmentedReadOutputIndex r (w + 1) n t)
          (augmentedReadOutputIndex_injective r (w + 1) n t) (hcap src)
        ∀ m, ((wiringRecords sz (LinkerWords.diagramWords Dg) (codedExponent m)).card : ZMod q) =
          inner src m

/-- The agreement property of a checker and a processor for the private processor `d`, from
the input length `threshold` on: for every public program with `0 < t` whose fields and
registers fit in `w + 1` bits and whose writer fits (`hfit`), `DiagonalOutput` at a seed gives
some family of words whose signed contraction agrees modulo `q` with the binary column
`BinaryProcessorColumn` at every target, for every word size `bits` that the column's bounds
allow. -/
@[expose] def HasDiagonalAgreement (checker processor d : Desc) (threshold : ℕ) : Prop :=
  ∀ (emit : EventOutput.Family) (addr : AddressFamily) (sel : SelectFamily)
    (cmp : RowAdjacency.Family) (family : PublicControl.Family) (alu : ExactArithmetic.Family)
    {q : ℕ} [Fact q.Prime] {k : Type} [Field k] [Finite k] [CharP k q] [Algebra (ZMod q) k]
    {n sz h a R r w t : ℕ}
    (B : Module.Basis (Fin a) (ZMod q) k) (param : Param (n * 2) sz n ≃ Fin h)
    (g : Param (n * 2) sz n → MvPolynomial (Option (Param (n * 2) sz n)) k) (u : ℕ)
    (p : List (Instruction .exact r)) (regs : Fin r → ℕ) (dst : Fin 23)
    (hfit : WriterFits r (w + 1) n t),
    threshold ≤ n → 0 < t →
    (∀ pc : ℕ, let f := fields p[pc]?
      Fits (w + 1) f.first ∧ Fits (w + 1) f.second ∧ Fits (w + 1) f.third) →
    (∀ i, Fits (w + 1) (regs i)) →
    ∀ {S H : ℕ},
    let L := Fintype.card (Fin R) * (2 * n - 1)
    let J := Index (Param (n * 2) sz n) (Fin a) H
    ∀ seed : J,
      DiagonalOutput emit addr sel cmp family alu B param g u p regs dst hfit
        checker processor d R S L H seed →
      ∃ (A : J → Type) (_ : ∀ i, Fintype (A i)) (word : (i : J) → A i → Fin R → Fin n → Bool),
        ∀ {bits : ℕ} (hH : 2 * H < 2 ^ bits) (ha : a ≤ 2 ^ bits) (hL : L < 2 ^ bits)
          (target : J),
          (signedContraction (word target) : ZMod q) =
            (Nat.card (BinaryProcessorColumn param (Equiv.refl _) bits hH ha hL word
              (fun m => MatrixEntryChoices B u S H (polynomialAmbient (∏ i, g i))
                (ambientExponent m)) seed target) : ZMod q)

/-- **The diagonal verifier agrees with the binary column.** For every private processor `d`,
one fixed checker and processor have the agreement property `HasDiagonalAgreement` from a
threshold on that bounds the checker's description. The proof takes as words of each source
`LinkerWords.diagramWords` of its augmented verifier diagram. -/
theorem exists_diagonal_agreement (d : Desc) :
    ∃ (checker processor : Desc) (threshold : ℕ),
      2 * ((Encoding.delimit (eDesc checker)).length + 1) ≤ threshold ∧
      HasDiagonalAgreement checker processor d threshold := by
  obtain ⟨checker, processor, threshold, -, -, h1, h2, h3, hcount⟩ :=
    exists_verifierDiagram_publicCount d
  refine ⟨checker, processor, threshold, h2, ?_⟩
  intro emit addr sel cmp family alu q _ k _ _ _ _ n sz h a R r w t B param g u p regs dst hfit
    hT ht hfields hregs S H L J seed output
  obtain ⟨advice, inner, hzero, hdecomp, hcap, hinner⟩ := output
  let s : Registers r := ⟨0, regs⟩
  let mem := fun src => Probe.adviceMemory (advice src)
  let diagrams := fun src =>
    verifierDiagram (src := 0) (augmentedExteriorSpec w n t s) (h1.trans hT) (h2.trans hT)
      (h3.trans hT) (augmentedReadOutputIndex r (w + 1) n t)
      (augmentedReadOutputIndex_injective r (w + 1) n t) (hcap src)
  let word := fun src => LinkerWords.diagramWords (diagrams src)
  refine ⟨_, fun _ => inferInstance, word, ?_⟩
  intro bits hH ha hL target
  -- The verifier's multiplicity at the target is the signed contraction of its diagram.
  have hMod : signedContraction (word target) =
      ∑ slots : Fin t → Slot (w + 1), (verifyJobs (w + 1) p t slots s (mem target)).elim 0
        (fun z => (z.accepted n.sqrt).elim 0 (privateWeight n d)) := by
    have hbounded : (s.attach (mem target)).data.Bounded (w + 1) :=
      ⟨hregs, Probe.adviceMemory_fits (advice target)⟩
    rw [show signedContraction (word target) =
        ∑ τ, signedContraction (LinkerWords.word (diagrams target τ)) from Fintype.sum_sigma _,
      hcount emit addr sel cmp family alu w n t p s (advice target) dst hfit hT ht hfields hregs
        (hzero target) 0 R (hcap target),
      sum_verifyJobs (w + 1) p t s (mem target) hbounded]
    congr 2
    funext o
    cases o <;> rfl
  -- The seed contributes its empty job, every other pair a coefficient of its diagram.
  rw [hMod, hdecomp target, privateWeight_nil,
    cast_card_binaryProcessorColumn (R := ZMod q) param (Equiv.refl _) word hH ha hL
      (fun m => MatrixEntryChoices B u S H (polynomialAmbient (∏ i, g i)) (ambientExponent m))
      seed target]
  refine congrArg₂ (· + ·) (by split_ifs <;> simp) (Finset.sum_congr rfl fun pair _ => ?_)
  dsimp only
  rw [← hinner pair.1 (h1.trans hT) (h2.trans hT) (h3.trans hT) (fun j => pair.2.val (param j)),
    coeff_wiringPolynomial, Int.cast_natCast, mul_comm]

end Cslib.Circuits.Arithmetic.ParseTable.NativeLocalJob

end
