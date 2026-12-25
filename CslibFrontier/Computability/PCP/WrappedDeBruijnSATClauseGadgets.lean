/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BinaryAffineTapeCircuit
public import CslibFrontier.Computability.PCP.WrappedDeBruijnSATVerifier
public import CslibFrontier.Logics.Propositional.CNF.Encoding
import CslibFrontier.Computability.Circuit.Boolean.Formula
import CslibFrontier.Computability.Circuit.Frontier.Compiler.PolyTime
import CslibFrontier.Computability.Circuit.Program  -- shake: keep (provides fanInAtMost_iff)
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Foundations.Data.List.Filter
import CslibFrontier.Foundations.Data.List.FixedWidth
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Logics.Propositional.CNF.Gadgets
import CslibFrontier.Logics.Propositional.CNF.PolyTimeWithInput

/-!
# Fixed-tape clauses with shared proof variables

An input wire of a prepared verifier circuit names one bit of the block for its request.
All appearances of the same channel, address and bit use a single variable. Gate wires
are auxiliary variables of a local gadget. Gluing the gadgets tags their gate variables
by tape while preserving every shared reply variable.

## Main results

* `Cslib.PCP.wrappedDeBruijnSATClauseGadget_accepts_iff`: a shared assignment extends
  to the gadget precisely when the corresponding reply function passes this tape.
-/

public section

namespace Cslib.PCP

open BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Frontier
open Cslib.Complexity Cslib.Logic.PL Probability Turing.MultiTapeTM ComputableInPolyTime

/-- One bit in the length mask or data block of an oracle request. -/
structure WrappedDeBruijnProofBit where
  /-- The channel and address of the reply. -/
  request : AffineProximityWordOp Bool Bool × List Bool
  /-- The bit position in the packed block. -/
  index : ℕ
  deriving DecidableEq

/-- A framed request followed by the binary bit position. -/
enc_structure encWrappedDeBruijnProofBit : WrappedDeBruijnProofBit where
  request : BinaryAffinePairedTapePlan.encRequest, index : encNat

private def proofBlock (width : ℕ) (σ : WrappedDeBruijnProofBit → Bool)
    (request : AffineProximityWordOp Bool Bool × List Bool) : List Bool :=
  List.ofFn fun i : Fin (2 * width) => σ ⟨request, i.val⟩

/-- Interpret a shared assignment as one fixed oracle reply function. -/
def wrappedDeBruijnProofReply (width : ℕ) (σ : WrappedDeBruijnProofBit → Bool)
    (request : AffineProximityWordOp Bool Bool × List Bool) : List Bool :=
  BinaryAffinePairedTapePlan.unpackReply width (proofBlock width σ request)

private def proofWireInRequests (requests : List (AffineProximityWordOp Bool Bool × List Bool))
    (width i : ℕ) : WrappedDeBruijnProofBit :=
  let blockWidth := 2 * width
  ⟨requests.getD (i / blockWidth) (.inl (.inl ()), []), i % blockWidth⟩

private abbrev proofWire (plan : BinaryAffinePairedTapePlan) : ℕ → WrappedDeBruijnProofBit :=
  proofWireInRequests plan.requests plan.comparisons.modulusTail.length

-- Two occurrences of a nonempty label address share the same bit within their blocks.
private example :
    let key : AffineProximityWordOp Bool Bool × List Bool := (.inl (.inl ()), [true])
    let requests := [(.inr (.inl ()), []), (.inr (.inr (.inl ())), []), key, key]
    proofWireInRequests requests 2 9 = ⟨key, 1⟩ ∧
      proofWireInRequests requests 2 13 = ⟨key, 1⟩ ∧
      proofWireInRequests requests 2 8 = ⟨key, 0⟩ := by
  decide

private theorem inputBits_eq_blocks (plan : BinaryAffinePairedTapePlan)
    (σ : WrappedDeBruijnProofBit → Bool) :
    (List.ofFn fun i : Fin plan.inputWidth => σ (proofWire plan i.val)) =
      plan.requests.flatMap (proofBlock plan.comparisons.modulusTail.length σ) := by
  let width := plan.comparisons.modulusTail.length
  have hlen (q : AffineProximityWordOp Bool Bool × List Bool) :
      (proofBlock width σ q).length = 2 * width := List.length_ofFn
  refine List.ext_getElem (by
    rw [List.length_ofFn, List.length_flatMap_of_forall_length_eq fun q _ => hlen q,
      plan.inputWidth_eq]) fun i hi hright => ?_
  have hi' : i < plan.requests.length * (2 * width) := by
    simpa only [List.length_ofFn, plan.inputWidth_eq, width] using hi
  have hw : 0 < 2 * width := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hi'
  have hq : i / (2 * width) < plan.requests.length :=
    (Nat.div_lt_iff_lt_mul hw).mpr hi'
  have hb : i % (2 * width) < 2 * width := Nat.mod_lt _ hw
  rw [List.getElem_ofFn]
  have h := Cslib.ForMathlib.List.getElem?_flatMap_of_forall_length_eq
    plan.requests (proofBlock width σ) (fun q _ => hlen q) i
  rw [dite_eq_left hq, List.getElem?_eq_getElem hright,
    List.getElem?_eq_getElem (by rw [hlen]; exact hb), Option.some.injEq] at h
  rw [h]
  let bits := List.ofFn fun j : Fin (2 * width) => σ ⟨plan.requests[i / (2 * width)], j.val⟩
  have hbit : i % (2 * width) < bits.length := List.length_ofFn.symm ▸ hb
  change σ (proofWire plan i) = bits[i % (2 * width)]'hbit
  dsimp only [bits]
  simp only [List.getElem_ofFn, proofWire, proofWireInRequests, width, List.getD_eq_getElem _ _ hq]

/-- Compile one tape circuit to width-three clauses. Input variables share the block name
of their proof request, and each gate keeps its own auxiliary wire number. -/
def wrappedDeBruijnSATClauseGadget (plan : BinaryAffinePairedTapePlan)
    (c : Circuit signature plan.inputWidth 1) : CNF (WrappedDeBruijnProofBit ⊕ ℕ) :=
  (Compiler.toSatCNF c interpretation).relabel fun i =>
    if i < plan.inputWidth then .inl (proofWire plan i) else .inr i

private abbrev encLocalVariable : WrappedDeBruijnProofBit ⊕ ℕ ↪ List Bool :=
  encSum encWrappedDeBruijnProofBit encNat

/-- A shared proof bit or a gate wire tagged by its tape. -/
abbrev encWrappedDeBruijnSATGluedVariable :
    WrappedDeBruijnProofBit ⊕ (List Bool × ℕ) ↪ List Bool :=
  encSum encWrappedDeBruijnProofBit (encProd encBits encNat)

private theorem computableInPolyTime_proofWire :
    ComputableInPolyTime (Function.uncurry proofWire)
      (encProd BinaryAffinePairedTapePlan.enc encNat) encWrappedDeBruijnProofBit := by
  let encPlan := BinaryAffinePairedTapePlan.enc
  have hp := fst encPlan encNat
  have hi := snd encPlan encNat
  have hw := length_bits.comp (BinaryAffineTapeComparisons.enc_modulusTail_polyTime
    (BinaryAffinePairedTapePlan.enc_comparisons_polyTime hp))
  have hw₂ := unary_to_binary.comp (unary_mul' (const 2) hw)
  have h := encWrappedDeBruijnProofBit_mk_polyTime (listGetD_binary
    ((.inl (.inl ()), []) : AffineProximityWordOp Bool Bool × List Bool)
    (BinaryAffinePairedTapePlan.computableInPolyTime_requests.comp hp)
    (binary_div' hi hw₂)) (binary_mod' hi hw₂)
  exact h.of_enc_eq fun _ => by
    simp only [Function.uncurry, proofWire, proofWireInRequests, Function.comp_apply]

private theorem computableInPolyTime_wrappedDeBruijnSATClauseGadget
    (circuits : (φ : CNF ℕ) → (tape : List Bool) →
      Circuit signature (wrappedDeBruijnSATVerifierTapePlan φ tape).inputWidth 1)
    (hcode : ComputableInPolyTime (fun p : CNF ℕ × List Bool => (circuits p.1 p.2).code)
      (encProd encCNF encBits) encCode) :
    ComputableInPolyTime (fun p : CNF ℕ × List Bool =>
      wrappedDeBruijnSATClauseGadget (wrappedDeBruijnSATVerifierTapePlan p.1 p.2)
        (circuits p.1 p.2)) (encProd encCNF encBits) (encCNFOver encLocalVariable) := by
  let input := encProd encCNF encBits
  let w := fun p : CNF ℕ × List Bool => (wrappedDeBruijnSATVerifierTapePlan p.1 p.2).inputWidth
  have hp := computableInPolyTime_wrappedDeBruijnSATVerifierTapePlan
  have hw : ComputableInPolyTime w input encUnary :=
    BinaryAffinePairedTapePlan.computableInPolyTime_inputWidth.comp hp
  have hc : ComputableInPolyTime (fun p => (⟨w p, circuits p.1 p.2⟩ : Σ n, Circuit signature n 1))
      input (Boolean.encCircuit 1) := by
    refine (hw.prod hcode).of_enc_eq ?_
    intro p
    rw [Boolean.encCircuit_apply]
  have hcompile : ComputableInPolyTime
      (fun c : Σ n, Circuit signature n 1 => Compiler.toSatCNF c.2 interpretation)
      (Boolean.encCircuit 1) (encCNFOver encNat) :=
    CircuitCounting.computableInPolyTime_toSatCNF (σ := signature) encOp interpretation
  have hg : ComputableInPolyTime (fun p => Compiler.toSatCNF (circuits p.1 p.2) interpretation)
      input (encCNFOver encNat) := hcompile.comp hc
  have hleft := fst input encNat
  have hright := snd input encNat
  have hbelow := binary_lt' hright (unary_to_binary.comp (hw.comp hleft))
  have hwire : ComputableInPolyTime
      (fun p : (CNF ℕ × List Bool) × ℕ =>
        proofWire (wrappedDeBruijnSATVerifierTapePlan p.1.1 p.1.2) p.2)
      (encProd input encNat) encWrappedDeBruijnProofBit :=
    computableInPolyTime_proofWire.comp ((hp.comp hleft).prod hright)
  apply CNF.computableInPolyTime_relabelWithInput hg
  simpa only [Function.comp_apply, w, decide_eq_true_eq] using
    (ComputableInPolyTime.ite hbelow
      ((sumInl encWrappedDeBruijnProofBit encNat).comp hwire)
      ((sumInr encWrappedDeBruijnProofBit encNat).comp hright))

private theorem eval_input_of_blocks {φ : CNF ℕ} {tape : List Bool}
    (σ : WrappedDeBruijnProofBit → Bool) :
    let plan := wrappedDeBruijnSATVerifierTapePlan φ tape
    plan.evaluate (List.ofFn fun i : Fin plan.inputWidth => σ (proofWire plan i.val)) =
      [wrappedDeBruijnSATVerifierDecision φ tape
        (wrappedDeBruijnProofReply (wrappedDeBruijnSATVerifierReplyWidth φ) σ)] := by
  intro plan
  let w := plan.comparisons.modulusTail.length
  let block := proofBlock w σ
  let read := fun q => ((plan.decodeReplies (plan.requests.flatMap block)).lookup q).getD []
  let reply := wrappedDeBruijnProofReply (wrappedDeBruijnSATVerifierReplyWidth φ) σ
  obtain ⟨hreq, hw⟩ := wrappedDeBruijnSATVerifierTapePlan_requests_and_width φ tape
  change plan.comparisons.modulusTail.length = wrappedDeBruijnSATVerifierReplyWidth φ at hw
  have hagree : ∀ q ∈ wrappedDeBruijnSATVerifierRequests φ tape,
      (read q).take (wrappedDeBruijnSATVerifierReplyWidth φ) =
        (reply q).take (wrappedDeBruijnSATVerifierReplyWidth φ) := by
    intro q hq
    have hlookup := plan.lookup_decodeReplies_blocks block (fun _ _ => List.length_ofFn)
      (q := q) (hreq.symm ▸ hq)
    change (((plan.decodeReplies (plan.requests.flatMap block)).lookup q).getD []).take _ = _
    rw [hlookup, Option.getD_some]
    simp only [block, w, hw, reply, wrappedDeBruijnProofReply]
  rw [inputBits_eq_blocks, BinaryAffinePairedTapePlan.evaluate_eq]
  change [plan.decision read] = _
  rw [← wrappedDeBruijnSATVerifierDecision_eq_plan]
  exact congrArg (fun b : Bool => [b]) (wrappedDeBruijnSATVerifierDecision_congr φ tape hagree)

/-- Fixing a shared proof assignment admits a satisfying extension exactly on the tapes
accepted by the verifier. -/
theorem wrappedDeBruijnSATClauseGadget_accepts_iff (φ : CNF ℕ) (tape : List Bool)
    (c : Circuit signature (wrappedDeBruijnSATVerifierTapePlan φ tape).inputWidth 1)
    (hc : ∀ bits, bits.length = (wrappedDeBruijnSATVerifierTapePlan φ tape).inputWidth →
      evalCircuitOutputs c.code bits = (wrappedDeBruijnSATVerifierTapePlan φ tape).evaluate bits)
    (σ : WrappedDeBruijnProofBit → Bool) :
    (∃ τ : ℕ → Bool, (wrappedDeBruijnSATClauseGadget
      (wrappedDeBruijnSATVerifierTapePlan φ tape) c).eval (Sum.elim σ τ) = true) ↔
      wrappedDeBruijnSATVerifierDecision φ tape
        (wrappedDeBruijnProofReply (wrappedDeBruijnSATVerifierReplyWidth φ) σ) = true := by
  let plan := wrappedDeBruijnSATVerifierTapePlan φ tape
  let x : Fin plan.inputWidth → Bool := fun i => σ (proofWire plan i.val)
  have hout := (hc (List.ofFn x) List.length_ofFn).trans (eval_input_of_blocks σ)
  rw [evalCircuitOutputs_code] at hout
  have hval := congrArg (fun bits : List Bool => bits.getD 0 false) hout
  change (List.ofFn (c.eval interpretation x)).getD (0 : Fin 1).val false = _ at hval
  rw [List.getD_ofFn (c.eval interpretation x) (0 : Fin 1), List.getD_cons_zero] at hval
  constructor
  · rintro ⟨τ, hτ⟩
    rw [wrappedDeBruijnSATClauseGadget, CNF.eval_relabel, Compiler.toSatCNF] at hτ
    have h := Compiler.accepts_of_eval_toCNF c interpretation (fun _ b => b) _ hτ 0
    have hin : (fun i : Fin plan.inputWidth =>
        (Sum.elim σ τ) (if i.val < plan.inputWidth then .inl (proofWire plan i.val)
          else .inr i.val)) = x := by
      funext i
      simp only [i.isLt, ↓reduceIte, Sum.elim_inl, x]
    change c.eval interpretation (fun i => (Sum.elim σ τ)
      (if i.val < plan.inputWidth then .inl (proofWire plan i.val) else .inr i.val)) 0 = true at h
    rw [hin, hval] at h
    exact h
  · intro h
    obtain ⟨τ, hτ, hsat⟩ := Compiler.exists_eval_toCNF_of_accepts c interpretation (fun _ b => b)
      x (fun i => Subsingleton.elim (0 : Fin 1) i ▸ hval.trans h)
    refine ⟨τ, ?_⟩
    rw [wrappedDeBruijnSATClauseGadget, CNF.eval_relabel, Compiler.toSatCNF]
    convert hsat using 2
    funext i
    change (Sum.elim σ τ) (if i < plan.inputWidth then .inl (proofWire plan i) else .inr i) = τ i
    by_cases hi : i < plan.inputWidth
    · simpa only [Function.comp_apply, hi, ↓reduceIte, Sum.elim_inl, x] using (hτ ⟨i, hi⟩).symm
    · simp only [hi, ↓reduceIte, Sum.elim_inr]

/-- All tape gadgets share the proof bits, while their auxiliary variables are tagged by
tape. -/
def wrappedDeBruijnSATGluedCNF (φ : CNF ℕ)
    (circuits : (tape : List Bool) →
      Circuit signature (wrappedDeBruijnSATVerifierTapePlan φ tape).inputWidth 1) :
    CNF (WrappedDeBruijnProofBit ⊕ (List Bool × ℕ)) :=
  CNF.glue (enumList (wrappedDeBruijnSATVerifierTapeLength φ)) fun tape =>
    wrappedDeBruijnSATClauseGadget (wrappedDeBruijnSATVerifierTapePlan φ tape) (circuits tape)

/-- Enumerating and gluing the tape gadgets takes polynomial time when their circuit codes
are supplied by a polynomial-time constructor. -/
theorem computableInPolyTime_wrappedDeBruijnSATGluedCNF
    (circuits : (φ : CNF ℕ) → (tape : List Bool) →
      Circuit signature (wrappedDeBruijnSATVerifierTapePlan φ tape).inputWidth 1)
    (hcode : ComputableInPolyTime (fun p : CNF ℕ × List Bool => (circuits p.1 p.2).code)
      (encProd encCNF encBits) encCode) :
    ComputableInPolyTime (fun φ => wrappedDeBruijnSATGluedCNF φ (circuits φ))
      encCNF (encCNFOver encWrappedDeBruijnSATGluedVariable) := by
  let input := encProd encCNF encBits
  have hg := computableInPolyTime_wrappedDeBruijnSATClauseGadget circuits hcode
  have hrename : ComputableInPolyTime
      (fun p : (CNF ℕ × List Bool) × (WrappedDeBruijnProofBit ⊕ ℕ) =>
        Sum.map id (fun i => (p.1.2, i)) p.2)
      (encProd input encLocalVariable) encWrappedDeBruijnSATGluedVariable := by
    apply sumElimWithInput (snd input encLocalVariable)
    · exact (sumInl encWrappedDeBruijnProofBit (encProd encBits encNat)).comp (snd _ _)
    · exact (sumInr encWrappedDeBruijnProofBit (encProd encBits encNat)).comp
        (((snd encCNF encBits).comp ((fst input encLocalVariable).comp (fst _ _))).prod
          (snd _ _))
  exact flatMapWith (CNF.computableInPolyTime_relabelWithInput
    (f := fun p => Sum.map id (fun i => (p.2, i))) hg hrename) id'
    computableInPolyTime_wrappedDeBruijnSATVerifierTapes

private theorem exists_proofAssignment_for_replies (width : ℕ)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    ∃ σ : WrappedDeBruijnProofBit → Bool, ∀ q,
      wrappedDeBruijnProofReply width σ q = (reply q).take width := by
  let σ := fun i : WrappedDeBruijnProofBit =>
    (BinaryAffinePairedTapePlan.packReply width (reply i.request)).getD i.index false
  refine ⟨σ, fun q => ?_⟩
  have hblock : proofBlock width σ q = BinaryAffinePairedTapePlan.packReply width (reply q) := by
    apply List.ext_getElem
    · rw [proofBlock, List.length_ofFn, BinaryAffinePairedTapePlan.length_packReply]
    · intro i _ hi
      simp only [proofBlock, List.getElem_ofFn, σ, List.getD_eq_getElem _ _ hi]
  rw [wrappedDeBruijnProofReply, hblock, BinaryAffinePairedTapePlan.unpackReply_packReply]

/-- Satisfiable source formulas give a shared assignment that satisfies all tape gadgets. -/
theorem satisfiable_wrappedDeBruijnSATGluedCNF (φ : CNF ℕ)
    (circuits : (tape : List Bool) →
      Circuit signature (wrappedDeBruijnSATVerifierTapePlan φ tape).inputWidth 1)
    (hcircuits : ∀ tape bits,
      bits.length = (wrappedDeBruijnSATVerifierTapePlan φ tape).inputWidth →
        evalCircuitOutputs (circuits tape).code bits =
          (wrappedDeBruijnSATVerifierTapePlan φ tape).evaluate bits)
    (hφ : φ ∈ SAT) : (wrappedDeBruijnSATGluedCNF φ circuits).Satisfiable := by
  obtain ⟨reply, hreply⟩ := (wrappedDeBruijnSATVerifier_correct φ).1 hφ
  obtain ⟨σ, hσ⟩ := exists_proofAssignment_for_replies
    (wrappedDeBruijnSATVerifierReplyWidth φ) reply
  apply (CNF.satisfiable_glue_iff _ _).2
  refine ⟨σ, fun tape htape => ?_⟩
  apply (wrappedDeBruijnSATClauseGadget_accepts_iff φ tape _ (hcircuits tape) σ).2
  have hrun := wrappedDeBruijnSATVerifierDecision_congr φ tape
    (left := wrappedDeBruijnProofReply (wrappedDeBruijnSATVerifierReplyWidth φ) σ)
    (right := reply) (fun q _ => by rw [hσ, List.take_take, min_self])
  rw [eval_run_wrappedDeBruijnSATVerifier_eq_map] at hreply
  have hs := (PMF.mem_support_map_iff (fun t => wrappedDeBruijnSATVerifierDecision φ t reply)
    (uniformList (wrappedDeBruijnSATVerifierTapeLength φ))
    (wrappedDeBruijnSATVerifierDecision φ tape reply)).mpr ⟨tape,
    mem_support_uniformList_iff.mpr (length_of_mem_enumList htape), rfl⟩
  rw [hreply] at hs
  have hv : wrappedDeBruijnSATVerifierDecision φ tape reply = true := by
    simpa only [PMF.support_pure, Set.mem_singleton_iff] using hs
  exact hrun.trans hv

/-- Every rejected tape contributes at least one false clause for any choice of the
site-specific auxiliary bits. -/
theorem countRejected_le_countUnsat_wrappedDeBruijnSATGluedCNF (φ : CNF ℕ)
    (circuits : (tape : List Bool) →
      Circuit signature (wrappedDeBruijnSATVerifierTapePlan φ tape).inputWidth 1)
    (hcircuits : ∀ tape bits,
      bits.length = (wrappedDeBruijnSATVerifierTapePlan φ tape).inputWidth →
        evalCircuitOutputs (circuits tape).code bits =
          (wrappedDeBruijnSATVerifierTapePlan φ tape).evaluate bits)
    (σ : WrappedDeBruijnProofBit ⊕ (List Bool × ℕ) → Bool) :
    ((enumList (wrappedDeBruijnSATVerifierTapeLength φ)).countP fun tape =>
      wrappedDeBruijnSATVerifierDecision φ tape
        (wrappedDeBruijnProofReply (wrappedDeBruijnSATVerifierReplyWidth φ) (σ ∘ Sum.inl)) ==
        false) ≤ (wrappedDeBruijnSATGluedCNF φ circuits).countUnsat σ := by
  let rejects := fun tape => wrappedDeBruijnSATVerifierDecision φ tape
    (wrappedDeBruijnProofReply (wrappedDeBruijnSATVerifierReplyWidth φ) (σ ∘ Sum.inl)) == false
  let localCount := fun tape =>
    CNF.countUnsat (Sum.elim (σ ∘ Sum.inl) (fun i => σ (.inr (tape, i))))
      (wrappedDeBruijnSATClauseGadget (wrappedDeBruijnSATVerifierTapePlan φ tape) (circuits tape))
  have hoff (tape : List Bool) (h : rejects tape = true) : 1 ≤ localCount tape := by
    have hbad := beq_iff_eq.mp h
    by_contra! hlt
    have hzero : localCount tape = 0 := by omega
    have hsat := CNF.countUnsat_eq_zero_iff.mp hzero
    have hv := (wrappedDeBruijnSATClauseGadget_accepts_iff φ tape _ (hcircuits tape)
      (σ ∘ Sum.inl)).mp ⟨_, hsat⟩
    rw [hbad] at hv
    contradiction
  rw [wrappedDeBruijnSATGluedCNF, CNF.countUnsat_glue]
  change (enumList (wrappedDeBruijnSATVerifierTapeLength φ)).countP rejects ≤
    ((enumList (wrappedDeBruijnSATVerifierTapeLength φ)).map localCount).sum
  exact List.countP_le_sum_map fun tape _ => hoff tape

/-- Every clause in the glued formula has width at most three. -/
theorem length_le_three_of_mem_wrappedDeBruijnSATGluedCNF {φ : CNF ℕ}
    {circuits : (tape : List Bool) →
      Circuit signature (wrappedDeBruijnSATVerifierTapePlan φ tape).inputWidth 1}
    {clause : Clause (WrappedDeBruijnProofBit ⊕ (List Bool × ℕ))}
    (hc : clause ∈ wrappedDeBruijnSATGluedCNF φ circuits) : clause.length ≤ 3 := by
  simp only [wrappedDeBruijnSATGluedCNF, CNF.glue, List.mem_flatMap] at hc
  obtain ⟨tape, _, hc⟩ := hc
  simp only [wrappedDeBruijnSATClauseGadget, CNF.relabel, List.mem_map] at hc
  obtain ⟨_, ⟨c, hc, rfl⟩, rfl⟩ := hc
  rw [Clause.length_relabel, Clause.length_relabel]
  exact Compiler.length_le_of_mem_toCNF interpretation (fun _ b => b)
    (Program.fanInAtMost_iff.mpr fun j => Boolean.arity_le_two _) hc

/-- The glued formula uses at most eight clauses per gate and output, counted across all
tapes. -/
theorem length_wrappedDeBruijnSATGluedCNF_le (φ : CNF ℕ)
    (circuits : (tape : List Bool) →
      Circuit signature (wrappedDeBruijnSATVerifierTapePlan φ tape).inputWidth 1)
    (M : ℕ)
    (h : ∀ tape ∈ enumList (wrappedDeBruijnSATVerifierTapeLength φ), (circuits tape).size ≤ M) :
    (wrappedDeBruijnSATGluedCNF φ circuits).length ≤
      2 ^ wrappedDeBruijnSATVerifierTapeLength φ * (8 * (M + 1)) := by
  rw [wrappedDeBruijnSATGluedCNF, CNF.length_glue]
  let tapes := enumList (wrappedDeBruijnSATVerifierTapeLength φ)
  have hlocal (tape : List Bool) (ht : tape ∈ tapes) :
      (wrappedDeBruijnSATClauseGadget (wrappedDeBruijnSATVerifierTapePlan φ tape)
        (circuits tape)).length ≤ 8 * (M + 1) := by
    rw [wrappedDeBruijnSATClauseGadget, CNF.relabel, List.length_map, Compiler.toSatCNF]
    exact (Compiler.length_toCNF_le_size interpretation (fun _ b => b)
      (c := circuits tape) (Program.fanInAtMost_iff.mpr fun j => Boolean.arity_le_two _)).trans
      (Nat.mul_le_mul_left 8 (Nat.add_le_add_right (h tape ht) 1))
  have hsum := List.sum_le_sum hlocal
  simpa only [List.map_const', List.sum_replicate, smul_eq_mul, tapes, length_enumList] using hsum

end Cslib.PCP
