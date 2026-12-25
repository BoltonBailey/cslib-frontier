/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.AffineWordComparison
public import CslibFrontier.Computability.PCP.BinaryEvaluationRuntime
import CslibFrontier.Languages.Probabilistic.QueryCount.BitString
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# A shared-tape binary affine verifier

One sampled tape supplies prefixes to the labeling check, the quotient check, and the
field point decoder. The product and affine comparisons query the same comparison channel
at that point. Each phase runs only when the preceding phase accepts.

## Main definitions

* `Cslib.PCP.binaryAffineCheckOnTape`: run the shared affine checks with a supplied tape.
* `Cslib.PCP.BinaryAffineVerifierInput.decision`: combine the subcheck and comparison
  decisions using fixed replies.

## Main results

* `Cslib.PCP.isOraclePPTOn_binaryAffineRandomCheck`: strict oracle time for the shared-tape
  composition given certificates for the two supplied checks and input preparation.
* `Cslib.PCP.run_binaryAffineRandomCheck`: for fixed replies, both comparisons have their
  decoded field semantics.
* `Cslib.PCP.binaryAffineRandomCheck_eq_sample`: sampling a shared tape followed by the
  supplied-tape verifier gives the randomized program.
-/

public section

namespace Cslib.PCP

open BinaryField Probability Turing.MultiTapeTM ComputableInPolyTime

/-- Explicit field and constraint data and the three tape prefix lengths. -/
structure BinaryAffineVerifierInput where
  /-- The modulus coefficients below its leading one, in increasing degree order. -/
  modulusTail : List Bool
  /-- The vanishing points as coefficient words in the same power basis. -/
  roots : List (List Bool)
  /-- The affine queries in variable order. -/
  slots : List AffineLabelSlot
  /-- Terms of the polynomial on the replies followed by the evaluation point. -/
  terms : List PolynomialTerm
  /-- Length of the prefix supplied to the labeling verifier. -/
  labelingWidth : ℕ
  /-- Length of the prefix supplied to the quotient verifier. -/
  quotientWidth : ℕ
  /-- Length of the prefix interpreted as a field point. -/
  pointWidth : ℕ

/-- Data for testing the two affine comparisons after fixing the tape. -/
structure BinaryAffineTapeComparisons where
  /-- The modulus below its leading one. -/
  modulusTail : List Bool
  /-- The word queried on the comparison and quotient channels. -/
  point : List Bool
  /-- The addresses queried on the label channel, in order. -/
  labels : List (List Bool)
  /-- The terms evaluated on the label replies and point. -/
  terms : List PolynomialTerm
  /-- The value of the vanishing polynomial at the point. -/
  rootFactor : List Bool

namespace BinaryAffineTapeComparisons

/-- The framed modulus, point, label address list and term list, followed by the raw factor. -/
enc_structure enc : BinaryAffineTapeComparisons where
  modulusTail : encBits, point : encBits, labels : (encList encBits),
  terms : (encList PolynomialTerm.enc), rootFactor : encBits

/-- The two point requests and the ordered labeling requests in the prepared comparisons. -/
def requests {Op : Type} (p : BinaryAffineTapeComparisons)
    (labelChannel comparisonChannel quotientChannel : Op) : List (Op × List Bool) :=
  (comparisonChannel, p.point) :: (quotientChannel, p.point) ::
    p.labels.map fun addr => (labelChannel, addr)

/-- Reading the prepared comparison requests takes polynomial time. -/
theorem computableInPolyTime_requests {Op : Type} (encOp : Op ↪ List Bool)
    (labelChannel comparisonChannel quotientChannel : Op) :
    ComputableInPolyTime
      (fun p : BinaryAffineTapeComparisons =>
        p.requests labelChannel comparisonChannel quotientChannel)
      enc (encList (encProd encOp encBits)) := by
  have hpoint := enc_point_polyTime id'
  exact ((const comparisonChannel).prod hpoint).cons'
    (((const quotientChannel).prod hpoint).cons'
      ((map ((const labelChannel).prod id')).comp (enc_labels_polyTime id')))

/-- Test the fixed-tape product and consistency comparisons on the supplied replies. -/
def decision {Op : Type} (p : BinaryAffineTapeComparisons)
    (labelChannel comparisonChannel quotientChannel : Op)
    (reply : Op × List Bool → List Bool) : Bool :=
  let word := reply (comparisonChannel, p.point)
  let width := p.modulusTail.length
  let table := powerMulTable (p.modulusTail ++ [true])
  let comparison : AffineWordComparison := ⟨p.modulusTail, table, [], p.terms, p.point⟩
  BinaryEvaluationInput.productDecisionWithFactor p.modulusTail p.rootFactor (word.take width)
      ((reply (quotientChannel, p.point)).take width) &&
    comparison.agrees (p.labels.map fun addr => (reply (labelChannel, addr)).take width)
      (word.take table.length)

/-- The prepared comparisons run in time polynomial in the framed plan and the encoded
inputs to a polynomial-time reply function. -/
theorem computableInPolyTime_decision {I Op : Type} {input : I ↪ List Bool}
    {encOp : Op ↪ List Bool} (labelChannel comparisonChannel quotientChannel : Op)
    {p : I → BinaryAffineTapeComparisons} {reply : I → Op × List Bool → List Bool}
    (hp : ComputableInPolyTime p input enc)
    (hreply : ComputableInPolyTime (fun t => reply t.1 t.2)
      (encProd input (encProd encOp encBits)) encBits) :
    ComputableInPolyTime (fun x => (p x).decision labelChannel comparisonChannel
      quotientChannel (reply x)) input encBool := by
  have htail := enc_modulusTail_polyTime hp
  have hwidth := length_bits.comp htail
  have hpoint := enc_point_polyTime hp
  have hread (op : Op) : ComputableInPolyTime (fun x => reply x (op, (p x).point))
      input encBits :=
    hreply.comp (id'.prod ((const op).prod hpoint))
  have hlabels : ComputableInPolyTime
      (fun x => (p x).labels.map fun addr =>
        (reply x (labelChannel, addr)).take (p x).modulusTail.length)
      input (encList encBits) :=
    mapWith (bitsTakeWithInput
      (hreply.comp ((fst input encBits).prod ((const labelChannel).prod (snd input encBits))))
      (hwidth.comp (fst input encBits))) id' (enc_labels_polyTime hp)
  have := hread comparisonChannel
  have := hread quotientChannel
  have := enc_rootFactor_polyTime hp
  have htable := computableInPolyTime_powerMulTable.comp (bitsAppend htail (const [true]))
  have heval := computableInPolyTime_evalPolynomialWords htable (enc_terms_polyTime hp)
    (listAppend' hlabels (hpoint.cons' (const [])))
  simp only [decision, AffineWordComparison.agrees_eq]
  realize_ppt

end BinaryAffineTapeComparisons

namespace BinaryAffineVerifierInput

/-- Delimit the modulus tail, the root words, slots, terms, labeling width, and quotient width
in that order, then append the point width. Each list delimits its elements and each width
is unary. -/
enc_structure enc : BinaryAffineVerifierInput where
  modulusTail : encBits, roots : (encList encBits), slots : (encList AffineLabelSlot.enc),
  terms : (encList PolynomialTerm.enc), labelingWidth : encUnary, quotientWidth : encUnary,
  pointWidth : encUnary

private def evaluationInput (p : BinaryAffineVerifierInput) (tape : List Bool) :
    BinaryEvaluationInput :=
  ⟨p.modulusTail, p.pointWidth, p.roots, tape⟩

private def comparisonInput (p : BinaryAffineVerifierInput) (tape : List Bool) :
    AffineWordComparison :=
  ⟨p.modulusTail, powerMulTable (p.modulusTail ++ [true]), p.slots, p.terms,
    (p.evaluationInput tape).address⟩

/-- Specialize the affine query addresses and the vanishing polynomial to one tape. -/
def tapeComparisons (p : BinaryAffineVerifierInput) (tape : List Bool) :
    BinaryAffineTapeComparisons :=
  let evalInput := p.evaluationInput tape
  ⟨p.modulusTail, evalInput.address,
    p.slots.map (·.address p.modulusTail evalInput.address), p.terms, evalInput.rootFactor⟩

/-- The comparison plan keeps the input's modulus and prepared term list. -/
theorem tapeComparisons_field_and_terms (p : BinaryAffineVerifierInput) (tape : List Bool) :
    (p.tapeComparisons tape).modulusTail = p.modulusTail ∧
      (p.tapeComparisons tape).terms = p.terms := by
  rw [tapeComparisons]
  exact ⟨rfl, rfl⟩

/-- The prepared comparisons charge for the field width, the label addresses and the
term list. The number of roots does not enter this size. -/
theorem length_enc_tapeComparisons (p : BinaryAffineVerifierInput) (tape : List Bool) :
    (BinaryAffineTapeComparisons.enc (p.tapeComparisons tape)).length =
      5 * p.modulusTail.length + 4 +
        2 * (p.slots.length * (2 * p.modulusTail.length + 1)) +
        2 * (encList PolynomialTerm.enc p.terms).length := by
  have hlabels : (encList encBits (p.slots.map
      (·.address p.modulusTail (p.evaluationInput tape).address))).length =
      p.slots.length * (2 * p.modulusTail.length + 1) := by
    rw [length_encList_of_forall encBits _ (k := p.modulusTail.length), List.length_map]
    intro addr ha
    obtain ⟨slot, _, rfl⟩ := List.mem_map.mp ha
    exact AffineLabelSlot.length_address slot _ _
  simp only [tapeComparisons, BinaryAffineTapeComparisons.enc_apply,
    BinaryAffineTapeComparisons.encFields, length_encProd, encBits_apply,
    BinaryEvaluationInput.length_address, BinaryEvaluationInput.length_rootFactor, hlabels]
  simp only [evaluationInput]
  omega

/-- Preparing the comparison data takes polynomial time in the encoded affine input and tape. -/
theorem computableInPolyTime_tapeComparisons {I : Type} {input : I ↪ List Bool}
    {p : I → BinaryAffineVerifierInput} {tape : I → List Bool}
    (hp : ComputableInPolyTime p input enc) (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun x => (p x).tapeComparisons (tape x)) input
      BinaryAffineTapeComparisons.enc := by
  have htail := enc_modulusTail_polyTime hp
  have heval : ComputableInPolyTime (fun x => (p x).evaluationInput (tape x))
      input BinaryEvaluationInput.enc :=
    BinaryEvaluationInput.enc_mk_polyTime htail (enc_pointWidth_polyTime hp)
      (enc_roots_polyTime hp) htape
  have hpoint := BinaryEvaluationInput.computableInPolyTime_address.comp heval
  have hlabels := mapWith (AffineLabelSlot.computableInPolyTime_address
    (snd input AffineLabelSlot.enc) (htail.comp (fst input AffineLabelSlot.enc))
    (hpoint.comp (fst input AffineLabelSlot.enc))) id' (enc_slots_polyTime hp)
  exact BinaryAffineTapeComparisons.enc_mk_polyTime htail hpoint hlabels
    (enc_terms_polyTime hp) (BinaryEvaluationInput.computableInPolyTime_rootFactor.comp heval)

/-- The comparison and quotient addresses at the tape's field point, followed by the
label addresses in slot order. Both comparisons share the comparison address. -/
def comparisonRequests {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool) :
    List (Op × List Bool) :=
  let point := (p.evaluationInput tape).address
  (comparisonChannel, point) :: (quotientChannel, point) ::
    p.slots.map (fun slot => (labelChannel, slot.address p.modulusTail point))

/-- Precomputation preserves the ordered list of comparison requests. -/
theorem tapeComparisons_requests {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool) :
    (p.tapeComparisons tape).requests labelChannel comparisonChannel quotientChannel =
      p.comparisonRequests labelChannel comparisonChannel quotientChannel tape := by
  simp only [tapeComparisons, BinaryAffineTapeComparisons.requests, comparisonRequests,
    List.map_map, Function.comp_def]

/-- The ordered requests are independent of the constraint terms. -/
theorem comparisonRequests_set_terms {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool)
    (terms : List PolynomialTerm) :
    ({p with terms := terms} : BinaryAffineVerifierInput).comparisonRequests
        labelChannel comparisonChannel quotientChannel tape =
      p.comparisonRequests labelChannel comparisonChannel quotientChannel tape := by
  simp only [comparisonRequests, evaluationInput]

/-- The comparison list contains two point reads and one entry for each label slot. -/
theorem length_comparisonRequests {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool) :
    (p.comparisonRequests labelChannel comparisonChannel quotientChannel tape).length =
      p.slots.length + 2 := by
  simp only [comparisonRequests, List.length_cons, List.length_map]

/-- Evaluate the affine and vanishing comparisons using fixed replies, gated by the supplied
labeling and quotient verdicts. -/
def decision {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool)
    (acceptsLabeling acceptsQuotient : Bool) (reply : Op × List Bool → List Bool) : Bool :=
  let evalInput := p.evaluationInput tape
  let comparison := p.comparisonInput tape
  let word := reply (comparisonChannel, evalInput.address)
  acceptsLabeling && acceptsQuotient &&
    evalInput.productDecision (word.take evalInput.modulusTail.length)
      ((reply (quotientChannel, evalInput.address)).take evalInput.modulusTail.length) &&
    comparison.agrees
      (comparison.slots.map fun slot =>
        (reply (labelChannel, slot.address comparison.modulusTail comparison.point)).take
          comparison.modulusTail.length)
      (word.take comparison.table.length)

/-- Replacing the constraint terms preserves the decision if the new terms agree on every
label tuple at the selected field point. -/
theorem decision_congr_terms {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool)
    (acceptsLabeling acceptsQuotient : Bool) (reply : Op × List Bool → List Bool)
    (terms : List PolynomialTerm)
    (hterms : ∀ labels : List (List Bool), labels.length = p.slots.length →
      let table := powerMulTable (p.modulusTail ++ [true])
      let values := labels ++ [(⟨p.modulusTail, p.pointWidth, p.roots, tape⟩ :
        BinaryEvaluationInput).address]
      evalPolynomialWords table terms values = evalPolynomialWords table p.terms values) :
    ({p with terms := terms} : BinaryAffineVerifierInput).decision labelChannel comparisonChannel
      quotientChannel tape acceptsLabeling acceptsQuotient reply =
      p.decision labelChannel comparisonChannel quotientChannel tape
        acceptsLabeling acceptsQuotient reply := by
  simp only [decision, comparisonInput, evaluationInput, AffineWordComparison.agrees_eq]
  rw [hterms _ (List.length_map _)]

/-- The two precomputed comparisons and the two supplied subcheck verdicts give the
original fixed-tape decision. -/
theorem decision_eq_tapeComparisons {Op : Type} (p : BinaryAffineVerifierInput)
    (labelChannel comparisonChannel quotientChannel : Op) (tape : List Bool)
    (acceptsLabeling acceptsQuotient : Bool) (reply : Op × List Bool → List Bool) :
    p.decision labelChannel comparisonChannel quotientChannel tape
      acceptsLabeling acceptsQuotient reply =
      (acceptsLabeling && acceptsQuotient &&
        (p.tapeComparisons tape).decision labelChannel comparisonChannel quotientChannel
          reply) := by
  simp only [decision, tapeComparisons, BinaryAffineTapeComparisons.decision, comparisonInput,
    evaluationInput, BinaryEvaluationInput.productDecision_eq_rootFactor,
    AffineWordComparison.agrees_eq, List.map_map, Function.comp_def, Bool.and_assoc]

end BinaryAffineVerifierInput

section

variable {Op α : Type} (labelChannel comparisonChannel quotientChannel : Op)
  (prepare : α → BinaryAffineVerifierInput)
  (checkLabeling checkQuotient : α × List Bool → FunctionOracleComp Op Bool)

/-- Run the affine checks on a supplied tape, using the same prefixes as the randomized
verifier. The labeling and quotient callbacks receive their prefixes without further sampling
by the affine checker. -/
def binaryAffineCheckOnTape (a : α) (tape : List Bool) : FunctionOracleComp Op Bool := do
  let p := prepare a
  if ← checkLabeling (a, tape.take p.labelingWidth) then
    if ← (p.evaluationInput tape).checkVanishing comparisonChannel quotientChannel
        (checkQuotient (a, tape.take p.quotientWidth)) then
      (p.comparisonInput tape).check labelChannel comparisonChannel
    else
      return false
  else
    return false

/-- If the two supplied checks return fixed verdicts, the full affine check returns the
Boolean decision computed from those verdicts and the fixed replies. -/
theorem run_binaryAffineCheckOnTape_eq_pure (a : α) (tape : List Bool)
    (reply : Op × List Bool → List Bool) (acceptsLabeling acceptsQuotient : Bool)
    (hlabel : (checkLabeling (a, tape.take (prepare a).labelingWidth)).run
      (fun q => pure (reply q)) = pure acceptsLabeling)
    (hquotient : (checkQuotient (a, tape.take (prepare a).quotientWidth)).run
      (fun q => pure (reply q)) = pure acceptsQuotient) :
    (binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel prepare
      checkLabeling checkQuotient a tape).run (fun q => pure (reply q)) =
      pure ((prepare a).decision labelChannel comparisonChannel quotientChannel tape
        acceptsLabeling acceptsQuotient reply) := by
  simp only [binaryAffineCheckOnTape, ProbOracleComp.run_bind, hlabel, pure_bind]
  cases acceptsLabeling
  · rfl
  · have hvanishing :=
      ((prepare a).evaluationInput tape).run_checkVanishing_eq_pure comparisonChannel
        quotientChannel (checkQuotient (a, tape.take (prepare a).quotientWidth)) reply
        acceptsQuotient hquotient
    simp only [ite_true, ProbOracleComp.run_bind, hvanishing, pure_bind]
    cases acceptsQuotient
    · rfl
    · simp only [Bool.true_and, BinaryAffineVerifierInput.decision]
      split
      · rename_i h
        rw [h, Bool.true_and]
        exact ((prepare a).comparisonInput tape).run_check_eq_pure labelChannel
          comparisonChannel reply
      · rename_i h
        simp only [Bool.eq_false_iff.mpr h, Bool.false_and, ProbOracleComp.run_pure]

/-- On a fixed tape the checker uses the supplied subcheck addresses and the comparison
requests computed from that same tape. -/
theorem queriesSatisfy_binaryAffineCheckOnTape (a : α) (tape : List Bool)
    {allowed : Op × List Bool → Prop}
    (hlabel : (checkLabeling (a, tape.take (prepare a).labelingWidth)).QueriesSatisfy allowed)
    (hquotient : (checkQuotient (a, tape.take (prepare a).quotientWidth)).QueriesSatisfy allowed)
    (hcomparison : ∀ q ∈ (prepare a).comparisonRequests labelChannel comparisonChannel
      quotientChannel tape, allowed q) :
    (binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel prepare
      checkLabeling checkQuotient a tape).QueriesSatisfy allowed := by
  let p := prepare a
  dsimp only [binaryAffineCheckOnTape]
  refine hlabel.bind fun acceptsLabeling => ?_
  cases acceptsLabeling
  · exact OracleComp.QueriesSatisfy.pure _
  · have hword : allowed (comparisonChannel, (p.evaluationInput tape).address) :=
      hcomparison _ List.mem_cons_self
    have hpoint : allowed (quotientChannel, (p.evaluationInput tape).address) :=
      hcomparison _ (List.mem_cons_of_mem _ List.mem_cons_self)
    refine ((p.evaluationInput tape).queriesSatisfy_checkVanishing comparisonChannel
      quotientChannel hquotient hword hpoint).bind fun acceptsVanishing => ?_
    cases acceptsVanishing
    · exact OracleComp.QueriesSatisfy.pure _
    · exact (p.comparisonInput tape).queriesSatisfy_check labelChannel comparisonChannel
        (fun slot hs => hcomparison _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_map_of_mem hs)))) hword

/-- The fixed-tape affine checks preserve the verdict under reply truncation at the modulus
width, provided both supplied subchecks also preserve it on their tape prefixes. -/
theorem run_binaryAffineCheckOnTape_take (a : α) (tape : List Bool)
    (reply : Op × List Bool → List Bool)
    (hlabel : let c := checkLabeling (a, tape.take (prepare a).labelingWidth)
      c.run (fun q => pure ((reply q).take (prepare a).modulusTail.length)) =
        c.run (fun q => pure (reply q)))
    (hquotient : let c := checkQuotient (a, tape.take (prepare a).quotientWidth)
      c.run (fun q => pure ((reply q).take (prepare a).modulusTail.length)) =
        c.run (fun q => pure (reply q))) :
    (binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel prepare
      checkLabeling checkQuotient a tape).run
      (fun q => pure ((reply q).take (prepare a).modulusTail.length)) =
    (binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel prepare
      checkLabeling checkQuotient a tape).run (fun q => pure (reply q)) := by
  simp only [binaryAffineCheckOnTape, ProbOracleComp.run_bind, hlabel]
  congr 1
  funext acceptsLabeling
  cases acceptsLabeling
  · rfl
  · have hvanishing :=
      ((prepare a).evaluationInput tape).run_checkVanishing_take comparisonChannel quotientChannel
        (checkQuotient (a, tape.take (prepare a).quotientWidth)) reply hquotient
    simp only [ite_true, ProbOracleComp.run_bind]
    refine congrArg₂ (· >>= ·) hvanishing ?_
    funext acceptsVanishing
    cases acceptsVanishing
    · rfl
    · exact ((prepare a).comparisonInput tape).run_check_take labelChannel comparisonChannel
        (by simp [BinaryAffineVerifierInput.comparisonInput, powerMulTable]) reply

/-- Sample a fair-bit tape of the longest of the three prefix lengths, then run the labeling,
vanishing and affine comparison phases. The supplied labeling and quotient callbacks receive
their respective prefixes. -/
noncomputable def binaryAffineRandomCheck (a : α) : FunctionOracleComp Op Bool := do
  let p := prepare a
  let tape ← ProbOracleComp.sample
    (BitString.sampleList (max p.labelingWidth (max p.quotientWidth p.pointWidth)))
  binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel prepare
    checkLabeling checkQuotient a tape

/-- The shared-tape verifier samples one uniform bit list before running the supplied-tape
checks. This equality holds as an oracle program, including its query order. -/
theorem binaryAffineRandomCheck_eq_sample (a : α) :
    binaryAffineRandomCheck labelChannel comparisonChannel quotientChannel prepare
      checkLabeling checkQuotient a = (do
        let p := prepare a
        let tape ← ProbOracleComp.sample
          (BitString.sampleList (max p.labelingWidth (max p.quotientWidth p.pointWidth)))
        binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel prepare
          checkLabeling checkQuotient a tape) := by
  unfold binaryAffineRandomCheck
  rfl

/-- Equal affine data and equal subchecks at the supplied arguments give the same verifier
program, even when the instance families have different index types. -/
theorem binaryAffineRandomCheck_congr {β : Type}
    (prepare' : β → BinaryAffineVerifierInput)
    (checkLabeling' checkQuotient' : β × List Bool → FunctionOracleComp Op Bool)
    {a : α} {b : β} (hprepare : prepare a = prepare' b)
    (hlabeling : ∀ tape, checkLabeling (a, tape) = checkLabeling' (b, tape))
    (hquotient : ∀ tape, checkQuotient (a, tape) = checkQuotient' (b, tape)) :
    binaryAffineRandomCheck labelChannel comparisonChannel quotientChannel prepare
        checkLabeling checkQuotient a =
      binaryAffineRandomCheck labelChannel comparisonChannel quotientChannel prepare'
        checkLabeling' checkQuotient' b := by
  simp only [binaryAffineRandomCheck, binaryAffineCheckOnTape, hprepare, hlabeling, hquotient]

/-- The verifier charges for one shared tape and for both subchecks, the ordered labels, and
three comparison and quotient queries. Each external query pays the same word price. -/
theorem isCostBounded_binaryAffineRandomCheck (a : α) (coinCost : ℕ → ℕ)
    (queryCost qLabel qQuotient : ℕ)
    (hlabel : ∀ tape, OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (checkLabeling (a, tape)) (qLabel * queryCost))
    (hquotient : ∀ tape, OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (checkQuotient (a, tape)) (qQuotient * queryCost)) :
    let p := prepare a
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (binaryAffineRandomCheck labelChannel comparisonChannel quotientChannel prepare
        checkLabeling checkQuotient a)
      (max p.labelingWidth (max p.quotientWidth p.pointWidth) * coinCost 1 +
        (qLabel + qQuotient + p.slots.length + 3) * queryCost) := by
  intro p
  dsimp only [binaryAffineRandomCheck]
  rw [ProbOracleComp.sample_eq_liftLeft]
  refine ((BitString.isCostBounded_sampleList coinCost _).liftLeft
    (fun _ => le_rfl)).bind fun tape => ?_
  have htail : OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (binaryAffineCheckOnTape labelChannel comparisonChannel quotientChannel prepare
        checkLabeling checkQuotient a tape)
      (qLabel * queryCost + (qQuotient * queryCost + 2 * queryCost +
        (p.slots.length + 1) * queryCost)) := by
    dsimp only [binaryAffineCheckOnTape]
    refine (hlabel (tape.take p.labelingWidth)).bind fun acceptsLabeling => ?_
    cases acceptsLabeling
    · exact .pure _ _
    · refine ((p.evaluationInput tape).isCostBounded_checkVanishing coinCost queryCost
        comparisonChannel quotientChannel (hquotient (tape.take p.quotientWidth))).bind
          fun acceptsVanishing => ?_
      cases acceptsVanishing
      · exact .pure _ _
      · exact (p.comparisonInput tape).isCostBounded_check coinCost queryCost labelChannel
          comparisonChannel
  exact htail.mono (by
    simp only [Nat.add_mul, Nat.one_mul]
    omega)

private theorem fieldOfBits_getD_labels {F : Type*} [AddCommMonoid F] [Module (ZMod 2) F]
    {n : ℕ} (B : Module.Basis (Fin n) (ZMod 2) F)
    (slots : List AffineLabelSlot) (label : AffineLabelSlot → List Bool)
    (address : List Bool) (i : ℕ) :
    fieldOfBits B (((slots.map fun slot => (label slot).take n) ++ [address]).getD i []) =
      ((slots.map fun slot => fieldOfBits B (label slot)) ++
        [fieldOfBits B address]).getD i 0 := by
  rw [← List.getD_map _ [] (fieldOfBits B)]
  simp only [List.map_append, List.map_map, List.map_singleton, Function.comp_def,
    fieldOfBits_take, fieldOfBits_nil]

/-- On fixed raw replies the shared-tape program runs the supplied subchecks and tests the
decoded vanishing and affine equations at the same field point. The affine variables are the
decoded labels followed by that point, with zero for missing variables. The supplied modulus is
irreducible and the vanishing points are distinct after decoding. -/
theorem run_binaryAffineRandomCheck (a : α) (reply : Op × List Bool → List Bool)
    [Fact (Irreducible (polyOfBits ((prepare a).modulusTail ++ [true])))]
    (hroots : ((prepare a).roots.map
      (AdjoinRoot.mk (polyOfBits ((prepare a).modulusTail ++ [true])) ∘ polyOfBits)).Nodup) :
    let p := prepare a
    let g := polyOfBits (p.modulusTail ++ [true])
    let B := modulusBasis p.modulusTail
    let roots := (p.roots.map (AdjoinRoot.mk g ∘ polyOfBits)).toFinset
    let oracle := fun q => pure (reply q)
    (binaryAffineRandomCheck labelChannel comparisonChannel quotientChannel prepare
      checkLabeling checkQuotient a).run oracle = do
      let tape ← BitString.sampleList (max p.labelingWidth (max p.quotientWidth p.pointWidth))
      if ← (checkLabeling (a, tape.take p.labelingWidth)).run oracle then
        let accepted ← (checkQuotient (a, tape.take p.quotientWidth)).run oracle
        let e : BinaryEvaluationInput := ⟨p.modulusTail, p.pointWidth, p.roots, tape⟩
        let point : AdjoinRoot g := decodeBinaryEvaluationPoint g p.pointWidth tape
        let value (op : Op) := fieldOfBits B (reply (op, e.address))
        let labels := p.slots.map fun slot =>
          fieldOfBits B (reply (labelChannel, slot.address p.modulusTail e.address))
        let values := labels ++ [point]
        return accepted &&
          decide (value comparisonChannel = (Lagrange.nodal roots id).eval point *
            value quotientChannel) &&
          decide (value comparisonChannel =
            MvPolynomial.eval (fun i => values.getD i 0) (polynomialOfTerms B p.terms))
      else
        return false := by
  simp only [binaryAffineRandomCheck, ProbOracleComp.run_bind, ProbOracleComp.run_sample]
  congr 1
  funext tape
  simp only [binaryAffineCheckOnTape, ProbOracleComp.run_bind]
  congr 1
  funext accepted
  cases accepted
  · simp
  · have hvanish := ((prepare a).evaluationInput tape).run_checkVanishing
      comparisonChannel quotientChannel
      (checkQuotient (a, tape.take (prepare a).quotientWidth)) reply hroots
    simp only [← fieldOfBits_modulusBasis] at hvanish
    simp only [↓reduceIte, ProbOracleComp.run_bind, hvanish, bind_assoc]
    congr 1
    funext quotientAccepted
    cases quotientAccepted
    · simp
    · simp only [Bool.true_and, pure_bind]
      have hcompare := AffineWordComparison.run_check labelChannel comparisonChannel
        ((prepare a).comparisonInput tape) (isMulTable_modulusBasis (prepare a).modulusTail) reply
      split
      next hpass =>
        have hproduct := of_decide_eq_true hpass
        rw [hcompare]
        simp only [BinaryAffineVerifierInput.comparisonInput, fieldOfBits_getD_labels,
          BinaryAffineVerifierInput.evaluationInput]
        let e : BinaryEvaluationInput :=
          ⟨(prepare a).modulusTail, (prepare a).pointWidth, (prepare a).roots, tape⟩
        have hpoint : fieldOfBits (modulusBasis (prepare a).modulusTail) e.address =
            (decodeBinaryEvaluationPoint (polyOfBits ((prepare a).modulusTail ++ [true]))
              (prepare a).pointWidth tape : AdjoinRoot _) := e.fieldOfBits_address
        simp only [e] at hpoint
        simp only [hpoint]
        apply congrArg pure
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true]
        exact ⟨fun h => ⟨decide_eq_true hproduct, decide_eq_true (of_decide_eq_true h)⟩,
          fun h => decide_eq_true (of_decide_eq_true h.2)⟩
      next hfail =>
        have hproduct := mt decide_eq_true hfail
        rw [ProbOracleComp.run_pure]
        apply congrArg pure
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true]
        exact ⟨fun h => Bool.noConfusion h, fun h => (hproduct (of_decide_eq_true h.1)).elim⟩

open scoped BinaryAffineVerifierInput BinaryEvaluationInput AffineWordComparison in
/-- Strict oracle polynomial time charges for tape generation, field arithmetic and all bounded
reply reads. The two supplied verifiers are certified on pairs of the input and a tape prefix. -/
theorem isOraclePPTOn_binaryAffineRandomCheck [DecidableEq Op] [Finite Op] {encIn : α ↪ List Bool}
    (hprepare : ComputableInPolyTime prepare encIn BinaryAffineVerifierInput.enc)
    (hlabeling : IsOraclePPTOn (encProd encIn encBits) encBool checkLabeling)
    (hquotient : IsOraclePPTOn (encProd encIn encBits) encBool checkQuotient) :
    IsOraclePPTOn encIn encBool
      (binaryAffineRandomCheck labelChannel comparisonChannel quotientChannel prepare
        checkLabeling checkQuotient) := by
  have _ : ComputableInPolyTime
      (fun x : BinaryAffineVerifierInput × List Bool => x.1.evaluationInput x.2)
      (encProd BinaryAffineVerifierInput.enc encBits) BinaryEvaluationInput.enc := by
    realize_ppt [BinaryAffineVerifierInput.evaluationInput]
  have _ : IsOraclePPTOn (encProd encIn encBits) encBool (fun x : α × List Bool =>
      ((prepare x.1).evaluationInput x.2).checkVanishing comparisonChannel quotientChannel
        (checkQuotient (x.1, x.2.take (prepare x.1).quotientWidth))) :=
    BinaryEvaluationInput.isOraclePPTOn_checkVanishing comparisonChannel quotientChannel
      (by realize_ppt) (hquotient.preprocess (by realize_ppt))
  have _ := AffineWordComparison.isOraclePPTOn_check labelChannel comparisonChannel
  realize_ppt [binaryAffineRandomCheck, binaryAffineCheckOnTape,
    BinaryAffineVerifierInput.comparisonInput]

end

end Cslib.PCP
