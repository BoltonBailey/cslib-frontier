/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.AffineProximityWordCheck
public import CslibFrontier.Computability.PCP.BinaryAffineVerifier
public import CslibFrontier.Computability.PCP.ReedSolomonLeafRequests
public import CslibFrontier.Computability.PCP.ReedSolomonRandomCheck
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.PCP.BinaryAffineAgreement
import CslibFrontier.Computability.PCP.ReedSolomonEncodedPath
import CslibFrontier.Computability.PCP.ReedSolomonEncodedVerifier
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.Data.Code.VanishingReedSolomon
import CslibFrontier.Foundations.Data.Hamming

/-!
# A binary affine verifier with encoded Reed–Solomon subchecks

Use the supplied ordered basis and the modulus of the affine evaluation data for both
Reed–Solomon subchecks. Their data channels are the labeling and quotient channels,
respectively. The auxiliary proof channels are distinct. The two checks use their
designated prefixes of the shared affine tape. The native version tests each word at the
one-eighth cutoff. The paired version also tests each word multiplied by a supplied monomial,
using a separate proof for each multiple. The reduction from source instances to the encoded
affine inputs remains under #8457.

The full-field paired verifier constructs the coordinate masks and computes the tape widths
and monomial shifts from the supplied affine data and answer degree bound.

## Main definitions

* `binaryAffineCanonicalPairedReedSolomonRandomCheck`: the full-field affine verifier with
  paired checks for the labeling and quotient words.
* `binaryAffineCanonicalPairedReedSolomonCheckOnTape`: the same checks on a supplied tape.

## Main results

* `isOraclePPTOn_binaryAffineReedSolomonRandomCheck`: strict oracle time for the composition.
* `isOraclePPTOn_binaryAffineCanonicalPairedReedSolomonRandomCheck`: strict oracle time for
  the paired composition, including computation of the binary exponents.
* `binaryAffineCanonicalPairedReedSolomonRandomCheck_eq_sample`: uniform tape replay gives
  the randomized verifier program.
* `binaryAffineCanonicalPairedReedSolomonRandomCheck_complete`: a satisfying labeling gives
  an oracle that accepts with probability one.
* `binaryAffineCanonicalPairedReedSolomonRandomCheck_rejection_ge`: a quantitative rejection
  bound for unsatisfiable affine constraints.
-/

public section

namespace Cslib.PCP

open BinaryField Probability Turing.MultiTapeTM ComputableInPolyTime
open scoped ENNReal Polynomial

private abbrev Channel := AffineProximityWordOp Unit Unit
private abbrev PairedChannel := AffineProximityWordOp Bool Bool

open scoped BinaryAffineVerifierInput

private def reedSolomonSubcheck {α β : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (check : α → ℕ → List (List (List Bool)) → List (List Bool) → List Bool → β)
    (p : α × List Bool) : β :=
  let tail := (prepare p.1).modulusTail
  check p.1 tail.length (BinaryField.powerMulTable (tail ++ [true])) (basisWords p.1) p.2

/-- Use fixed-tape encoded Reed–Solomon checks for both the labeling and quotient words.
The affine preparation supplies the shared-tape prefix lengths. The supplied basis words
are used for both checks, with distinct auxiliary proof channels. -/
noncomputable def binaryAffineReedSolomonRandomCheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (a : α) : FunctionOracleComp (AffineProximityWordOp Unit Unit) Bool :=
  binaryAffineRandomCheck (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) prepare
    (reedSolomonSubcheck prepare basisWords (fun _ =>
      reedSolomonEncodedOracleCheckOnTapeWithChannels (.inl (.inl ())) (.inl (.inr ()))))
    (reedSolomonSubcheck prepare basisWords (fun _ =>
      reedSolomonEncodedOracleCheckOnTapeWithChannels (.inr (.inr (.inl ())))
        (.inr (.inr (.inr ()))))) a

private theorem isOraclePPTOn_reedSolomonSubcheck {α : Type} {input : α ↪ List Bool}
    (dataChannel proofChannel : Channel)
    {prepare : α → BinaryAffineVerifierInput} {basisWords : α → List (List Bool)}
    (hprepare : ComputableInPolyTime prepare input BinaryAffineVerifierInput.enc)
    (hbasis : ComputableInPolyTime basisWords input (encList encBits)) :
    IsOraclePPTOn (encProd input encBits) encBool
      (reedSolomonSubcheck prepare basisWords (fun _ =>
        reedSolomonEncodedOracleCheckOnTapeWithChannels dataChannel proofChannel)) := by
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime
    (hprepare.comp (fst input encBits))
  exact isOraclePPTOn_reedSolomonEncodedOracleCheckOnTapeWithChannels dataChannel proofChannel
    (length_bits_comp htail)
    (BinaryField.computableInPolyTime_powerMulTable.comp (bitsAppend htail (const [true])))
    (hbasis.comp (fst input encBits)) (snd input encBits)

/-- The assembled shared-tape checker is strict oracle PPT given certificates for the affine
preparation and the framed basis words. Reply handling is bounded on all five channels. -/
theorem isOraclePPTOn_binaryAffineReedSolomonRandomCheck {α : Type} {input : α ↪ List Bool}
    {prepare : α → BinaryAffineVerifierInput} {basisWords : α → List (List Bool)}
    (hprepare : ComputableInPolyTime prepare input BinaryAffineVerifierInput.enc)
    (hbasis : ComputableInPolyTime basisWords input (encList encBits)) :
    IsOraclePPTOn input encBool (binaryAffineReedSolomonRandomCheck prepare basisWords) :=
  isOraclePPTOn_binaryAffineRandomCheck _ _ _ _ _ _ hprepare
    (isOraclePPTOn_reedSolomonSubcheck _ _ hprepare hbasis)
    (isOraclePPTOn_reedSolomonSubcheck _ _ hprepare hbasis)

private def pairedReedSolomonSubcheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (data original shifted : PairedChannel) (exponent : α → ℕ) :
    α × List Bool → FunctionOracleComp PairedChannel Bool :=
  reedSolomonSubcheck prepare basisWords fun x w table basis tape =>
    reedSolomonEncodedOracleCheckOnTapePaired data original shifted w table basis tape (exponent x)

private def pairedLabelingCheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (exponent : α → ℕ) : α × List Bool → FunctionOracleComp PairedChannel Bool :=
  pairedReedSolomonSubcheck prepare basisWords (.inl (.inl ())) (.inl (.inr false))
    (.inl (.inr true)) exponent

private def pairedQuotientCheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (exponent : α → ℕ) : α × List Bool → FunctionOracleComp PairedChannel Bool :=
  pairedReedSolomonSubcheck prepare basisWords (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
    (.inr (.inr (.inr true))) exponent

/-- Check both the labeling and quotient words and their respective monomial multiples.
Both tests of a pair read the same data channel and receive the same tape prefix. Within each
proof channel, `false` selects the original proof and `true` selects the shifted proof. -/
private noncomputable def binaryAffinePairedReedSolomonRandomCheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (basisWords : α → List (List Bool))
    (labelingExponent quotientExponent : α → ℕ) (a : α) :
    FunctionOracleComp (AffineProximityWordOp Bool Bool) Bool :=
  binaryAffineRandomCheck (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) prepare
    (pairedLabelingCheck prepare basisWords labelingExponent)
    (pairedQuotientCheck prepare basisWords quotientExponent) a

/-- The paired affine checker is strict oracle PPT given polynomial-time preparation of the
affine data, basis words and both binary exponents. It bounds reply handling on every channel. -/
private theorem isOraclePPTOn_binaryAffinePairedReedSolomonRandomCheck
    {α : Type} {input : α ↪ List Bool}
    {prepare : α → BinaryAffineVerifierInput} {basisWords : α → List (List Bool)}
    {labelingExponent quotientExponent : α → ℕ}
    (hprepare : ComputableInPolyTime prepare input BinaryAffineVerifierInput.enc)
    (hbasis : ComputableInPolyTime basisWords input (encList encBits))
    (hlabeling : ComputableInPolyTime labelingExponent input encNat)
    (hquotient : ComputableInPolyTime quotientExponent input encNat) :
    IsOraclePPTOn input encBool (binaryAffinePairedReedSolomonRandomCheck prepare basisWords
      labelingExponent quotientExponent) := by
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime
    (hprepare.comp (fst input encBits))
  have htable := BinaryField.computableInPolyTime_powerMulTable.comp
    (bitsAppend htail (const [true]))
  have hcheck (data original shifted : AffineProximityWordOp Bool Bool) {exponent : α → ℕ}
      (h : ComputableInPolyTime exponent input encNat) :
      IsOraclePPTOn (encProd input encBits) encBool
        (pairedReedSolomonSubcheck prepare basisWords data original shifted exponent) :=
    isOraclePPTOn_reedSolomonEncodedOracleCheckOnTapePaired data original shifted
      (length_bits_comp htail) htable (hbasis.comp (fst input encBits)) (snd input encBits)
      (h.comp (fst input encBits))
  exact isOraclePPTOn_binaryAffineRandomCheck _ _ _ _ _ _ hprepare
    (hcheck _ _ _ hlabeling) (hcheck _ _ _ hquotient)

private def canonicalPreparation (input : BinaryAffineVerifierInput) : BinaryAffineVerifierInput :=
  let width := input.modulusTail.length
  let coins := reedSolomonTapeBudget width
  { input with labelingWidth := coins, quotientWidth := coins, pointWidth := width }

private theorem canonicalPreparation_polyTime : ComputableInPolyTime canonicalPreparation
    BinaryAffineVerifierInput.enc BinaryAffineVerifierInput.enc := by
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime
    (ComputableInPolyTime.id' (encIn := BinaryAffineVerifierInput.enc))
  have hwidth := length_bits_comp htail
  have hcoins := computableInPolyTime_reedSolomonTapeBudget.comp hwidth
  exact BinaryAffineVerifierInput.enc_mk_polyTime htail
    (BinaryAffineVerifierInput.enc_roots_polyTime ComputableInPolyTime.id')
    (BinaryAffineVerifierInput.enc_slots_polyTime ComputableInPolyTime.id')
    (BinaryAffineVerifierInput.enc_terms_polyTime ComputableInPolyTime.id') hcoins hcoins hwidth

private def nativeCutoff (p : BinaryAffineVerifierInput) : ℕ :=
  2 ^ p.modulusTail.length / 8

private def canonicalBasisWords (p : BinaryAffineVerifierInput) : List (List Bool) :=
  BitString.listSingles p.modulusTail.length

private def canonicalLabelingExponent (p : BinaryAffineVerifierInput) : ℕ :=
  nativeCutoff p - p.roots.length

private def canonicalQuotientExponent (p : BinaryAffineVerifierInput) (answerDegree : ℕ) : ℕ :=
  nativeCutoff p - p.slots.length * answerDegree * (p.roots.length - 1)

private theorem computableInPolyTime_canonicalExponents {I : Type} {input : I ↪ List Bool}
    {p : I → BinaryAffineVerifierInput} {answerDegree : I → ℕ}
    (hp : ComputableInPolyTime p input BinaryAffineVerifierInput.enc)
    (hdegree : ComputableInPolyTime answerDegree input encNat) :
    ComputableInPolyTime (fun x => canonicalLabelingExponent (p x)) input encNat ∧
      ComputableInPolyTime (fun x => canonicalQuotientExponent (p x) (answerDegree x))
        input encNat := by
  have hwidth := length_bits_comp (BinaryAffineVerifierInput.enc_modulusTail_polyTime hp)
  have hcutoff := binary_div' (binary_two_pow.comp hwidth) (const 8)
  have hroots := unary_to_binary.comp (BinaryAffineVerifierInput.enc_roots_polyTime hp).length_list'
  have hslots := unary_to_binary.comp (BinaryAffineVerifierInput.enc_slots_polyTime hp).length_list'
  exact ⟨binary_sub' hcutoff hroots,
    binary_sub' hcutoff (binary_mul' (binary_mul' hslots hdegree) (binary_sub' hroots (const 1)))⟩

/-- Prepare the paired affine verifier using the supplied modulus tail followed by its monic
leading bit. The constructor uses the full coordinate basis and derives the three tape widths
and the shifts from the affine input and the binary answer degree bound. Each shift is the
native cutoff minus its target cutoff, with natural subtraction giving zero if the target
exceeds the native cutoff. -/
noncomputable def binaryAffineCanonicalPairedReedSolomonRandomCheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α) :
    FunctionOracleComp (AffineProximityWordOp Bool Bool) Bool :=
  binaryAffinePairedReedSolomonRandomCheck (canonicalPreparation ∘ prepare)
    (canonicalBasisWords ∘ prepare) (canonicalLabelingExponent ∘ prepare)
    (fun x => canonicalQuotientExponent (prepare x) (answerDegree x)) a

/-- Replay the canonical paired affine verifier on a supplied tape. It uses the same field
coordinates, degree shifts, and proof channels as the randomized verifier. -/
def binaryAffineCanonicalPairedReedSolomonCheckOnTape {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α) (tape : List Bool) :
    FunctionOracleComp (AffineProximityWordOp Bool Bool) Bool :=
  let canonical := canonicalPreparation ∘ prepare
  let basisWords := canonicalBasisWords ∘ prepare
  binaryAffineCheckOnTape (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) canonical
    (pairedLabelingCheck canonical basisWords (canonicalLabelingExponent ∘ prepare))
    (pairedQuotientCheck canonical basisWords
      (fun x => canonicalQuotientExponent (prepare x) (answerDegree x))) a tape

private def canonicalPairedLeafDecision (p : BinaryAffineVerifierInput)
    (data original shifted : PairedChannel) (tape : List Bool) (exponent : ℕ)
    (reply : PairedChannel × List Bool → List Bool) : Bool :=
  reedSolomonSubcheck canonicalPreparation canonicalBasisWords
    (fun _ width table basis tape =>
      reedSolomonPairedLeafDecision data original shifted table
        (reedSolomonEncodedOnTapePlan width table basis tape) exponent reply) (p, tape)

/-- The comparison data, shared leaf plan, and shifts for one tape of the paired verifier. -/
structure BinaryAffinePairedTapePlan where
  /-- Data used for the vanishing and affine comparisons. -/
  comparisons : BinaryAffineTapeComparisons
  /-- The leaf shared by the tests of both Reed–Solomon words and their multiples. -/
  leaf : ReedSolomonLeafRequestPlan
  /-- The shift of the labeling word, in binary. -/
  labelingExponent : ℕ
  /-- The shift of the quotient word, in binary. -/
  quotientExponent : ℕ

namespace BinaryAffinePairedTapePlan

/-- The framed comparisons, leaf, and binary labeling shift, followed by the binary
quotient shift. -/
enc_structure enc : BinaryAffinePairedTapePlan where
  comparisons : BinaryAffineTapeComparisons.enc, leaf : ReedSolomonLeafRequestPlan.enc,
  labelingExponent : encNat, quotientExponent : encNat

/-- Evaluate the prepared plan using the given oracle replies. -/
def decision (plan : BinaryAffinePairedTapePlan)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) : Bool :=
  let table := powerMulTable (plan.comparisons.modulusTail ++ [true])
  reedSolomonPairedLeafDecision (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true))
    table plan.leaf plan.labelingExponent reply &&
  reedSolomonPairedLeafDecision (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
    (.inr (.inr (.inr true))) table plan.leaf plan.quotientExponent reply &&
  plan.comparisons.decision (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) reply

/-- A request is the framed sum-tagged channel followed by the raw address. -/
abbrev encRequest : AffineProximityWordOp Bool Bool × List Bool ↪ List Bool :=
  encProd (encSum (encSum encUnit encBool) (encSum encUnit (encSum encUnit encBool))) encBits

/-- Frame each request and its reply, then frame each such entry in lookup order. -/
abbrev encReplies :
    List ((AffineProximityWordOp Bool Bool × List Bool) × List Bool) ↪ List Bool :=
  encList (encProd encRequest encBits)

/-- The ordered requests for both Reed–Solomon pairs followed by the comparisons. -/
def requests (p : BinaryAffinePairedTapePlan) :
    List (AffineProximityWordOp Bool Bool × List Bool) :=
  p.leaf.pairedRequests (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true)) ++
    (p.leaf.pairedRequests (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
      (.inr (.inr (.inr true))) ++
      p.comparisons.requests (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))))

/-- The request list is polynomial-time computable from the prepared plan. -/
theorem computableInPolyTime_requests :
    ComputableInPolyTime requests enc (encList encRequest) := by
  let channel := encSum (encSum encUnit encBool) (encSum encUnit (encSum encUnit encBool))
  have hleaf := enc_leaf_polyTime (id' (encIn := enc))
  have hcmp := enc_comparisons_polyTime (id' (encIn := enc))
  exact listAppend'
    ((ReedSolomonLeafRequestPlan.computableInPolyTime_pairedRequests channel
      (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true))).comp hleaf)
    (listAppend'
      ((ReedSolomonLeafRequestPlan.computableInPolyTime_pairedRequests channel
        (.inr (.inr (.inl ()))) (.inr (.inr (.inr false))) (.inr (.inr (.inr true)))).comp hleaf)
      ((BinaryAffineTapeComparisons.computableInPolyTime_requests channel
        (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ())))).comp hcmp))

/-- The prepared verifier can be evaluated in polynomial time given a finite reply table.
An absent entry supplies the empty word. -/
theorem computableInPolyTime_decision :
    ComputableInPolyTime
      (fun p : BinaryAffinePairedTapePlan × List ((AffineProximityWordOp Bool Bool × List Bool) ×
        List Bool) => p.1.decision (fun q => (p.2.lookup q).getD []))
      (encProd enc encReplies) encBool := by
  let input := encProd enc encReplies
  have hp := fst enc encReplies
  have hcomparison := enc_comparisons_polyTime hp
  have hleaf := enc_leaf_polyTime hp
  have hlabeling := enc_labelingExponent_polyTime hp
  have hquotient := enc_quotientExponent_polyTime hp
  have htable : ComputableInPolyTime
      (fun p => powerMulTable (p.1.comparisons.modulusTail ++ [true])) input encTable :=
    computableInPolyTime_powerMulTable.comp
      (bitsAppend (BinaryAffineTapeComparisons.enc_modulusTail_polyTime hcomparison) (const [true]))
  have hreply : ComputableInPolyTime
      (fun (p : (BinaryAffinePairedTapePlan × List ((AffineProximityWordOp Bool Bool ×
        List Bool) × List Bool)) × (AffineProximityWordOp Bool Bool × List Bool)) =>
        (p.1.2.lookup p.2).getD []) (encProd input encRequest) encBits :=
    optionGetDWithInput
      (listLookup_with ((snd enc encReplies).comp (fst input encRequest))
        (snd input encRequest)) (const [])
  exact bool_and' (bool_and'
    (computableInPolyTime_reedSolomonPairedLeafDecision (Op := PairedChannel)
      (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true)) htable hleaf hlabeling hreply)
    (computableInPolyTime_reedSolomonPairedLeafDecision (Op := PairedChannel)
      (.inr (.inr (.inl ()))) (.inr (.inr (.inr false))) (.inr (.inr (.inr true)))
      htable hleaf hquotient hreply))
    (BinaryAffineTapeComparisons.computableInPolyTime_decision (Op := PairedChannel)
      (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) hcomparison hreply)

end BinaryAffinePairedTapePlan

/-- Prepare a fixed-tape plan, evaluating all address and root data before any reply is read.
The term list is supplied by the input, which can specialize it at the tape's point. -/
def binaryAffineCanonicalPairedTapePlan (p : BinaryAffineVerifierInput) (answerDegree : ℕ)
    (tape : List Bool) : BinaryAffinePairedTapePlan :=
  let canonical := canonicalPreparation p
  let width := p.modulusTail.length
  let table := powerMulTable (p.modulusTail ++ [true])
  ⟨canonical.tapeComparisons tape,
    reedSolomonEncodedOnTapePlan width table (canonicalBasisWords p)
      (tape.take canonical.labelingWidth),
    canonicalLabelingExponent p, canonicalQuotientExponent p answerDegree⟩

/-- The prepared tape reads replies in the field of the affine input. -/
theorem binaryAffineCanonicalPairedTapePlan_modulusTail (p : BinaryAffineVerifierInput)
    (answerDegree : ℕ) (tape : List Bool) :
    (binaryAffineCanonicalPairedTapePlan p answerDegree tape).comparisons.modulusTail =
      p.modulusTail := by
  simp only [binaryAffineCanonicalPairedTapePlan,
    (BinaryAffineVerifierInput.tapeComparisons_field_and_terms _ _).1, canonicalPreparation]

/-- Preparing the comparisons, leaf and shifts takes polynomial time in the encoded affine
input, binary degree bound and supplied tape. -/
theorem computableInPolyTime_binaryAffineCanonicalPairedTapePlan {I : Type}
    {input : I ↪ List Bool} {p : I → BinaryAffineVerifierInput} {answerDegree : I → ℕ}
    {tape : I → List Bool} (hp : ComputableInPolyTime p input BinaryAffineVerifierInput.enc)
    (hdegree : ComputableInPolyTime answerDegree input encNat)
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun x => binaryAffineCanonicalPairedTapePlan (p x) (answerDegree x)
      (tape x)) input BinaryAffinePairedTapePlan.enc := by
  have hcanon := canonicalPreparation_polyTime.comp hp
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime hp
  have hwidth := length_bits.comp htail
  have hleaf := computableInPolyTime_reedSolomonEncodedOnTapePlan hwidth
    (computableInPolyTime_powerMulTable.comp (bitsAppend htail (const [true])))
    (bitsSingles.comp hwidth)
    (bitsTakeWithInput htape (BinaryAffineVerifierInput.enc_labelingWidth_polyTime hcanon))
  obtain ⟨hlabeling, hquotient⟩ := computableInPolyTime_canonicalExponents hp hdegree
  exact BinaryAffinePairedTapePlan.enc_mk_polyTime
    (BinaryAffineVerifierInput.computableInPolyTime_tapeComparisons hcanon htape)
    hleaf hlabeling hquotient

/-- The size of the prepared plan is polynomial in the field width, encoded term list, slot
count and tape length. The number of roots only affects preprocessing. -/
theorem exists_encodedLength_binaryAffineCanonicalPairedTapePlan_le :
    ∃ C d : ℕ, ∀ (p : BinaryAffineVerifierInput) (answerDegree : ℕ) (tape : List Bool),
      (BinaryAffinePairedTapePlan.enc (binaryAffineCanonicalPairedTapePlan p
        answerDegree tape)).length ≤ C *
          (p.modulusTail.length + p.slots.length + (encList PolynomialTerm.enc p.terms).length +
            tape.length + 1) ^ d := by
  let input := encProd encBits encBits
  let width := length_bits.comp (fst encBits encBits)
  have hleaf := computableInPolyTime_reedSolomonEncodedOnTapePlan width
    (computableInPolyTime_powerMulTable.comp (bitsAppend (fst encBits encBits) (const [true])))
    (bitsSingles.comp width) (snd encBits encBits)
  obtain ⟨C, d, hlen⟩ := hleaf.polyBounded_length.exists_le
  refine ⟨32 + 2 * C * 2 ^ d, max 2 d, fun p degree tape => ?_⟩
  let w := p.modulusTail.length
  let s := w + p.slots.length + (encList PolynomialTerm.enc p.terms).length + tape.length + 1
  let p' := canonicalPreparation p
  have hleafSize := hlen (p.modulusTail, tape.take p'.labelingWidth)
  have hin : (input (p.modulusTail, tape.take p'.labelingWidth)).length + 1 ≤ 2 * s := by
    have ht : (tape.take p'.labelingWidth).length ≤ tape.length := by
      rw [List.length_take]
      exact Nat.min_le_right _ _
    simp only [input, length_encProd, encBits_apply]
    dsimp only [s, w]
    omega
  have hls := hleafSize.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hin d))
  have hlabel : (encNat (canonicalLabelingExponent p)).length ≤ w + 1 :=
    length_encNat_le_of_le_two_pow ((Nat.sub_le _ _).trans (Nat.div_le_self _ _))
  have hquotient : (encNat (canonicalQuotientExponent p degree)).length ≤ w + 1 :=
    length_encNat_le_of_le_two_pow ((Nat.sub_le _ _).trans (Nat.div_le_self _ _))
  have hprod : p.slots.length * (2 * w + 1) ≤ 2 * s ^ 2 := by
    have hslots : p.slots.length ≤ s := by dsimp only [s]; omega
    have hword : 2 * w + 1 ≤ 2 * s := by dsimp only [s]; omega
    exact (Nat.mul_le_mul hslots hword).trans_eq (by ring)
  have hs : 1 ≤ s := by dsimp only [s]; omega
  have hsq : s ≤ s ^ 2 := by
    simpa only [pow_two, one_mul] using Nat.mul_le_mul_right s hs
  have hsmall : 2 * (BinaryAffineTapeComparisons.enc (p'.tapeComparisons tape)).length +
      2 * (encNat (canonicalLabelingExponent p)).length +
      (encNat (canonicalQuotientExponent p degree)).length + 3 ≤ 32 * s ^ 2 := by
    rw [BinaryAffineVerifierInput.length_enc_tapeComparisons]
    simp only [p', canonicalPreparation]
    dsimp only [s, w] at hprod hsq ⊢
    omega
  calc
    _ ≤ 32 * s ^ 2 + (2 * C * 2 ^ d) * s ^ d := by
      rw [binaryAffineCanonicalPairedTapePlan, BinaryAffinePairedTapePlan.enc_apply]
      let leaf := reedSolomonEncodedOnTapePlan w (powerMulTable (p.modulusTail ++ [true]))
        (canonicalBasisWords p) (tape.take p'.labelingWidth)
      let n := (ReedSolomonLeafRequestPlan.enc leaf).length
      change n ≤ C * (2 * s) ^ d at hls
      simp only [BinaryAffinePairedTapePlan.encFields, length_encProd]
      calc
        _ = (2 * (BinaryAffineTapeComparisons.enc (p'.tapeComparisons tape)).length +
            2 * (encNat (canonicalLabelingExponent p)).length +
            (encNat (canonicalQuotientExponent p degree)).length + 3) + 2 * n := by
          dsimp only [n, leaf, p', w]
          omega
        _ ≤ 32 * s ^ 2 + 2 * (C * (2 * s) ^ d) :=
          Nat.add_le_add hsmall (Nat.mul_le_mul_left _ hls)
        _ = _ := by rw [Nat.mul_pow]; ring
    _ ≤ (32 + 2 * C * 2 ^ d) * s ^ max 2 d := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (le_max_left _ _)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hs (le_max_right _ _)))

/-- Evaluate the canonical affine verifier as a Boolean function of the supplied tape
and fixed oracle replies. -/
def binaryAffineCanonicalPairedDecision (p : BinaryAffineVerifierInput) (answerDegree : ℕ)
    (tape : List Bool) (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) : Bool :=
  let canonical := canonicalPreparation p
  canonical.decision (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) tape
    (canonicalPairedLeafDecision p (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true))
      (tape.take canonical.labelingWidth) (canonicalLabelingExponent p) reply)
    (canonicalPairedLeafDecision p (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
      (.inr (.inr (.inr true))) (tape.take canonical.quotientWidth)
      (canonicalQuotientExponent p answerDegree) reply) reply

/-- The prepared plan preserves the two paired subchecks and both comparisons. -/
theorem binaryAffineCanonicalPairedTapePlan_decision (p : BinaryAffineVerifierInput)
    (answerDegree : ℕ) (tape : List Bool)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    (binaryAffineCanonicalPairedTapePlan p answerDegree tape).decision reply =
      binaryAffineCanonicalPairedDecision p answerDegree tape reply := by
  rw [binaryAffineCanonicalPairedDecision, BinaryAffineVerifierInput.decision_eq_tapeComparisons]
  simp only [binaryAffineCanonicalPairedTapePlan, BinaryAffinePairedTapePlan.decision,
    (BinaryAffineVerifierInput.tapeComparisons_field_and_terms _ _).1,
    canonicalPairedLeafDecision, reedSolomonSubcheck, canonicalPreparation]

/-- The two Reed–Solomon checks are independent of the constraint terms. The complete decision
is preserved by replacing them with any terms that agree at the tape's point. -/
theorem binaryAffineCanonicalPairedDecision_congr_terms (p : BinaryAffineVerifierInput)
    (answerDegree : ℕ) (tape : List Bool)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool)
    (terms : List PolynomialTerm)
    (hterms : ∀ labels : List (List Bool), labels.length = p.slots.length →
      let table := powerMulTable (p.modulusTail ++ [true])
      let values := labels ++ [(⟨p.modulusTail, p.modulusTail.length, p.roots, tape⟩ :
        BinaryEvaluationInput).address]
      evalPolynomialWords table terms values = evalPolynomialWords table p.terms values) :
    binaryAffineCanonicalPairedDecision {p with terms := terms} answerDegree tape reply =
      binaryAffineCanonicalPairedDecision p answerDegree tape reply := by
  unfold binaryAffineCanonicalPairedDecision
  exact (canonicalPreparation p).decision_congr_terms _ _ _ _ _ _ _ _ hterms

/-- On fixed replies, the canonical verifier returns the explicit Boolean decision
without drawing private coins. -/
theorem run_binaryAffineCanonicalPairedReedSolomonCheckOnTape_eq_pure {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α)
    (tape : List Bool) (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    (binaryAffineCanonicalPairedReedSolomonCheckOnTape prepare answerDegree a tape).run
      (fun q => pure (reply q)) =
      pure (binaryAffineCanonicalPairedDecision (prepare a) (answerDegree a) tape reply) := by
  unfold binaryAffineCanonicalPairedReedSolomonCheckOnTape binaryAffineCanonicalPairedDecision
    canonicalPairedLeafDecision
  exact run_binaryAffineCheckOnTape_eq_pure _ _ _ _ _ _ _ _ reply _ _
    (run_reedSolomonEncodedOracleCheckOnTapePaired_eq_pure _ _ _ _ _ _ _ _ reply)
    (run_reedSolomonEncodedOracleCheckOnTapePaired_eq_pure _ _ _ _ _ _ _ _ reply)

/-- The canonical fixed-tape verdict is unchanged when replies are truncated to the
field width. -/
theorem run_binaryAffineCanonicalPairedReedSolomonCheckOnTape_take {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α) (tape : List Bool)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    let check := binaryAffineCanonicalPairedReedSolomonCheckOnTape prepare answerDegree a tape
    check.run (fun q => pure ((reply q).take (prepare a).modulusTail.length)) =
      check.run (fun q => pure (reply q)) := by
  unfold binaryAffineCanonicalPairedReedSolomonCheckOnTape
  exact run_binaryAffineCheckOnTape_take _ _ _ _ _ _ _ _ reply
    (run_reedSolomonEncodedOracleCheckOnTapePaired_take _ _ _ _ _ _ _ _ reply)
    (run_reedSolomonEncodedOracleCheckOnTapePaired_take _ _ _ _ _ _ _ _ reply)

/-- A reply-independent list of the canonical verifier's requests on the supplied tape.
It includes both Reed–Solomon pairs and the shared affine and vanishing comparison reads. -/
def binaryAffineCanonicalPairedRequests (p : BinaryAffineVerifierInput) (tape : List Bool) :
    List (AffineProximityWordOp Bool Bool × List Bool) :=
  let canonical := canonicalPreparation p
  let labelingRequests := reedSolomonSubcheck canonicalPreparation canonicalBasisWords
    (fun _ => reedSolomonEncodedPairedRequests (.inl (.inl ())) (.inl (.inr false))
      (.inl (.inr true))) (p, tape.take canonical.labelingWidth)
  let quotientRequests := reedSolomonSubcheck canonicalPreparation canonicalBasisWords
    (fun _ => reedSolomonEncodedPairedRequests (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
      (.inr (.inr (.inr true)))) (p, tape.take canonical.quotientWidth)
  labelingRequests ++ (quotientRequests ++
    canonical.comparisonRequests (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) tape)

/-- The prepared plan preserves the ordered request list when only the terms are changed. -/
theorem binaryAffineCanonicalPairedTapePlan_requests (p : BinaryAffineVerifierInput)
    (answerDegree : ℕ) (tape : List Bool) (terms : List PolynomialTerm) :
    (binaryAffineCanonicalPairedTapePlan {p with terms := terms} answerDegree tape).requests =
      binaryAffineCanonicalPairedRequests p tape := by
  simp only [binaryAffineCanonicalPairedTapePlan, BinaryAffinePairedTapePlan.requests,
    BinaryAffineVerifierInput.tapeComparisons_requests, binaryAffineCanonicalPairedRequests,
    reedSolomonSubcheck, canonicalPreparation, canonicalBasisWords,
    reedSolomonEncodedPairedRequests_eq_pairedRequests]
  exact congrArg (_ ++ ·) (congrArg (_ ++ ·)
    (BinaryAffineVerifierInput.comparisonRequests_set_terms (canonicalPreparation p)
      _ _ _ _ _))

/-- Every canonical fixed-tape run reads only its precomputed requests. -/
theorem queriesSatisfy_binaryAffineCanonicalPairedReedSolomonCheckOnTape {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α) (tape : List Bool) :
    (binaryAffineCanonicalPairedReedSolomonCheckOnTape prepare answerDegree a tape).QueriesSatisfy
      (· ∈ binaryAffineCanonicalPairedRequests (prepare a) tape) := by
  unfold binaryAffineCanonicalPairedReedSolomonCheckOnTape binaryAffineCanonicalPairedRequests
  refine queriesSatisfy_binaryAffineCheckOnTape _ _ _ _ _ _ _ _ ?_ ?_ ?_
  · exact (queriesSatisfy_reedSolomonEncodedOracleCheckOnTapePaired _ _ _ _ _ _ _ _).mono
      fun _ hq => List.mem_append_left _ hq
  · exact (queriesSatisfy_reedSolomonEncodedOracleCheckOnTapePaired _ _ _ _ _ _ _ _).mono
      fun _ hq => List.mem_append_right _ (List.mem_append_left _ hq)
  · exact fun _ hq => List.mem_append_right _ (List.mem_append_right _ hq)

/-- The request list uses at most 128 entries per Reed–Solomon pair, two common point
queries and one entry per label slot. -/
theorem length_binaryAffineCanonicalPairedRequests_le (p : BinaryAffineVerifierInput)
    (tape : List Bool) :
    (binaryAffineCanonicalPairedRequests p tape).length ≤ p.slots.length + 258 := by
  simp only [binaryAffineCanonicalPairedRequests, List.length_append,
    BinaryAffineVerifierInput.length_comparisonRequests, reedSolomonSubcheck]
  let tail := (canonicalPreparation p).modulusTail
  have hlabel := length_reedSolomonEncodedPairedRequests_le
    (Op := PairedChannel) (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true))
    tail.length (BinaryField.powerMulTable (tail ++ [true]))
    (canonicalBasisWords p) (tape.take (canonicalPreparation p).labelingWidth)
  have hquotient := length_reedSolomonEncodedPairedRequests_le
    (Op := PairedChannel) (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
    (.inr (.inr (.inr true))) tail.length (BinaryField.powerMulTable (tail ++ [true]))
    (canonicalBasisWords p) (tape.take (canonicalPreparation p).quotientWidth)
  change _ + (_ + (p.slots.length + 2)) ≤ _
  dsimp only [tail] at hlabel hquotient
  omega

/-- The canonical verifier samples one shared tape of exactly the Reed–Solomon tape
budget. The same fixed-tape program is then run for each outcome. -/
theorem binaryAffineCanonicalPairedReedSolomonRandomCheck_eq_sample {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α) :
    binaryAffineCanonicalPairedReedSolomonRandomCheck prepare answerDegree a = (do
      let tape ← ProbOracleComp.sample
        (BitString.sampleList (reedSolomonTapeBudget (prepare a).modulusTail.length))
      binaryAffineCanonicalPairedReedSolomonCheckOnTape prepare answerDegree a tape) := by
  have hwidth : (prepare a).modulusTail.length ≤
      reedSolomonTapeBudget (prepare a).modulusTail.length := Nat.le_add_right _ _
  simp only [binaryAffineCanonicalPairedReedSolomonRandomCheck,
    binaryAffinePairedReedSolomonRandomCheck, binaryAffineRandomCheck_eq_sample,
    binaryAffineCanonicalPairedReedSolomonCheckOnTape, Function.comp_apply,
    canonicalPreparation, max_eq_left hwidth, max_self]

/-- The canonical paired verifier uses only the prepared affine input and answer degree at
the supplied argument. -/
theorem binaryAffineCanonicalPairedReedSolomonRandomCheck_congr {α β : Type}
    {prepare : α → BinaryAffineVerifierInput} {prepare' : β → BinaryAffineVerifierInput}
    {answerDegree : α → ℕ} {answerDegree' : β → ℕ} {a : α} {b : β}
    (hprepare : prepare a = prepare' b) (hdegree : answerDegree a = answerDegree' b) :
    binaryAffineCanonicalPairedReedSolomonRandomCheck prepare answerDegree a =
      binaryAffineCanonicalPairedReedSolomonRandomCheck prepare' answerDegree' b := by
  unfold binaryAffineCanonicalPairedReedSolomonRandomCheck binaryAffinePairedReedSolomonRandomCheck
  apply binaryAffineRandomCheck_congr
  · exact congrArg canonicalPreparation hprepare
  · intro tape
    simp only [pairedLabelingCheck, pairedReedSolomonSubcheck, reedSolomonSubcheck,
      canonicalBasisWords, canonicalLabelingExponent, Function.comp_apply, hprepare]
  · intro tape
    simp only [pairedQuotientCheck, pairedReedSolomonSubcheck, reedSolomonSubcheck,
      canonicalBasisWords, canonicalQuotientExponent, Function.comp_apply, hprepare, hdegree]

/-- The canonical verifier samples one Reed–Solomon tape, shared by all four leaf checks.
Each leaf check issues at most 64 word queries. The affine and product comparisons add
one per affine slot and three more. -/
theorem isCostBounded_binaryAffineCanonicalPairedReedSolomonRandomCheck {α : Type}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α)
    (coinCost : ℕ → ℕ) (queryCost : ℕ) :
    let p := prepare a
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (binaryAffineCanonicalPairedReedSolomonRandomCheck prepare answerDegree a)
      (reedSolomonTapeBudget p.modulusTail.length * coinCost 1 +
        (p.slots.length + 259) * queryCost) := by
  intro p
  refine (isCostBounded_binaryAffineRandomCheck _ _ _ (canonicalPreparation ∘ prepare) _ _
    a coinCost queryCost 128 128
    (fun tape => isCostBounded_reedSolomonEncodedOracleCheckOnTapePaired
      coinCost queryCost _ _ _ _ _ _ tape _)
    (fun tape => isCostBounded_reedSolomonEncodedOracleCheckOnTapePaired
      coinCost queryCost _ _ _ _ _ _ tape _)).mono ?_
  have hwidth : (prepare a).modulusTail.length ≤
      reedSolomonTapeBudget (prepare a).modulusTail.length := Nat.le_add_right _ _
  simp only [p, Function.comp_apply, canonicalPreparation, max_eq_left hwidth, max_self,
    Nat.add_mul]
  omega

/-- The full-field verifier is strict oracle PPT in the encoded affine data and binary answer
degree bound. The field-size power is kept in binary when computing the shifts. -/
theorem isOraclePPTOn_binaryAffineCanonicalPairedReedSolomonRandomCheck
    {α : Type} {input : α ↪ List Bool}
    {prepare : α → BinaryAffineVerifierInput} {answerDegree : α → ℕ}
    (hprepare : ComputableInPolyTime prepare input BinaryAffineVerifierInput.enc)
    (hdegree : ComputableInPolyTime answerDegree input encNat) :
    IsOraclePPTOn input encBool (binaryAffineCanonicalPairedReedSolomonRandomCheck
      prepare answerDegree) := by
  have hwidth := length_bits_comp (BinaryAffineVerifierInput.enc_modulusTail_polyTime hprepare)
  obtain ⟨hlabeling, hquotient⟩ := computableInPolyTime_canonicalExponents hprepare hdegree
  exact isOraclePPTOn_binaryAffinePairedReedSolomonRandomCheck
    (canonicalPreparation_polyTime.comp hprepare) (bitsSingles.comp hwidth) hlabeling hquotient

private theorem listSingles_eq_basisWords {F : Type*} [AddCommMonoid F] [Module (ZMod 2) F]
    {w : ℕ} (B : Module.Basis (Fin w) (ZMod 2) F) :
    BitString.listSingles w = List.ofFn (BinaryField.fieldBits B ∘ B) := by
  rw [BitString.listSingles_eq_ofFn]
  refine congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_))
  change (Pi.single i true : Fin w → Bool) j = BitString.bitEquiv (B.equivFun (B i) j)
  rw [Module.Basis.equivFun_apply, Module.Basis.repr_self]
  by_cases h : j = i
  · subst j
    simp only [Pi.single_eq_same, Finsupp.single_eq_same, map_one]
    rfl
  · simp only [Pi.single_apply, ite_eq_right h, Finsupp.single_eq_of_ne h, map_zero]

private noncomputable def canonicalPairedSubcheck (p : BinaryAffineVerifierInput)
    (data original shifted : PairedChannel) (cutoff : ℕ) :
    Unit × List Bool → FunctionOracleComp PairedChannel Bool :=
  let B := BinaryField.modulusBasis p.modulusTail
  let n := Nat.card (AdjoinRoot (polyOfBits (p.modulusTail ++ [true])))
  pairedReedSolomonSubcheck (fun _ : Unit => canonicalPreparation p)
    (fun _ => List.ofFn (BinaryField.fieldBits B ∘ B)) data original shifted
    (fun _ => n / 8 - cutoff)

private theorem exists_affinePairedSubcheck_accept {p : BinaryAffineVerifierInput}
    (hw : 2 ≤ p.modulusTail.length)
    (hmod : p.modulusTail ++ [true] = BinaryField.modulusBits p.modulusTail.length)
    (data original shifted : PairedChannel) (reply : PairedChannel × List Bool → List Bool)
    (cutoff : ℕ) :
    let w := p.modulusTail.length
    let F := AdjoinRoot (polyOfBits (p.modulusTail ++ [true]))
    let B := BinaryField.modulusBasis p.modulusTail
    let n := Nat.card F
    let denominator := 200 + 10 * p.slots.length
    let subcheck := canonicalPairedSubcheck p data original shifted cutoff
    let verdict := fun tape => ProbComp.eval ((subcheck ((), tape)).run (fun q => pure (reply q)))
    let bound := 1 / ((denominator : ℝ≥0∞) * (880 : ℝ≥0∞) ^ Nat.clog 2 (w - 5))
    ∃ accept : List Bool → Bool, (∀ tape, verdict tape = PMF.pure (accept tape)) ∧
      ((∀ f : F[X], f.degree < cutoff → n ≤ denominator * Nat.card {x : F |
        BinaryField.fieldOfBits B (reply (data, BinaryField.fieldBits B x)) ≠ f.eval x}) →
        bound.toReal ≤ ((BitString.uniformList (reedSolomonTapeBudget w)).toOuterMeasure
          {seed | accept seed = false}).toReal) := by
  intro w F B n denominator subcheck verdict bound
  let table := BinaryField.powerMulTable (p.modulusTail ++ [true])
  let basis := List.ofFn (BinaryField.fieldBits B ∘ B)
  let accept (tape : List Bool) :=
    reedSolomonPairedLeafDecision data original shifted table
      (reedSolomonEncodedOnTapePlan w table basis tape) (n / 8 - cutoff) reply
  have haccept : verdict = PMF.pure ∘ accept := by
    funext tape
    have h := run_reedSolomonEncodedOracleCheckOnTapePaired_eq_pure
      data original shifted w table basis tape (n / 8 - cutoff) reply
    exact (congrArg ProbComp.eval h).trans (ProbComp.eval_pure _)
  refine ⟨accept, congrFun haccept, fun hfar => ?_⟩
  rw [show {seed | accept seed = false} = accept ⁻¹' ({false} : Set Bool) from rfl,
    ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton, PMF.map, ← haccept]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  by_contra! hsmall
  obtain ⟨f, hf, herror⟩ := exists_polynomial_close_of_canonicalPairedRejection hw hmod
    data original shifted reply (by dsimp [denominator]; omega) hsmall
  exact (not_lt_of_ge (hfar f (hf.trans_le (by exact_mod_cast min_le_left cutoff (n / 8))))) herror

private theorem exists_affineComparisonAndQuotient {K : Type*} [Field K] {k d : ℕ}
    (constraint : MvPolynomial (Fin (k + 1)) K) (scale offset : Fin k → K)
    (H : Finset K) (hH : H.Nonempty) (labeling : K[X]) (hlabel : labeling.natDegree ≤ H.card - 1)
    (haddress : constraint.degreeOf (Fin.last k) ≤ H.card - 1)
    (hanswer : ∀ i : Fin k, constraint.degreeOf i.castSucc ≤ d)
    (hzero : ∀ x ∈ H, affineConstraintEval constraint scale offset labeling.eval x = 0) :
    ∃ comparison quotient : K[X], quotient.degree < (k * d * (H.card - 1) : ℕ) ∧
      (∀ x, comparison.eval x = affineConstraintEval constraint scale offset labeling.eval x) ∧
      ∀ x, comparison.eval x = (Lagrange.nodal H id).eval x * quotient.eval x := by
  classical
  obtain ⟨comparison, hdegree, heval⟩ :=
    exists_affineConstraintComposition constraint labeling scale offset
  have hvanishing :
      comparison.eval ∈ Code.vanishingReedSolomon id H (k * d * (H.card - 1) + H.card) :=
    Code.mem_vanishingReedSolomon.mpr ⟨comparison,
      Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by
        have hs : ∑ i : Fin k, constraint.degreeOf i.castSucc ≤ k * d := by
          simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hanswer i
        have := Nat.mul_le_mul hs hlabel
        have := hH.card_pos
        omega)),
      fun x hx => (heval x).trans (hzero x hx), rfl⟩
  obtain ⟨word, hword, heq⟩ := Code.mem_vanishingReedSolomon_iff_quotient.mp hvanishing
  obtain ⟨quotient, hquotient, rfl⟩ := Code.mem_reedSolomon.mp (Nat.add_sub_cancel _ _ ▸ hword)
  exact ⟨comparison, quotient, hquotient, heval, fun x => (congrFun heq x).symm⟩

section

variable {α : Type} (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α)

local notation "p" => prepare a
local notation "answerBound" => answerDegree a
local notation "g" => polyOfBits (BinaryAffineVerifierInput.modulusTail p ++ [true])
local notation "F" => AdjoinRoot g
local notation "B" => BinaryField.modulusBasis (BinaryAffineVerifierInput.modulusTail p)

private theorem run_canonicalPairedVerifier_eq [fieldFact : Fact (Irreducible g)]
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool)
    (hroots : ((p).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).Nodup) :
    let h := ((p).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).toFinset.card
    (binaryAffineCanonicalPairedReedSolomonRandomCheck prepare answerDegree a).run
      (fun q => pure (reply q)) =
      (binaryAffineRandomCheck (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ())))
        (fun _ : Unit => canonicalPreparation p)
        (canonicalPairedSubcheck p (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true)) h)
        (canonicalPairedSubcheck p (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
          (.inr (.inr (.inr true))) ((p).slots.length * answerBound * (h - 1))) ()).run
            (fun q => pure (reply q)) := by
  intro h
  let _ : Fact (Irreducible (polyOfBits ((canonicalPreparation p).modulusTail ++ [true]))) :=
    fieldFact
  have hrootCount : h = (p).roots.length :=
    (List.toFinset_card_of_nodup hroots).trans (List.length_map _)
  simp only [binaryAffineCanonicalPairedReedSolomonRandomCheck,
    binaryAffinePairedReedSolomonRandomCheck, Function.comp_def, canonicalPairedSubcheck]
  rw [run_binaryAffineRandomCheck _ _ _ (fun x => canonicalPreparation (prepare x))
      _ _ a reply (by exact hroots),
    run_binaryAffineRandomCheck _ _ _ (fun _ : Unit => canonicalPreparation p)
      _ _ () reply (by exact hroots)]
  simp only [pairedLabelingCheck, pairedQuotientCheck, pairedReedSolomonSubcheck,
    reedSolomonSubcheck, canonicalBasisWords, canonicalLabelingExponent, canonicalQuotientExponent,
    listSingles_eq_basisWords B, ← hrootCount, nativeCutoff,
    ← BinaryField.natCard_adjoinRoot_append_true (p).modulusTail, Function.comp_def]

/-- For a nonempty set of vanishing points and a satisfying labeling polynomial of degree
at most `|H| - 1`, there is a fixed oracle that makes the canonical paired affine verifier
accept with probability one. The two target cutoffs must fit the native cutoff. The oracle
supplies the labeling, composed constraint polynomial, nodal quotient, and the two proof pairs. -/
theorem binaryAffineCanonicalPairedReedSolomonRandomCheck_complete
    [fieldFact : Fact (Irreducible g)]
    (hmod : (p).modulusTail ++ [true] = BinaryField.modulusBits (p).modulusTail.length)
    (constraint : MvPolynomial (Fin ((p).slots.length + 1)) F)
    (hconstraint : @BinaryField.polynomialOfTerms F _ _ _ B (p).terms =
      MvPolynomial.rename Fin.val constraint)
    (hroots : ((p).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).Nodup)
    (labeling : F[X]) :
    let k := (p).slots.length
    let H := ((p).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).toFinset
    let scale (i : Fin k) := AdjoinRoot.mk g (polyOfBits (p).slots[i.val].scale)
    let offset (i : Fin k) := AdjoinRoot.mk g (polyOfBits (p).slots[i.val].offset)
    H.Nonempty → labeling.natDegree ≤ H.card - 1 →
    constraint.degreeOf (Fin.last k) ≤ H.card - 1 →
    (∀ i : Fin k, constraint.degreeOf i.castSucc ≤ answerBound) →
    H.card ≤ Nat.card F / 8 → k * answerBound * (H.card - 1) ≤ Nat.card F / 8 →
    (∀ x ∈ H, affineConstraintEval constraint scale offset labeling.eval x = 0) →
    ∃ reply : AffineProximityWordOp Bool Bool × List Bool → List Bool,
      ProbComp.eval ((binaryAffineCanonicalPairedReedSolomonRandomCheck prepare answerDegree a).run
        (fun q => pure (reply q))) = PMF.pure true := by
  intro k H scale offset hH hlabel haddress hanswer hlabelCutoff hquotientCutoff hzero
  classical
  have hlabelDegree : labeling.degree < (H.card : ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by have := hH.card_pos; omega))
  obtain ⟨comparison, quotient, hquotientDegree, heval, hproduct⟩ :=
    exists_affineComparisonAndQuotient constraint scale offset H hH labeling hlabel
      haddress hanswer hzero
  have hw : 2 ≤ (p).modulusTail.length := by
    rw [BinaryField.natCard_adjoinRoot_append_true] at hlabelCutoff
    by_contra! hwidth
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ hwidth)
    have := hH.card_pos
    omega
  let answer (f : F[X]) (addr : List Bool) :=
    BinaryField.fieldBits B (f.eval (BinaryField.fieldOfBits B addr))
  have hanswerEval (f : F[X]) (x : F) :
      BinaryField.fieldOfBits B (answer f (BinaryField.fieldBits B x)) = f.eval x := by
    simp only [answer, BinaryField.fieldOfBits_fieldBits]
  obtain ⟨labelReply, hlabelData, hlabelProof⟩ := exists_proofs_canonicalPairedCheck_of_degree_lt
    hw hmod (.inl (.inl ()) : PairedChannel) (.inl (.inr false)) (.inl (.inr true))
    (by decide) (by decide) (by decide) hlabelCutoff labeling hlabelDegree
    (answer labeling) (hanswerEval labeling)
  obtain ⟨quotientReply, hquotientData, hquotientProof⟩ :=
    exists_proofs_canonicalPairedCheck_of_degree_lt hw hmod (.inr (.inr (.inl ())) : PairedChannel)
      (.inr (.inr (.inr false))) (.inr (.inr (.inr true))) (by decide) (by decide) (by decide)
      hquotientCutoff quotient hquotientDegree (answer quotient) (hanswerEval quotient)
  let reply : PairedChannel × List Bool → List Bool := fun
    | (.inl (.inl ()), addr) => answer labeling addr
    | (.inl (.inr bit), addr) => labelReply (.inl (.inr bit), addr)
    | (.inr (.inl ()), addr) => answer comparison addr
    | (.inr (.inr (.inl ())), addr) => answer quotient addr
    | (.inr (.inr (.inr bit)), addr) => quotientReply (.inr (.inr (.inr bit)), addr)
  let prepared := canonicalPreparation p
  let _ : Fact (Irreducible (polyOfBits (prepared.modulusTail ++ [true]))) := fieldFact
  refine ⟨reply, ?_⟩
  rw [run_canonicalPairedVerifier_eq prepare answerDegree a reply hroots]
  refine (eval_run_binaryAffineRandomCheck_of_subcheck_agreement (.inl (.inl ())) (.inr (.inl ()))
    (.inr (.inr (.inl ()))) (fun _ : Unit => prepared)
    (canonicalPairedSubcheck p (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true)) H.card)
    (canonicalPairedSubcheck p (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
      (.inr (.inr (.inr true))) (k * answerBound * (H.card - 1))) () constraint hconstraint hroots
    reply (fun _ => true) (fun _ => true)
    (fun tape htape => hlabelProof reply (fun addr => (hlabelData addr).symm)
      (fun _ => rfl) (fun _ => rfl) tape htape)
    (fun tape htape => hquotientProof reply (fun addr => (hquotientData addr).symm)
      (fun _ => rfl) (fun _ => rfl) tape htape)).trans ?_
  refine (congrArg (PMF.map · _) (funext fun seed => ?_)).trans (PMF.map_const _ true)
  simp only [prepared, canonicalPreparation, reply, Function.const_apply, affineProximityCheck,
    vanishingReedSolomonCheck, Bool.true_and, id_eq, Bool.and_eq_true]
  refine ⟨decide_eq_true ?_, decide_eq_true ?_⟩
  · erw [hanswerEval, hanswerEval]
    exact hproduct _
  · erw [hanswerEval, funext (hanswerEval labeling)]
    exact heval _

/-- For the canonical modulus and the full power basis, the paired affine verifier rejects
an unsatisfiable constraint system with probability at least
`1 / ((200 + 10 * slots) * factor)`, where `factor` is the Reed–Solomon soundness
factor. The affine degree budgets determine the monomial exponents. Both Reed–Solomon pairs
use uniform prefixes of the same tape and their own proof channels. All tape widths and basis
words are computed from the modulus width. This applies the
consistency argument of [BenSassonSudan2008], §3.3.1 to the canonical word verifier. -/
theorem binaryAffineCanonicalPairedReedSolomonRandomCheck_rejection_ge
    [fieldFact : Fact (Irreducible g)]
    (hw : 2 ≤ (p).modulusTail.length)
    (hmod : (p).modulusTail ++ [true] = BinaryField.modulusBits (p).modulusTail.length)
    (constraint : MvPolynomial (Fin ((p).slots.length + 1)) F)
    (hconstraint : @BinaryField.polynomialOfTerms F _ _ _ B (p).terms =
      MvPolynomial.rename Fin.val constraint)
    (hroots : ((p).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).Nodup)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    let k := (p).slots.length
    let H := ((p).roots.map (AdjoinRoot.mk g ∘ polyOfBits)).toFinset
    let scale (i : Fin k) := AdjoinRoot.mk g (polyOfBits (p).slots[i.val].scale)
    let offset (i : Fin k) := AdjoinRoot.mk g (polyOfBits (p).slots[i.val].offset)
    let bound := (1 : ℝ≥0∞) / (((200 + 10 * k : ℕ) : ℝ≥0∞) *
      (880 : ℝ≥0∞) ^ Nat.clog 2 ((p).modulusTail.length - 5))
    (∀ i, scale i ≠ 0) →
    constraint.degreeOf (Fin.last k) ≤ H.card - 1 →
    (∀ i : Fin k, constraint.degreeOf i.castSucc ≤ answerBound) →
    100 * ((k * answerBound + 1) * (H.card - 1)) < Nat.card F →
    (∀ f : F[X], f.natDegree ≤ H.card - 1 →
      ∃ x ∈ H, affineConstraintEval constraint scale offset f.eval x ≠ 0) →
    bound ≤ (ProbComp.eval ((binaryAffineCanonicalPairedReedSolomonRandomCheck
      prepare answerDegree a).run (fun q => pure (reply q)))) false := by
  intro k H scale offset bound hscale haddress hanswer hfield hunsat
  classical
  let _ : Finite F := Finite.of_equiv _ (B).equivFun.toEquiv.symm
  let fieldFintype : Fintype F := Fintype.ofFinite F
  let prepared := canonicalPreparation p
  let _ : Fact (Irreducible (polyOfBits (prepared.modulusTail ++ [true]))) := fieldFact
  rw [run_canonicalPairedVerifier_eq prepare answerDegree a reply hroots]
  obtain ⟨labelAccept, hlabelLaw, hlabelBound⟩ := exists_affinePairedSubcheck_accept
    hw hmod (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true)) reply H.card
  obtain ⟨quotientAccept, hquotientLaw, hquotientBound⟩ := exists_affinePairedSubcheck_accept
    hw hmod (.inr (.inr (.inl ()))) (.inr (.inr (.inr false))) (.inr (.inr (.inr true))) reply
    (k * answerBound * (H.card - 1))
  have hmain := @binaryAffineRandomCheck_rejection_ge_of_subcheck_agreement _ Unit
    (.inl (.inl ())) (.inr (.inl ())) (.inr (.inr (.inl ()))) (fun _ => prepared)
    (canonicalPairedSubcheck p (.inl (.inl ())) (.inl (.inr false)) (.inl (.inr true)) H.card)
    (canonicalPairedSubcheck p (.inr (.inr (.inl ()))) (.inr (.inr (.inr false)))
      (.inr (.inr (.inr true))) (k * answerBound * (H.card - 1))) () fieldFact fieldFintype
    answerBound bound.toReal bound.toReal constraint hconstraint hroots le_rfl reply
    labelAccept quotientAccept (fun tape _ => hlabelLaw tape) (fun tape _ => hquotientLaw tape)
    hscale haddress hanswer (Nat.card_eq_fintype_card (α := F) ▸ hfield) hunsat
  have hboundLe : bound ≤ (1 : ℝ≥0∞) / 200 := ENNReal.div_le_div_left
    ((show (200 : ℝ≥0∞) ≤ ((200 + 10 * k : ℕ) : ℝ≥0∞) by
        exact_mod_cast Nat.le_add_right 200 _).trans
      (le_mul_of_one_le_right zero_le (one_le_pow₀ (by norm_num)))) 1
  have hbound : bound.toReal ≤ (1 / 200 : ℝ) := by
    simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] using
      ENNReal.toReal_mono (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)) hboundLe
  rw [min_eq_left hbound, min_self] at hmain
  have hrej := hmain
    (fun hfar => hlabelBound fun f hf => by
      rw [natCard_ne_eq_hammingDist, Nat.card_eq_fintype_card]
      exact (hfar f.eval (Code.eval_mem_reedSolomon id hf)).le.trans
        (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))
    (fun hfar => hquotientBound fun f hf => by
      rw [natCard_ne_eq_hammingDist, Nat.card_eq_fintype_card]
      have hf' : (1 / 200 : ℝ) ≤ (hammingDist _ f.eval : ℝ) / Fintype.card F :=
        hfar f.eval (Code.eval_mem_reedSolomon id hf)
      rw [le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hf'
      have hq : Fintype.card F ≤ 200 * hammingDist _ f.eval := Nat.cast_le (α := ℝ).mp (by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        simpa [← mul_assoc] using mul_le_mul_of_nonneg_left hf' (by norm_num : (0 : ℝ) ≤ 200))
      exact hq.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  rw [Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton] at hrej
  exact (ENNReal.toReal_le_toReal
    (ne_top_of_le_ne_top (ENNReal.div_ne_top ENNReal.one_ne_top (by norm_num)) hboundLe)
    (PMF.apply_ne_top _ _)).mp hrej

end

end Cslib.PCP
