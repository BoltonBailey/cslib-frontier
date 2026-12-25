/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.ReedSolomonEncodedPath
public import CslibFrontier.Computability.PCP.ReedSolomonLeafCheck
public import CslibFrontier.Computability.Probabilistic.Oracle.Time.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.Time
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Languages.Probabilistic.Oracle.BinaryQueryCover
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.PMF.Bind

/-!
# The assembled encoded additive Reed–Solomon verifier

Sample an encoded path, compile the requests for its leaf and run the leaf membership test.
External queries distinguish the input word from proof data by their Boolean tag. The reader
uses at most the supplied coordinate width from each reply.

The program is strict oracle PPT in the supplied unary width, multiplication table and root
basis. For an explicit binary modulus and basis words, `ReedSolomonModulusInput.verify`
computes the table from the modulus and uses its coefficient count minus one as the width.
For a modulus with `w + 1` coefficients and at most `w` basis words of length at most `w`,
the realizing machine halts within a polynomial in `w`. For `k` root basis words, the
verifier program draws at most `k + 4 * Nat.clog 2 (k - 5)` private bits and issues at most 64
external queries. The program bounds apply to arbitrary encodings and replies.
A single finite address set covers the proof channel across all runs. A table of fixed-width
replies on just those addresses preserves the decision distribution for every fixed input word.
For root ranks at most seven, the decision distribution agrees with the codec-backed
`reedSolomonFunctionOracleCheck` against every fixed function oracle. For any input codeword,
a fixed proof gives perfect completeness. For arbitrary fixed replies, the rejection
probability bounds the decoded input's relative distance to the code up to a rank-dependent
factor. At every rank, the decision distribution agrees with the field-valued check
that carries the ordered basis along each branch and supplies a symbol at each legal
proof cell. The comparison with the codec-backed verifier's global basis assignment
above rank seven remains open in #10719.

## Main definitions

* `reedSolomonEncodedOracleCheck`: sample, compile and check a leaf through a function oracle.
* `reedSolomonEncodedOracleCheckOnTape`: use a supplied tape for the traversal before checking.
* `reedSolomonEncodedOracleCheckOnTapeShifted`: test a monomial multiple using bounded data
  replies and a proof for the multiplied word.
* `reedSolomonEncodedOracleCheckOnTapePaired`: test the original word and its multiple on
  one tape, with a separate proof channel for each.
* `reedSolomonEncodedOnTapePlan`: precompute the terminal queries and reply routing.
* `reedSolomonPairedLeafDecision`: decide both tests from a precomputed plan and fixed replies.

## Main results

* `isOraclePPTOn_reedSolomonEncodedOracleCheck`: strict multitape oracle time.
* `isOraclePPTOn_reedSolomonEncodedOracleCheckOnTape`: strict multitape oracle time with a
  supplied tape.
* `isOraclePPTOn_reedSolomonEncodedOracleCheckOnTapeShifted`: strict oracle time in the binary
  exponent and the other supplied inputs.
* `isOraclePPTOn_reedSolomonEncodedOracleCheckOnTapePaired`: strict oracle time for both tests.
* `run_reedSolomonEncodedOracleCheckOnTapeShifted`: fixed-reply agreement with the verifier
  on the multiplied field word.
* `run_reedSolomonEncodedOracleCheckOnTapePaired_eq_pure`: the oracle run agrees with the
  deterministic leaf decision on fixed replies.
* `isCostBounded_reedSolomonEncodedOracleCheck`: separate charges for coins and external calls.
* `isCostBounded_reedSolomonEncodedOracleCheckOnTapePaired`: the external calls of the two
  fixed-tape subchecks.
* `exists_proofAddresses_reedSolomonEncodedOracleCheck`: a bounded cover of proof addresses.
* `exists_proofTable_reedSolomonEncodedOracleCheck`: bounded proof storage preserving fixed runs.
* `run_reedSolomonEncodedOracleCheck_of_small`: terminal membership of the decoded input word.
* `run_reedSolomonEncodedOracleCheck_eq_functionOracleCheck_of_small`: terminal-root agreement.
* `eval_run_reedSolomonEncodedOracleCheck_of_large`: decision law after one descent.
* `eval_run_reedSolomonEncodedOracleCheck_eq_onTape`: averaging fixed-tape checks
  recovers the randomized verifier.
* `eval_run_reedSolomonEncodedOracleCheck_eq_functionOracleCheck_of_finrank_le_seven`: agreement
  through the first recursive rank.
* `eval_run_reedSolomonEncodedOracleCheck_eq_structuredRandomCheck`: agreement at every rank
  with the field-valued verifier on the decoded structured proof.
* `exists_proof_reedSolomonEncodedOracleCheck_of_mem`: perfect completeness.
* `exists_proofs_canonicalPairedCheck_of_degree_lt`: the full-field completeness law in the
  quotient field used by affine decoding.
* `exists_reedSolomon_close_of_encoded_rejection`: quantitative soundness.
* `exists_reedSolomon_close_of_paired_rejection`: smaller-cutoff distance from the original and
  multiplied checks.
* `exists_polynomial_close_of_canonicalPairedRejection`: proximity in the full quotient field
  used by affine decoding.
* `ReedSolomonModulusInput.exists_canonicalVerifier_bounds`: one uniform implementation
  with the field-symbol, encoded resource and correctness guarantees.
-/

public section

namespace Cslib.PCP

open Probability Turing.MultiTapeTM
open scoped Polynomial

private abbrev encodedPathPlan (width : ℕ) (table : List (List (List Bool)))
    (path : ReedSolomonEncodedPath) : ReedSolomonLeafRequestPlan :=
  ReedSolomonLeafRequestPlan.ofPathFrames width table path.frames path.basis

/-- Compile the fixed tape's terminal query and routing plan without reading any replies. -/
def reedSolomonEncodedOnTapePlan (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (tape : List Bool) : ReedSolomonLeafRequestPlan :=
  encodedPathPlan width table ((replayReedSolomonEncodedPath width table parent).run tape).1

private theorem width_reedSolomonEncodedOnTapePlan (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool) :
    (reedSolomonEncodedOnTapePlan width table parent tape).width = width :=
  ReedSolomonLeafRequestPlan.width_ofPathFrames width table _ _

/-- The terminal predicate needs at most 64 evaluation rows for any tape. -/
theorem length_rows_reedSolomonEncodedOnTapePlan_le (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool) :
    (reedSolomonEncodedOnTapePlan width table parent tape).rows.length ≤ 64 :=
  ReedSolomonLeafRequestPlan.length_rows_ofPathFrames_le width table _ _

private def checkEncodedPath (width : ℕ) (table : List (List (List Bool)))
    (path : ReedSolomonEncodedPath) : FunctionOracleComp Bool Bool :=
  reedSolomonLeafOracleCheck table (encodedPathPlan width table path)

/-- Sample the path before querying, then compile and check the sampled leaf. False request
tags read the input word and true tags read the proof. -/
noncomputable def reedSolomonEncodedOracleCheck (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) : FunctionOracleComp Bool Bool := do
  let path ← ProbOracleComp.sample (sampleReedSolomonEncodedPath width table parent)
  checkEncodedPath width table path

/-- Replay the traversal from the supplied tape, then read and check the selected leaf.
False request tags read the input word and true tags read the proof. -/
def reedSolomonEncodedOracleCheckOnTape (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (tape : List Bool) : FunctionOracleComp Bool Bool :=
  checkEncodedPath width table ((replayReedSolomonEncodedPath width table parent).run tape).1

private def routedReedSolomonReply {Op : Type} (inputChannel proofChannel : Op)
    (width : ℕ) (transform : List Bool → List Bool → List Bool) (q : Bool × List Bool) :
    FunctionOracleComp Op (List Bool) :=
  if q.1 then List.take width <$> ProbOracleComp.query (proofChannel, q.2)
  else transform q.2 <$> (List.take width <$> ProbOracleComp.query (inputChannel, q.2))

private def checkEncodedOnTapeWithTransform {Op : Type} (inputChannel proofChannel : Op)
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (transform : List Bool → List Bool → List Bool) : FunctionOracleComp Op Bool :=
  ProbOracleComp.simulate (routedReedSolomonReply inputChannel proofChannel width transform)
    (reedSolomonEncodedOracleCheckOnTape width table parent tape)

/-- Use the supplied channels for input and proof requests from the fixed-tape verifier.
Each forwarded request keeps its payload and consumes at most `width` bits of the reply. -/
def reedSolomonEncodedOracleCheckOnTapeWithChannels {Op : Type} (inputChannel proofChannel : Op)
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool) :
    FunctionOracleComp Op Bool :=
  checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent tape (fun _ r => r)

private def powerShiftWord (width : ℕ) (table : List (List (List Bool))) (exponent : ℕ)
    (address value : List Bool) : List Bool :=
  (BinaryField.fieldMul table (BinaryField.powerWordBinary table address exponent) value).take width

open ComputableInPolyTime in
private theorem computableInPolyTime_powerShiftWord {I : Type} {enc : I ↪ List Bool}
    {width : I → ℕ} {table : I → List (List (List Bool))} {exponent : I → ℕ}
    (hwidth : ComputableInPolyTime width enc encUnary)
    (htable : ComputableInPolyTime table enc BinaryField.encTable)
    (hexponent : ComputableInPolyTime exponent enc encNat) :
    ComputableInPolyTime (fun p => powerShiftWord (width p.1.1) (table p.1.1)
      (exponent p.1.1) p.1.2 p.2) (encProd (encProd enc encBits) encBits) encBits := by
  have hinput := fst' (fst' (id' (encIn := encProd (encProd enc encBits) encBits)))
  have htab := htable.comp hinput
  have hpow := BinaryField.powerWordBinary_polyTime htab (snd' (fst' id')) (hexponent.comp hinput)
  have hmul := BinaryField.computableInPolyTime_fieldMul' htab hpow (snd' id')
  exact bitsTakeWithInput hmul (hwidth.comp hinput)

/-- Test the word obtained by multiplying the value at each data address by that point to the
supplied binary exponent. Proof replies certify this multiplied word. Both reads are capped at
the coordinate width, and the data reply is capped again after multiplication. -/
def reedSolomonEncodedOracleCheckOnTapeShifted {Op : Type} (inputChannel proofChannel : Op)
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (exponent : ℕ) : FunctionOracleComp Op Bool :=
  checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent tape
    (powerShiftWord width table exponent)

/-- Check the original word and its monomial multiple on the same tape. This is the additive
lower-degree construction in the proof of [BenSassonSudan2008], Proposition 6.14, §6.5,
pp. 594–595. Only when the original check accepts does the second check read its proof channel. -/
def reedSolomonEncodedOracleCheckOnTapePaired {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op) (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (exponent : ℕ) : FunctionOracleComp Op Bool := do
  if ← reedSolomonEncodedOracleCheckOnTapeWithChannels inputChannel proofChannel
      width table parent tape then
    reedSolomonEncodedOracleCheckOnTapeShifted inputChannel shiftedProofChannel
      width table parent tape exponent
  else
    return false

private def routeLeafRequests {Op : Type} (inputChannel proofChannel : Op)
    (plan : ReedSolomonLeafRequestPlan) : List (Op × List Bool) :=
  plan.requests.map fun q => (if q.1 then proofChannel else inputChannel, q.2)

/-- Route a prepared leaf's original and shifted requests to their respective channels. -/
def ReedSolomonLeafRequestPlan.pairedRequests {Op : Type} (plan : ReedSolomonLeafRequestPlan)
    (inputChannel proofChannel shiftedProofChannel : Op) : List (Op × List Bool) :=
  routeLeafRequests inputChannel proofChannel plan ++
    routeLeafRequests inputChannel shiftedProofChannel plan

open ComputableInPolyTime in
/-- Routing the leaf plan uses polynomial time in its encoded request list. -/
theorem ReedSolomonLeafRequestPlan.computableInPolyTime_pairedRequests {Op : Type}
    (encOp : Op ↪ List Bool) (inputChannel proofChannel shiftedProofChannel : Op) :
    ComputableInPolyTime
      (fun p : ReedSolomonLeafRequestPlan =>
        p.pairedRequests inputChannel proofChannel shiftedProofChannel)
      ReedSolomonLeafRequestPlan.enc (encList (encProd encOp encBits)) := by
  have hroute (channel : Op) :
      ComputableInPolyTime (routeLeafRequests inputChannel channel) ReedSolomonLeafRequestPlan.enc
        (encList (encProd encOp encBits)) :=
    (map ((ComputableInPolyTime.ite (fst encBool encBits)
      (const channel) (const inputChannel)).prod (snd encBool encBits))).comp
        (ReedSolomonLeafRequestPlan.enc_requests_polyTime id')
  exact listAppend' (hroute proofChannel) (hroute shiftedProofChannel)

/-- The requests of both fixed-tape Reed–Solomon tests, in original-test then shifted-test
order. It includes the shifted requests even when the original test rejects. -/
def reedSolomonEncodedPairedRequests {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op)
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool) :
    List (Op × List Bool) :=
  (reedSolomonEncodedOnTapePlan width table parent tape).pairedRequests
    inputChannel proofChannel shiftedProofChannel

/-- Routing the prepared leaf gives the original ordered requests of the two tape tests. -/
theorem reedSolomonEncodedPairedRequests_eq_pairedRequests {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op)
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool) :
    reedSolomonEncodedPairedRequests inputChannel proofChannel shiftedProofChannel
        width table parent tape =
      (reedSolomonEncodedOnTapePlan width table parent tape).pairedRequests
        inputChannel proofChannel shiftedProofChannel := by
  rw [reedSolomonEncodedPairedRequests]

private theorem queriesSatisfy_checkEncodedOnTapeWithTransform {Op : Type}
    (inputChannel proofChannel : Op) (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (tape : List Bool) (transform : List Bool → List Bool → List Bool) :
    (checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent tape
      transform).QueriesSatisfy (· ∈ routeLeafRequests inputChannel proofChannel
        (encodedPathPlan width table
          ((replayReedSolomonEncodedPath width table parent).run tape).1)) := by
  unfold checkEncodedOnTapeWithTransform reedSolomonEncodedOracleCheckOnTape checkEncodedPath
  refine ProbOracleComp.QueriesSatisfy.simulate (queriesSatisfy_reedSolomonLeafOracleCheck _ _) ?_
  rintro ⟨tag, address⟩ hq
  have hm : (if tag then proofChannel else inputChannel, address) ∈
      routeLeafRequests inputChannel proofChannel _ := List.mem_map_of_mem hq
  cases tag <;> simp only [routedReedSolomonReply, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
      ((OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query hm))
  · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (ProbOracleComp.QueriesSatisfy.query hm)

/-- The paired fixed-tape tests only query the listed addresses, independently of replies. -/
theorem queriesSatisfy_reedSolomonEncodedOracleCheckOnTapePaired {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op) (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (exponent : ℕ) :
    (reedSolomonEncodedOracleCheckOnTapePaired inputChannel proofChannel shiftedProofChannel
      width table parent tape exponent).QueriesSatisfy
      (· ∈ reedSolomonEncodedPairedRequests inputChannel proofChannel shiftedProofChannel
        width table parent tape) := by
  unfold reedSolomonEncodedOracleCheckOnTapePaired reedSolomonEncodedPairedRequests
    ReedSolomonLeafRequestPlan.pairedRequests
    reedSolomonEncodedOracleCheckOnTapeWithChannels reedSolomonEncodedOracleCheckOnTapeShifted
  refine OracleComp.QueriesSatisfy.bind
    ((queriesSatisfy_checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent
      tape (fun _ r => r)).mono fun _ hq => List.mem_append_left _ hq) ?_
  intro accept
  cases accept
  · exact OracleComp.QueriesSatisfy.pure _
  · exact (queriesSatisfy_checkEncodedOnTapeWithTransform inputChannel shiftedProofChannel width
      table parent tape (powerShiftWord width table exponent)).mono fun _ hq =>
        List.mem_append_right _ hq

/-- Each test contributes at most 64 requests, even for malformed inputs. -/
theorem length_reedSolomonEncodedPairedRequests_le {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op) (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool) :
    (reedSolomonEncodedPairedRequests inputChannel proofChannel shiftedProofChannel
      width table parent tape).length ≤ 128 := by
  let path := ((replayReedSolomonEncodedPath width table parent).run tape).1
  have h := ReedSolomonLeafRequestPlan.length_requests_ofPathFrames_le
    width table path.frames path.basis
  simpa only [reedSolomonEncodedPairedRequests, ReedSolomonLeafRequestPlan.pairedRequests,
    reedSolomonEncodedOnTapePlan, routeLeafRequests, List.length_append, List.length_map] using
    Nat.add_le_add h h

private theorem run_checkEncodedOnTapeWithTransform {Op : Type} (inputChannel proofChannel : Op)
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (transform : List Bool → List Bool → List Bool) (reply : Op × List Bool → List Bool) :
    (checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent tape
      transform).run (fun q => pure (reply q)) =
    (reedSolomonEncodedOracleCheckOnTape width table parent tape).run (fun q => pure
      (if q.1 then (reply (proofChannel, q.2)).take width
        else transform q.2 ((reply (inputChannel, q.2)).take width))) := by
  rw [checkEncodedOnTapeWithTransform, ProbOracleComp.run_simulate]
  congr 1
  funext q
  obtain ⟨tag, address⟩ := q
  cases tag <;> simp [routedReedSolomonReply]

private theorem run_checkEncodedOnTapeWithTransform_take {Op : Type}
    (inputChannel proofChannel : Op) (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (tape : List Bool) (transform : List Bool → List Bool → List Bool)
    (reply : Op × List Bool → List Bool) :
    (checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent tape
      transform).run (fun q => pure ((reply q).take width)) =
    (checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent tape
      transform).run (fun q => pure (reply q)) := by
  simp only [run_checkEncodedOnTapeWithTransform, List.take_take, min_self]

/-- Both fixed-tape tests use only the supplied width of each reply. -/
theorem run_reedSolomonEncodedOracleCheckOnTapePaired_take {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op) (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (exponent : ℕ) (reply : Op × List Bool → List Bool) :
    let check := reedSolomonEncodedOracleCheckOnTapePaired inputChannel proofChannel
      shiftedProofChannel width table parent tape exponent
    check.run (fun q => pure ((reply q).take width)) = check.run (fun q => pure (reply q)) := by
  simp only [reedSolomonEncodedOracleCheckOnTapePaired, ProbOracleComp.run_bind,
    reedSolomonEncodedOracleCheckOnTapeWithChannels, run_checkEncodedOnTapeWithTransform_take]
  congr 1
  funext accepts
  cases accepts
  · rfl
  · exact run_checkEncodedOnTapeWithTransform_take inputChannel shiftedProofChannel width
      table parent tape (powerShiftWord width table exponent) reply

/-- Running with named channels has the same decision as the Boolean-tagged verifier with
each reply taken from its corresponding channel. -/
theorem run_reedSolomonEncodedOracleCheckOnTapeWithChannels {Op : Type}
    (inputChannel proofChannel : Op) (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (tape : List Bool) (reply : Op × List Bool → List Bool) :
    (reedSolomonEncodedOracleCheckOnTapeWithChannels inputChannel proofChannel
      width table parent tape).run (fun q => pure (reply q)) =
    (reedSolomonEncodedOracleCheckOnTape width table parent tape).run
      (fun q => pure (reply (if q.1 then proofChannel else inputChannel, q.2))) := by
  simp only [reedSolomonEncodedOracleCheckOnTapeWithChannels, run_checkEncodedOnTapeWithTransform,
    reedSolomonEncodedOracleCheckOnTape, checkEncodedPath]
  apply run_reedSolomonLeafOracleCheck_congr
  rintro ⟨tag, address⟩ _
  rw [ReedSolomonLeafRequestPlan.width_ofPathFrames]
  cases tag <;> simp only [Bool.false_eq_true, ite_false, ite_true, BitString.ofList_take]

/-- On fixed replies the shifted checker tests the field word multiplied by `X ^ exponent`.
Proof replies are read from the channel for the multiplied word. -/
theorem run_reedSolomonEncodedOracleCheckOnTapeShifted {Op F : Type} [Field F] [Algebra (ZMod 2) F]
    {width : ℕ} {B : Module.Basis (Fin width) (ZMod 2) F} {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable B table) (hone : BinaryField.fieldOfBits B [true] = 1)
    (inputChannel proofChannel : Op) (parent : List (List Bool)) (tape : List Bool)
    (exponent : ℕ) (reply : Op × List Bool → List Bool) :
    (reedSolomonEncodedOracleCheckOnTapeShifted inputChannel proofChannel width table parent tape
      exponent).run (fun q => pure (reply q)) =
    (reedSolomonEncodedOracleCheckOnTape width table parent tape).run (fun q => pure
      (if q.1 then reply (proofChannel, q.2) else BinaryField.fieldBits B
        (BinaryField.fieldOfBits B q.2 ^ exponent * BinaryField.fieldOfBits B
          (reply (inputChannel, q.2))))) := by
  simp only [reedSolomonEncodedOracleCheckOnTapeShifted, run_checkEncodedOnTapeWithTransform,
    reedSolomonEncodedOracleCheckOnTape, checkEncodedPath]
  apply run_reedSolomonLeafOracleCheck_congr
  rintro ⟨tag, address⟩ _
  rw [ReedSolomonLeafRequestPlan.width_ofPathFrames]
  cases tag
  · simp only [Bool.false_eq_true, ite_false]
    apply (BinaryField.basisEquivBits B).symm.injective
    simp only [BinaryField.basisEquivBits_symm_apply]
    change BinaryField.fieldOfBits B _ = BinaryField.fieldOfBits B _
    rw [powerShiftWord, BinaryField.fieldOfBits_take, BinaryField.fieldOfBits_fieldMul htable,
      BinaryField.fieldOfBits_powerWordBinary_of_isMulTable htable hone,
      BinaryField.fieldOfBits_take, BinaryField.fieldOfBits_fieldBits]
  · simp only [ite_true, BitString.ofList_take]

private def routedLeafDecision {Op : Type} (inputChannel proofChannel : Op)
    (table : List (List (List Bool))) (plan : ReedSolomonLeafRequestPlan)
    (transform : List Bool → List Bool → List Bool) (reply : Op × List Bool → List Bool) : Bool :=
  reedSolomonLeafCheck table plan.width (plan.assemble (plan.requests.map fun q =>
    if q.1 then (reply (proofChannel, q.2)).take plan.width
    else transform q.2 ((reply (inputChannel, q.2)).take plan.width)))

/-- Evaluate the original and shifted Reed–Solomon checks on fixed replies using only the
precomputed leaf plan, multiplication table and shift exponent. -/
def reedSolomonPairedLeafDecision {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op) (table : List (List (List Bool)))
    (plan : ReedSolomonLeafRequestPlan) (exponent : ℕ)
    (reply : Op × List Bool → List Bool) : Bool :=
  routedLeafDecision inputChannel proofChannel table plan (fun _ word => word) reply &&
    routedLeafDecision inputChannel shiftedProofChannel table plan
      (powerShiftWord plan.width table exponent) reply

open ComputableInPolyTime in
private theorem computableInPolyTime_routedLeafDecision {I Op : Type} {enc : I ↪ List Bool}
    {encOp : Op ↪ List Bool} (inputChannel proofChannel : Op)
    {table : I → List (List (List Bool))} {plan : I → ReedSolomonLeafRequestPlan}
    {transform : I → List Bool → List Bool → List Bool}
    {reply : I → Op × List Bool → List Bool}
    (htable : ComputableInPolyTime table enc BinaryField.encTable)
    (hplan : ComputableInPolyTime plan enc ReedSolomonLeafRequestPlan.enc)
    (htransform : ComputableInPolyTime (fun p => transform p.1.1 p.1.2 p.2)
      (encProd (encProd enc encBits) encBits) encBits)
    (hreply : ComputableInPolyTime (fun p => reply p.1 p.2)
      (encProd enc (encProd encOp encBits)) encBits) :
    ComputableInPolyTime (fun a => routedLeafDecision inputChannel proofChannel
      (table a) (plan a) (transform a) (reply a)) enc encBool := by
  let encRequest := encProd encBool encBits
  have hwidth := ReedSolomonLeafRequestPlan.enc_width_polyTime hplan
  have hread (op : Op) : ComputableInPolyTime
      (fun p : I × (Bool × List Bool) =>
        (reply p.1 (op, p.2.2)).take (plan p.1).width) (encProd enc encRequest) encBits :=
    bitsTakeWithInput
      (hreply.comp ((fst enc encRequest).prod ((const op).prod (snd enc encRequest).snd')))
      (hwidth.comp (fst enc encRequest))
  have hviews : ComputableInPolyTime
      (fun a => (plan a).requests.map fun q =>
        if q.1 then (reply a (proofChannel, q.2)).take (plan a).width
        else transform a q.2 ((reply a (inputChannel, q.2)).take (plan a).width))
      enc (encList encBits) :=
    mapWith (ComputableInPolyTime.ite (snd enc encRequest).fst' (hread proofChannel)
      (htransform.comp (((fst enc encRequest).prod (snd enc encRequest).snd').prod
        (hread inputChannel)))) id' (ReedSolomonLeafRequestPlan.enc_requests_polyTime hplan)
  exact computableInPolyTime_reedSolomonLeafCheck htable hwidth
    (ReedSolomonLeafRequestPlan.computableInPolyTime_assemble.comp (hplan.prod hviews))

open ComputableInPolyTime in
/-- Evaluate the two prepared leaf tests in polynomial time when replies are obtained
from an encoded polynomial-time lookup. -/
theorem computableInPolyTime_reedSolomonPairedLeafDecision {I Op : Type}
    {enc : I ↪ List Bool} {encOp : Op ↪ List Bool}
    (inputChannel proofChannel shiftedProofChannel : Op)
    {table : I → List (List (List Bool))} {plan : I → ReedSolomonLeafRequestPlan}
    {exponent : I → ℕ} {reply : I → Op × List Bool → List Bool}
    (htable : ComputableInPolyTime table enc BinaryField.encTable)
    (hplan : ComputableInPolyTime plan enc ReedSolomonLeafRequestPlan.enc)
    (hexponent : ComputableInPolyTime exponent enc encNat)
    (hreply : ComputableInPolyTime (fun p => reply p.1 p.2)
      (encProd enc (encProd encOp encBits)) encBits) :
    ComputableInPolyTime (fun a => reedSolomonPairedLeafDecision inputChannel proofChannel
      shiftedProofChannel (table a) (plan a) (exponent a) (reply a)) enc encBool := by
  have hwidth := ReedSolomonLeafRequestPlan.enc_width_polyTime hplan
  exact bool_and' (computableInPolyTime_routedLeafDecision inputChannel proofChannel
    htable hplan (snd _ _) hreply)
    (computableInPolyTime_routedLeafDecision inputChannel shiftedProofChannel htable hplan
      (computableInPolyTime_powerShiftWord hwidth htable hexponent) hreply)

private theorem run_reedSolomonEncodedOracleCheckOnTape_eq_assemble (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (reply : Bool × List Bool → List Bool) :
    let plan := reedSolomonEncodedOnTapePlan width table parent tape
    (reedSolomonEncodedOracleCheckOnTape width table parent tape).run (fun q => pure (reply q)) =
      pure (reedSolomonLeafCheck table plan.width (plan.assemble (plan.requests.map reply))) :=
  run_reedSolomonLeafOracleCheck_eq_assemble table _ reply

private theorem run_checkEncodedOnTapeWithTransform_eq_pure {Op : Type}
    (inputChannel proofChannel : Op) (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) (tape : List Bool) (transform : List Bool → List Bool → List Bool)
    (reply : Op × List Bool → List Bool) :
    (checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent tape
      transform).run (fun q => pure (reply q)) =
      pure (routedLeafDecision inputChannel proofChannel table
        (reedSolomonEncodedOnTapePlan width table parent tape) transform reply) := by
  simp only [run_checkEncodedOnTapeWithTransform,
    run_reedSolomonEncodedOracleCheckOnTape_eq_assemble, routedLeafDecision,
    width_reedSolomonEncodedOnTapePlan]

/-- With fixed oracle replies, the paired check returns the decision of the tape's
precomputed leaf plan. This holds for arbitrary tables, tapes and reply lengths. -/
theorem run_reedSolomonEncodedOracleCheckOnTapePaired_eq_pure {Op : Type}
    (inputChannel proofChannel shiftedProofChannel : Op) (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (exponent : ℕ) (reply : Op × List Bool → List Bool) :
    (reedSolomonEncodedOracleCheckOnTapePaired inputChannel proofChannel
      shiftedProofChannel width table parent tape exponent).run (fun q => pure (reply q)) =
      pure (reedSolomonPairedLeafDecision inputChannel proofChannel shiftedProofChannel table
        (reedSolomonEncodedOnTapePlan width table parent tape) exponent reply) := by
  simp only [reedSolomonEncodedOracleCheckOnTapePaired,
    reedSolomonEncodedOracleCheckOnTapeWithChannels, ProbOracleComp.run_bind,
    run_checkEncodedOnTapeWithTransform_eq_pure, pure_bind, reedSolomonPairedLeafDecision,
    width_reedSolomonEncodedOnTapePlan]
  cases routedLeafDecision inputChannel proofChannel table
    (reedSolomonEncodedOnTapePlan width table parent tape) (fun _ word => word) reply
  · rfl
  · exact run_checkEncodedOnTapeWithTransform_eq_pure inputChannel shiftedProofChannel
      width table parent tape (powerShiftWord width table exponent) reply

/-- With fixed replies, sampling a tape of the coin budget for the fixed-tape verifier
recovers the randomized verifier's outcome law. -/
theorem eval_run_reedSolomonEncodedOracleCheck_eq_onTape (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool))
    (reply : Bool × List Bool → List Bool) :
    ProbComp.eval ((reedSolomonEncodedOracleCheck width table parent).run
      (fun q => pure (reply q))) =
      (BitString.uniformList (reedSolomonTapeBudget parent.length)).bind
        (fun tape => ProbComp.eval ((reedSolomonEncodedOracleCheckOnTape width table parent
          tape).run (fun q => pure (reply q)))) := by
  simp only [reedSolomonEncodedOracleCheck, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, eval_sampleReedSolomonEncodedPath_eq_replay, PMF.bind_map,
    reedSolomonEncodedOracleCheckOnTape]
  rfl

open Classical in
/-- At a terminal basis, the assembled verifier decides membership of the decoded input
word in the Reed–Solomon code on that domain. -/
theorem run_reedSolomonEncodedOracleCheck_of_small {w k : ℕ} (hw : 2 ≤ w) (hk : k ≤ 6)
    {tab : List (List (List Bool))}
    (htab : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) tab)
    {L : Submodule (ZMod 2) (BinaryField w)} (b : Module.Basis (Fin k) (ZMod 2) L)
    (reply : Bool × List Bool → List Bool) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (b i).val)
    let word := fun z : L => BinaryField.fieldOfBits B
      (reply (false, List.ofFn (BinaryField.basisEquivBits B z.val)))
    (reedSolomonEncodedOracleCheck w tab parent).run (fun a => pure (reply a)) =
      pure (decide (word ∈ Code.reedSolomon Subtype.val (Nat.card L / 8))) := by
  intro B parent word
  have hlength : parent.length ≤ 6 := by simpa only [parent, List.length_ofFn] using hk
  rw [reedSolomonEncodedOracleCheck, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    sampleReedSolomonEncodedPath_of_small _ _ hlength, pure_bind]
  exact run_reedSolomonLeafOracleCheck_ofPathFrames_nil hw hk htab b reply

/-- On a root of dimension at most six, the encoded and codec-backed verifiers have the
same run against any fixed word replies. Both stop immediately at the root and check its word. -/
theorem run_reedSolomonEncodedOracleCheck_eq_functionOracleCheck_of_small {w : ℕ} (hw : 2 ≤ w)
    {tab : List (List (List Bool))}
    (htab : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) tab)
    (bases : ReedSolomonBases (BinaryField w)) (L : Submodule (ZMod 2) (BinaryField w))
    (hsmall : Module.finrank (ZMod 2) L ≤ 6) (reply : Bool × List Bool → List Bool) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (bases L i).val)
    (reedSolomonEncodedOracleCheck w tab parent).run (fun a => pure (reply a)) =
      (reedSolomonFunctionOracleCheck B bases L).run (fun a => pure (reply a)) := by
  intro B parent
  have hlength : parent.length ≤ 6 := by simpa only [parent, List.length_ofFn] using hsmall
  rw [reedSolomonEncodedOracleCheck, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    sampleReedSolomonEncodedPath_of_small _ _ hlength, pure_bind,
    run_reedSolomonFunctionOracleCheck, AdditiveReedSolomonPath.sampler, dite_eq_left hsmall,
        pure_bind]
  have hleaf := run_reedSolomonLeafOracleCheck_ofPathFrames hw htab
    (AdditiveReedSolomonPath.leaf (bases := bases) hsmall) (bases L) reply
  dsimp only at hleaf
  rwa [AdditiveReedSolomonPath.requestFrames_leaf] at hleaf

/-- At a nonterminal root, the decision law is one sampled descent followed by a fresh
encoded check on that child. The child oracle routes each request through the sampled frame.
This holds for arbitrary fixed replies and raw basis and multiplication words. -/
theorem eval_run_reedSolomonEncodedOracleCheck_of_large (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) (hlarge : 6 < parent.length)
    (reply : Bool × List Bool → List Bool) :
    ProbComp.eval ((reedSolomonEncodedOracleCheck width table parent).run
      (fun a => pure (reply a))) =
      (ProbComp.eval (sampleReedSolomonPathStep width table parent)).bind fun step =>
        ProbComp.eval ((reedSolomonEncodedOracleCheck width table step.child).run
          (fun a => pure (reply (reedSolomonPullbackRequest table
            step.frame.parent step.frame.row step.frame.choice a)))) := by
  simp only [reedSolomonEncodedOracleCheck, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbComp.eval_bind, eval_sampleReedSolomonEncodedPath_of_large _ _ _ hlarge,
    PMF.bind_bind, PMF.bind_map]
  refine congrArg _ (funext fun step => congrArg _ (funext fun path => ?_))
  exact congrArg ProbComp.eval
    (run_reedSolomonLeafOracleCheck_ofPathFrames_cons width table step.frame
      path.frames path.basis reply)

open Module in
private theorem eval_run_reedSolomonEncodedOracleCheck_of_split
    {F : Type} [Field F] [Algebra (ZMod 2) F] [FiniteDimensional (ZMod 2) F]
    {w k : ℕ} (B : Basis (Fin w) (ZMod 2) F) {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable B table) {L : Submodule (ZMod 2) F}
    (b : Basis (Fin k) (ZMod 2) L) (hk : 7 ≤ k) (reply : Bool × List Bool → List Bool) :
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ b) (by omega)
    let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
    let parent := List.ofFn (encode ∘ Subtype.val ∘ b)
    letI : Finite F := Module.finite_of_finite (ZMod 2)
    letI := Fintype.ofFinite split.rowLabels
    letI := Fintype.ofFinite split.columnLabels
    ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
      (fun q => pure (reply q))) =
        (Probability.PMF.uniformOfFintype Bool).bind fun row =>
          if row then (Probability.PMF.uniformOfFintype split.rowLabels).bind fun label =>
            ProbComp.eval ((reedSolomonEncodedOracleCheck w table
              (reedSolomonRowBasisWords parent (encode label.val))).run
              (fun q => pure (reply (reedSolomonPullbackRequest table parent true
                (encode label.val) q))))
          else (Probability.PMF.uniformOfFintype split.columnLabels).bind fun label =>
            ProbComp.eval ((reedSolomonEncodedOracleCheck w table
              (reedSolomonColumnBasisWords table parent)).run
              (fun q => pure (reply (reedSolomonPullbackRequest table parent false
                (encode label.val) q)))) := by
  intro split encode parent
  let : Finite F := Module.finite_of_finite (ZMod 2)
  have hlarge : 6 < parent.length :=
    (List.length_ofFn (f := encode ∘ Subtype.val ∘ b)).symm ▸ hk
  have hv := b.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  rw [eval_run_reedSolomonEncodedOracleCheck_of_large _ _ _ hlarge,
    show ProbComp.eval (sampleReedSolomonPathStep w table parent) = _
      from eval_sampleReedSolomonPathStep_of_basis B htable _ hv hk,
    PMF.bind_bind, ProbComp.eval_uniform]
  refine congrArg _ (funext fun row => ?_)
  cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true,
    @AdditiveReedSolomonPath.eval_uniformBasisBits _ _ _ _ (Fintype.ofFinite _) _,
    PMF.bind_map] <;> rfl

private theorem computableInPolyTime_encodedPathPlan {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {path : γ → ReedSolomonEncodedPath}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hpath : ComputableInPolyTime path input ReedSolomonEncodedPath.enc) :
    ComputableInPolyTime (fun x => encodedPathPlan (width x) (table x) (path x))
      input ReedSolomonLeafRequestPlan.enc :=
  ReedSolomonLeafRequestPlan.computableInPolyTime_ofPathFrames hwidth htable
      (ReedSolomonEncodedPath.enc_frames_polyTime hpath)
      (ReedSolomonEncodedPath.enc_basis_polyTime hpath)

/-- Computing the leaf plan takes polynomial time in the encoded width, table, basis and tape. -/
theorem computableInPolyTime_reedSolomonEncodedOnTapePlan {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    {tape : γ → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (htape : ComputableInPolyTime tape input encBits) :
    ComputableInPolyTime (fun x => reedSolomonEncodedOnTapePlan (width x) (table x)
      (parent x) (tape x)) input ReedSolomonLeafRequestPlan.enc :=
  computableInPolyTime_encodedPathPlan hwidth htable
    (computableInPolyTime_replayReedSolomonEncodedPath hwidth htable hparent htape).fst'

/-- The entire check is strict oracle PPT. The input preparation computes the unary width,
table and root basis, and every external reply is processed at the supplied width. -/
theorem isOraclePPTOn_reedSolomonEncodedOracleCheck {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits)) :
    IsOraclePPTOn input encBool
      (fun x => reedSolomonEncodedOracleCheck (width x) (table x) (parent x)) :=
  (isPPTOn_sampleReedSolomonEncodedPath hwidth htable hparent).isOraclePPTOn.bind_with
    (isOraclePPTOn_reedSolomonLeafOracleCheck (htable.comp (ComputableInPolyTime.fst _ _))
      (computableInPolyTime_encodedPathPlan (hwidth.comp (ComputableInPolyTime.fst _ _))
        (htable.comp (ComputableInPolyTime.fst _ _)) (ComputableInPolyTime.snd _ _)))

/-- The fixed-tape verifier is strict oracle PPT in the prepared unary width, table, framed
root basis and tape. The certificate permits arbitrary encodings and tape lengths. -/
theorem isOraclePPTOn_reedSolomonEncodedOracleCheckOnTape {γ : Type} {input : γ ↪ List Bool}
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    {tape : γ → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (htape : ComputableInPolyTime tape input encBits) :
    IsOraclePPTOn input encBool
      (fun x => reedSolomonEncodedOracleCheckOnTape (width x) (table x) (parent x) (tape x)) :=
  isOraclePPTOn_reedSolomonLeafOracleCheck htable
    (computableInPolyTime_reedSolomonEncodedOnTapePlan hwidth htable hparent htape)

private theorem isOraclePPTOn_checkEncodedOnTapeWithTransform {Op γ : Type}
    [DecidableEq Op] [Finite Op] {input : γ ↪ List Bool} (inputChannel proofChannel : Op)
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    {tape : γ → List Bool} {transform : γ → List Bool → List Bool → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (htape : ComputableInPolyTime tape input encBits)
    (htransform : ComputableInPolyTime (fun p => transform p.1.1 p.1.2 p.2)
      (encProd (encProd input encBits) encBits) encBits) :
    IsOraclePPTOn input encBool (fun x => checkEncodedOnTapeWithTransform
      inputChannel proofChannel (width x) (table x) (parent x) (tape x) (transform x)) := by
  open ComputableInPolyTime in
  have hreq := snd' (snd' (id' (encIn := encProd input (encProd encBool encBits))))
  have hlim := hwidth.comp (fst input (encProd encBool encBits))
  have htr : ComputableInPolyTime (fun pair : (γ × Bool × List Bool) × List Bool =>
      transform pair.1.1 pair.1.2.2 pair.2)
      (encProd (encProd input (encProd encBool encBits)) encBits) encBits :=
    htransform.comp (((fst' (fst' id')).prod (snd' (snd' (fst' id')))).prod (snd' id'))
  exact (isOraclePPTOn_reedSolomonEncodedOracleCheckOnTape hwidth htable hparent
    htape).isOraclePPTOn_simulate (operationEncoding := encBool)
    (handler := fun x => routedReedSolomonReply inputChannel proofChannel (width x) (transform x))
    (prepare := id) .id'
    (IsOraclePPTOn.cond (fst' (snd' id')) (IsOraclePPTOn.query_take proofChannel hreq hlim)
      ((IsOraclePPTOn.query_take inputChannel hreq hlim).map_with
        (f := fun p r => transform p.1 p.2.2 r) htr))

/-- Bounded routing to named channels preserves the strict oracle-PPT certificate. -/
theorem isOraclePPTOn_reedSolomonEncodedOracleCheckOnTapeWithChannels {Op γ : Type}
    [DecidableEq Op] [Finite Op] {input : γ ↪ List Bool} (inputChannel proofChannel : Op)
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    {tape : γ → List Bool}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (htape : ComputableInPolyTime tape input encBits) :
    IsOraclePPTOn input encBool (fun x => reedSolomonEncodedOracleCheckOnTapeWithChannels
      inputChannel proofChannel (width x) (table x) (parent x) (tape x)) :=
  isOraclePPTOn_checkEncodedOnTapeWithTransform inputChannel proofChannel
    hwidth htable hparent htape (.snd _ _)

/-- The shifted checker is strict oracle PPT in the unary width, table, framed basis, tape and
binary exponent. The bound holds for arbitrary supplied tables and replies. -/
theorem isOraclePPTOn_reedSolomonEncodedOracleCheckOnTapeShifted {Op γ : Type}
    [DecidableEq Op] [Finite Op] {input : γ ↪ List Bool} (inputChannel proofChannel : Op)
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    {tape : γ → List Bool} {exponent : γ → ℕ}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (htape : ComputableInPolyTime tape input encBits)
    (hexponent : ComputableInPolyTime exponent input encNat) :
    IsOraclePPTOn input encBool (fun x => reedSolomonEncodedOracleCheckOnTapeShifted
      inputChannel proofChannel (width x) (table x) (parent x) (tape x) (exponent x)) :=
  isOraclePPTOn_checkEncodedOnTapeWithTransform inputChannel proofChannel
    hwidth htable hparent htape (computableInPolyTime_powerShiftWord hwidth htable hexponent)

/-- The paired checker is strict oracle PPT in the same prepared inputs as the shifted check. -/
theorem isOraclePPTOn_reedSolomonEncodedOracleCheckOnTapePaired {Op γ : Type}
    [DecidableEq Op] [Finite Op] {input : γ ↪ List Bool}
    (inputChannel proofChannel shiftedProofChannel : Op)
    {width : γ → ℕ} {table : γ → List (List (List Bool))} {parent : γ → List (List Bool)}
    {tape : γ → List Bool} {exponent : γ → ℕ}
    (hwidth : ComputableInPolyTime width input encUnary)
    (htable : ComputableInPolyTime table input BinaryField.encTable)
    (hparent : ComputableInPolyTime parent input (encList encBits))
    (htape : ComputableInPolyTime tape input encBits)
    (hexponent : ComputableInPolyTime exponent input encNat) :
    IsOraclePPTOn input encBool (fun x => reedSolomonEncodedOracleCheckOnTapePaired inputChannel
      proofChannel shiftedProofChannel (width x) (table x) (parent x) (tape x) (exponent x)) :=
  (isOraclePPTOn_reedSolomonEncodedOracleCheckOnTapeWithChannels inputChannel proofChannel
    hwidth htable hparent htape).bind_with
    (IsOraclePPTOn.cond (ComputableInPolyTime.snd _ _)
      ((isOraclePPTOn_reedSolomonEncodedOracleCheckOnTapeShifted inputChannel shiftedProofChannel
        hwidth htable hparent htape hexponent).preprocess (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.const false).isOraclePPTOn)

/-- Explicit binary modulus coefficients and ordered evaluation-domain basis words. -/
structure ReedSolomonModulusInput where
  /-- Modulus coefficients in increasing degree order, including the leading one. -/
  modulus : List Bool
  /-- Ordered basis vectors in power-basis coordinates. -/
  basisWords : List (List Bool)

namespace ReedSolomonModulusInput

/-- The framed binary modulus followed by the framed list of basis words. -/
enc_structure enc : ReedSolomonModulusInput where
  modulus : encBits, basisWords : (encList encBits)

/-- Compute the table from the supplied modulus, then run the encoded verifier. -/
noncomputable def verify (input : ReedSolomonModulusInput) : FunctionOracleComp Bool Bool :=
  reedSolomonEncodedOracleCheck (input.modulus.length - 1)
    (BinaryField.powerMulTable input.modulus) input.basisWords

/-- Supplying the canonical modulus gives the verifier for `BinaryField w`. -/
theorem verify_modulusBits {w : ℕ} (hw : w ≠ 0) (basisWords : List (List Bool)) :
    (⟨BinaryField.modulusBits w, basisWords⟩ : ReedSolomonModulusInput).verify =
      reedSolomonEncodedOracleCheck w (BinaryField.fieldTable w) basisWords := by
  rw [verify, BinaryField.fieldTable]
  simp only [BinaryField.length_modulusBits hw, Nat.add_sub_cancel]

/-- The verifier is strict oracle PPT on binary modulus and basis words. The
machine computes the power-basis table directly from the explicit coefficients. -/
theorem isOraclePPTOn_verify : IsOraclePPTOn enc encBool verify := by
  have hmod := enc_modulus_polyTime (ComputableInPolyTime.id' (encIn := enc))
  exact isOraclePPTOn_reedSolomonEncodedOracleCheck
    (ComputableInPolyTime.unary_sub' (ComputableInPolyTime.length_bits_comp hmod)
      (ComputableInPolyTime.const 1))
    (BinaryField.computableInPolyTime_powerMulTable.comp hmod)
    (enc_basisWords_polyTime ComputableInPolyTime.id')

end ReedSolomonModulusInput

private theorem isCostBounded_checkEncodedPath (coinCost : ℕ → ℕ) (queryCost : ℕ)
    (width : ℕ) (table : List (List (List Bool))) (path : ReedSolomonEncodedPath) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (checkEncodedPath width table path) (64 * queryCost) := by
  let plan := ReedSolomonLeafRequestPlan.ofPathFrames width table path.frames path.basis
  have hrequests :=
    ReedSolomonLeafRequestPlan.length_requests_ofPathFrames_le width table path.frames path.basis
  exact (isCostBounded_reedSolomonLeafOracleCheck table plan coinCost queryCost).mono
    (Nat.mul_le_mul_right _ hrequests)

private theorem isCostBounded_checkEncodedOnTapeWithTransform {Op : Type}
    (coinCost : ℕ → ℕ) (queryCost : ℕ) (inputChannel proofChannel : Op)
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (transform : List Bool → List Bool → List Bool) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (checkEncodedOnTapeWithTransform inputChannel proofChannel width table parent tape transform)
      (64 * queryCost) := by
  unfold checkEncodedOnTapeWithTransform reedSolomonEncodedOracleCheckOnTape
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => queryCost) (fun q => ?_)
    (isCostBounded_checkEncodedPath coinCost queryCost width table _)
  unfold routedReedSolomonReply
  split <;> simp only [OracleComp.isCostBounded_map_iff, ProbOracleComp.query] <;>
    exact OracleComp.IsCostBounded.query (Sum.inr _)

/-- A fixed-tape paired check draws no private samples and issues at most 128 word queries,
64 for each of the original and shifted words. -/
theorem isCostBounded_reedSolomonEncodedOracleCheckOnTapePaired {Op : Type}
    (coinCost : ℕ → ℕ) (queryCost : ℕ) (inputChannel proofChannel shiftedProofChannel : Op)
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool)) (tape : List Bool)
    (exponent : ℕ) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (reedSolomonEncodedOracleCheckOnTapePaired inputChannel proofChannel shiftedProofChannel
        width table parent tape exponent) (128 * queryCost) := by
  unfold reedSolomonEncodedOracleCheckOnTapePaired
  rw [show 128 * queryCost = 64 * queryCost + 64 * queryCost by omega]
  refine (isCostBounded_checkEncodedOnTapeWithTransform coinCost queryCost inputChannel
    proofChannel width table parent tape (fun _ r => r)).bind fun accepted => ?_
  cases accepted
  · exact .pure _ _
  · exact isCostBounded_checkEncodedOnTapeWithTransform coinCost queryCost inputChannel
      shiftedProofChannel width table parent tape (powerShiftWord width table exponent)

/-- On every possible execution, charge at most the path sampler's binary draws and 64
external calls. Each external call is charged uniformly. -/
theorem isCostBounded_reedSolomonEncodedOracleCheck (coinCost : ℕ → ℕ) (queryCost : ℕ)
    (width : ℕ) (table : List (List (List Bool))) (parent : List (List Bool)) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (reedSolomonEncodedOracleCheck width table parent)
      (reedSolomonTapeBudget parent.length * coinCost 1 + 64 * queryCost) := by
  unfold reedSolomonEncodedOracleCheck
  rw [ProbOracleComp.sample_eq_liftLeft]
  refine ((isCostBounded_sampleReedSolomonEncodedPath coinCost width table parent).liftLeft
    (fun _ => le_rfl)).bind fun path => ?_
  exact isCostBounded_checkEncodedPath coinCost queryCost width table path

namespace ReedSolomonModulusInput

private theorem length_enc_add_one_le (input : ReedSolomonModulusInput) {w : ℕ}
    (hmodulus : input.modulus.length = w + 1) (hrank : input.basisWords.length ≤ w)
    (hwords : ∀ word ∈ input.basisWords, word.length ≤ w) :
    (enc input).length + 1 ≤ 4 * (w + 1) ^ 2 := by
  have hsize := length_encList_le_mul encBits hrank
    (fun word hw => by simpa only [encBits_apply] using hwords word hw)
  change (encProd encBits (encList encBits) (input.modulus, input.basisWords)).length + 1 ≤ _
  rw [length_encProd, encBits_apply, hmodulus, sq]
  dsimp only
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at hsize
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

/-- One intrinsically halting machine realizes the verifier. The verifier program
has a bound of 64 external queries. If the modulus has `w + 1` coefficients and the
input has at most `w` basis words of length at most `w`, the machine's time is polynomial
in `w`. -/
theorem exists_width_timeAndQueries_verify :
    ∃ (t : ReedSolomonModulusInput → ℕ) (c d : ℕ),
      ComputesOracleInTimeAndQueriesOn enc encBool t (fun _ => 64) verify ∧
        ∀ (input : ReedSolomonModulusInput) (w : ℕ),
          input.modulus.length = w + 1 → input.basisWords.length ≤ w →
          (∀ word ∈ input.basisWords, word.length ≤ w) →
          t input ≤ c * (w + 1) ^ d := by
  obtain ⟨t, hpoly, htime⟩ :=
    isOraclePPTOn_iff_exists_polyBounded_computesOracleInTimeOn.mp isOraclePPTOn_verify
  obtain ⟨c, d, hclock⟩ := hpoly.exists_le
  refine ⟨t, c * 4 ^ d, 2 * d, ⟨htime, ?_⟩, ?_⟩
  · intro input
    unfold verify
    simpa only [Nat.mul_zero, Nat.mul_one, Nat.zero_add] using
      isCostBounded_reedSolomonEncodedOracleCheck (fun _ => 0) 1
        (input.modulus.length - 1) (BinaryField.powerMulTable input.modulus) input.basisWords
  · intro input w hmodulus hrank hwords
    refine (hclock input).trans ?_
    calc
      _ ≤ c * (4 * (w + 1) ^ 2) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left
          (length_enc_add_one_le input hmodulus hrank hwords) d)
      _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc]

end ReedSolomonModulusInput

/-- All proof requests of the encoded program lie in a single set of at most
`64 * 2 ^ reedSolomonTapeBudget k` addresses, where `k` is the root basis length.
Storing one reply word of the supplied width per address gives the corresponding bit bound. -/
theorem exists_proofAddresses_reedSolomonEncodedOracleCheck (width : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool)) :
    ∃ cells : Finset (List Bool),
      cells.card ≤ 64 * 2 ^ (reedSolomonTapeBudget parent.length) ∧
      (reedSolomonEncodedOracleCheck width table parent).QueriesSatisfy
        (fun q => q.1 = true → q.2 ∈ cells) := by
  classical
  let sampler := sampleReedSolomonEncodedPath width table parent
  have hbits : sampler.IsQueryBounded (reedSolomonTapeBudget parent.length) := by
    simpa only [Nat.mul_one] using
      isCostBounded_sampleReedSolomonEncodedPath (fun _ => 1) width table parent
  have hbinary : OracleComp.QueriesSatisfy (· = 1) sampler := by
    simpa only [OracleComp.QueriesSatisfy, ite_true, Nat.mul_zero] using
      isCostBounded_sampleReedSolomonEncodedPath
        (fun q => @ite ℕ (q = 1) (Classical.propDecidable _) 0 1) width table parent
  let plan (path : ReedSolomonEncodedPath) :=
    ReedSolomonLeafRequestPlan.ofPathFrames width table path.frames path.basis
  obtain ⟨cover, hcard, hcover⟩ := ProbOracleComp.exists_finset_query_cover_sample_bind
    (count := 64) hbits hbinary (fun path => (plan path).requests.toFinset)
    (fun path _ => (List.toFinset_card_le _).trans
      (ReedSolomonLeafRequestPlan.length_requests_ofPathFrames_le
        width table path.frames path.basis))
    (fun path _ => (queriesSatisfy_reedSolomonLeafOracleCheck table (plan path)).mono
      fun _ h => List.mem_toFinset.mpr h)
  let proofRequests := cover.filter fun q => q.1 = true
  let cells := proofRequests.image Prod.snd
  refine ⟨cells, Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans hcard), ?_⟩
  exact hcover.mono fun q hq htag =>
    Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mpr ⟨hq, htag⟩)

private theorem run_encodedOracleCheck_congr (width : ℕ) (table : List (List (List Bool)))
    (parent : List (List Bool)) {left right : Bool × List Bool → List Bool}
    (h : ∀ q, BitString.ofList width (left q) = BitString.ofList width (right q)) :
    (reedSolomonEncodedOracleCheck width table parent).run (fun q => pure (left q)) =
      (reedSolomonEncodedOracleCheck width table parent).run (fun q => pure (right q)) := by
  simp only [reedSolomonEncodedOracleCheck, ProbOracleComp.run_bind, ProbOracleComp.run_sample]
  refine congrArg _ (funext fun path => run_reedSolomonLeafOracleCheck_congr _ _ fun q _ => ?_)
  rw [ReedSolomonLeafRequestPlan.width_ofPathFrames]
  exact h q

/-- A single bounded address set covers every proof request. A table of fixed-width replies
on this same set, with an empty default outside it, preserves the run for every fixed input
oracle, including when the original proof replies are shorter or longer than the width. -/
theorem exists_proofTable_reedSolomonEncodedOracleCheck (width : ℕ)
    (multiplication : List (List (List Bool))) (parent : List (List Bool)) :
    ∃ cells : Finset (List Bool),
      cells.card ≤ 64 * 2 ^ (reedSolomonTapeBudget parent.length) ∧
      (reedSolomonEncodedOracleCheck width multiplication parent).QueriesSatisfy
        (fun q => q.1 = true → q.2 ∈ cells) ∧
      ∀ proofReply : List Bool → List Bool, ∃ table : cells → BitString width,
        ∀ inputReply : List Bool → List Bool,
          (reedSolomonEncodedOracleCheck width multiplication parent).run
              (fun q => pure (if q.1 then proofReply q.2 else inputReply q.2)) =
            (reedSolomonEncodedOracleCheck width multiplication parent).run
              (fun q => pure (if q.1 then
                if h : q.2 ∈ cells then List.ofFn (table ⟨q.2, h⟩) else []
              else inputReply q.2)) := by
  classical
  obtain ⟨cells, hcard, hcover⟩ :=
    exists_proofAddresses_reedSolomonEncodedOracleCheck width multiplication parent
  refine ⟨cells, hcard, hcover, fun proofReply => ?_⟩
  let table (address : cells) := BitString.ofList width (proofReply address.val)
  refine ⟨table, fun inputReply => ?_⟩
  let program := reedSolomonEncodedOracleCheck width multiplication parent
  let normalize (reply : Bool × List Bool → List Bool) (q : Bool × List Bool) :=
    List.ofFn (BitString.ofList width (reply q))
  have hnormalize (reply : Bool × List Bool → List Bool) :
      program.run (fun q => pure (reply q)) = program.run (fun q => pure (normalize reply q)) :=
    run_encodedOracleCheck_congr width multiplication parent
      (fun q => (BitString.ofList_ofFn _).symm)
  rw [hnormalize, hnormalize (fun q => if q.1 then
    if h : q.2 ∈ cells then List.ofFn (table ⟨q.2, h⟩) else [] else inputReply q.2)]
  apply OracleComp.QueriesSatisfy.interpret_congr hcover
  rintro (_ | ⟨false | true, address⟩) hq
  · rfl
  · rfl
  · simp [OracleComp.sumHandler, normalize, table, hq rfl]

open Module
open scoped ENNReal

/-- Against any fixed replies, the encoded verifier has the same decision distribution
as the field-valued traversal carrying the ordered basis along each branch. The typed
input and proof replies are obtained by decoding the corresponding tagged word replies. -/
private theorem eval_run_reedSolomonEncodedOracleCheck_eq_basisRandomCheck {w k : ℕ} (hw : 2 ≤ w)
    {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    {L : Submodule (ZMod 2) (BinaryField w)} (basis : Basis (Fin k) (ZMod 2) L)
    (reply : Bool × List Bool → List Bool) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
    let parent := List.ofFn (encode ∘ Subtype.val ∘ basis)
    ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run (fun q => pure (reply q))) =
      reedSolomonBasisRandomCheck basis
        (fun z => BinaryField.fieldOfBits B (reply (false, encode z.val)))
        (fun path x y =>
          BinaryField.fieldOfBits B (reply (reedSolomonProofCellRequest B path x y))) := by
  let B := BinaryField.basis (by omega : w ≠ 0)
  let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
  let decodeWord {S : Submodule (ZMod 2) (BinaryField w)} (answer : Bool × List Bool → List Bool)
      (z : S) := BinaryField.fieldOfBits B (answer (false, encode z.val))
  let decodeProof (answer : Bool × List Bool → List Bool) path x y :=
    BinaryField.fieldOfBits B (answer (reedSolomonProofCellRequest B path x y))
  induction k using Nat.strong_induction_on generalizing L reply with
  | ind k ih =>
    let parent := List.ofFn (encode ∘ Subtype.val ∘ basis)
    change ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
      (fun q => pure (reply q))) =
        reedSolomonBasisRandomCheck basis (decodeWord reply) (decodeProof reply)
    by_cases hsmall : k ≤ 6
    · rw [reedSolomonBasisRandomCheck_of_small basis hsmall]
      exact (congrArg ProbComp.eval
        (run_reedSolomonEncodedOracleCheck_of_small hw hsmall htable basis reply)).trans
        (ProbComp.eval_pure _)
    have hk : 7 ≤ k := by omega
    let split := reedSolomonSplitOfBasis (Subtype.val ∘ basis) (by omega)
    have hcombined := split.combinedTableOfReply_eq_proofCells B L reply
    let pulled := fun row label =>
      reply ∘ reedSolomonPullbackRequest table parent row (encode label)
    have child {d : ℕ} {S : Submodule (ZMod 2) (BinaryField w)} {b : Basis (Fin d) (ZMod 2) S}
        (hd : d < k) (row : Bool) (label : BinaryField w) {childWords : List (List Bool)}
        (hb : childWords = List.ofFn (encode ∘ Subtype.val ∘ b))
        (slice : S → BinaryField w) (hword : decodeWord (pulled row label) = slice) :
        ProbComp.eval ((reedSolomonEncodedOracleCheck w table childWords).run
          (fun q => pure (pulled row label q))) =
          reedSolomonBasisRandomCheck b slice
            (fun path => decodeProof reply ((if row then .inl label else .inr label) :: path)) := by
      rw [hb]
      refine (ih d hd b (pulled row label)).trans (congrArg₂ (reedSolomonBasisRandomCheck b) hword
        (funext fun path => funext fun x => funext fun y =>
          congrArg (BinaryField.fieldOfBits B ∘ reply)
            (reedSolomonPullbackRequest_proofCell B table parent row label path x y)))
    have hv := basis.linearIndependent.map' L.subtype (Submodule.ker_subtype L)
    rw [show ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
      (fun q => pure (reply q))) = _
        from eval_run_reedSolomonEncodedOracleCheck_of_split B htable basis hk reply,
      reedSolomonBasisRandomCheck_of_large basis hk]
    refine congrArg _ (funext fun row => ?_)
    cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      refine congrArg _ (funext fun label => ?_)
    · refine child (d := k - k / 2) (by omega) false label.val
        (reedSolomonColumnBasisWords_of_basis B htable _ hv (by omega)) _ ?_
      exact (fieldOfBits_reedSolomonPullbackRequest_column B htable basis (by omega) reply
        label).trans (by rw [hcombined])
    · refine child (d := k / 2 + 3) (by omega) true label.val
        (reedSolomonRowBasisWords_of_basis B _ hv (by omega) label.val) _ ?_
      exact (fieldOfBits_reedSolomonPullbackRequest_row B htable basis (by omega) reply
        label).trans (by rw [hcombined])

/-- At a root of dimension at most seven, the assembled encoded verifier and the
codec-backed verifier have the same decision distribution for all fixed replies.
A rank-seven root splits into terminal children, where the decision depends only
on the evaluation subspace. The child basis order may therefore differ. -/
theorem eval_run_reedSolomonEncodedOracleCheck_eq_functionOracleCheck_of_finrank_le_seven
    {w : ℕ} (hw : 2 ≤ w) {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    (bases : ReedSolomonBases (BinaryField w)) (L : Submodule (ZMod 2) (BinaryField w))
    (hsmall : finrank (ZMod 2) L ≤ 7) (reply : Bool × List Bool → List Bool) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let parent := List.ofFn fun i => List.ofFn (BinaryField.basisEquivBits B (bases L i).val)
    ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run (fun q => pure (reply q))) =
      ProbComp.eval ((reedSolomonFunctionOracleCheck B bases L).run (fun q => pure (reply q))) := by
  let B := BinaryField.basis (by omega : w ≠ 0)
  let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
  let parent := List.ofFn (encode ∘ Subtype.val ∘ bases L)
  let k := finrank (ZMod 2) L
  change ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
    (fun q => pure (reply q))) =
      ProbComp.eval ((reedSolomonFunctionOracleCheck B bases L).run (fun q => pure (reply q)))
  by_cases hroot : k ≤ 6
  · exact congrArg ProbComp.eval
      (run_reedSolomonEncodedOracleCheck_eq_functionOracleCheck_of_small hw htable bases L hroot
          reply)
  have hk : 7 ≤ k := by omega
  let split := reedSolomonSplitOfSubmodule bases L hk
  have hv := (bases L).linearIndependent.map' L.subtype (Submodule.ker_subtype L)
  have terminal {d : ℕ} {S : Submodule (ZMod 2) (BinaryField w)} (hd : d ≤ 6)
      {child : List (List Bool)} {basis : Basis (Fin d) (ZMod 2) S}
      (answer : Bool × List Bool → List Bool)
      (hbasis : child = List.ofFn (encode ∘ Subtype.val ∘ basis)) :
      ProbComp.eval ((reedSolomonEncodedOracleCheck w table child).run (fun q => pure (answer q))) =
        ProbComp.eval
            ((reedSolomonFunctionOracleCheck B bases S).run (fun q => pure (answer q))) := by
    rw [hbasis]
    have hS : finrank (ZMod 2) S ≤ 6 := by rwa [finrank_eq_card_basis basis, Fintype.card_fin]
    exact congrArg ProbComp.eval
      ((run_reedSolomonEncodedOracleCheck_of_small hw hd htable basis answer).trans
        ((run_reedSolomonEncodedOracleCheck_of_small hw hS htable (bases S) answer).symm.trans
          (run_reedSolomonEncodedOracleCheck_eq_functionOracleCheck_of_small hw htable bases S hS
            answer)))
  rw [show ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
    (fun q => pure (reply q))) = _
      from eval_run_reedSolomonEncodedOracleCheck_of_split B htable (bases L) hk reply,
    eval_run_reedSolomonFunctionOracleCheck_of_large B htable bases L hk reply]
  refine congrArg _ (funext fun row => ?_)
  cases row <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    refine congrArg _ (funext fun label => ?_)
  · exact terminal (S := split.columnSpace) (d := k - k / 2) (by omega) _
      (reedSolomonColumnBasisWords_of_basis B htable _ hv (by omega))
  · exact terminal (S := split.rowSpace label) (d := k / 2 + 3) (by omega) _
      (reedSolomonRowBasisWords_of_basis B _ hv (by omega) label.val)

/-- Reading each legal proof cell and each input coordinate as a field symbol gives
the structured proof and word with the same decision distribution as the encoded verifier. -/
theorem eval_run_reedSolomonEncodedOracleCheck_eq_structuredRandomCheck {w k : ℕ}
    (hw : 2 ≤ w) {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    {L : Submodule (ZMod 2) (BinaryField w)} (basis : Basis (Fin k) (ZMod 2) L)
    (reply : Bool × List Bool → List Bool) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
    let parent := List.ofFn (encode ∘ Subtype.val ∘ basis)
    let word := fun z : L => BinaryField.fieldOfBits B (reply (false, encode z.val))
    let proof : ReedSolomonBasisProof basis := fun path cell =>
      BinaryField.fieldOfBits B (reply (reedSolomonProofCellRequest B path cell.val.1 cell.val.2))
    ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run (fun q => pure (reply q))) =
      proof.randomCheck word := by
  intro B encode parent word proof
  apply (eval_run_reedSolomonEncodedOracleCheck_eq_basisRandomCheck hw htable basis reply).trans
  exact (proof.randomCheck_eq_of_agree word _ (fun _ _ => rfl)).symm

private theorem exists_proofReplies_eval_eq_structuredRandomCheck {w k : ℕ} (hw : 2 ≤ w)
    {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    {L : Submodule (ZMod 2) (BinaryField w)} {basis : Basis (Fin k) (ZMod 2) L}
    (proof : ReedSolomonBasisProof basis) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
    let parent := List.ofFn (encode ∘ Subtype.val ∘ basis)
    ∃ reply : List Bool → List Bool,
      (∀ addr, (reply addr).length ≤ w) ∧
      (∀ path (cell : reedSolomonBasisProofCells basis path),
        reply (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2 =
          encode (proof path cell)) ∧
      (∀ addr,
        (¬ ∃ path, ∃ cell : reedSolomonBasisProofCells basis path,
          addr = (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2) →
        reply addr = []) ∧
      ∀ input : List Bool → List Bool,
        ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
          (fun q => pure (if q.1 then reply q.2 else input q.2))) =
          proof.randomCheck (fun z => BinaryField.fieldOfBits B (input (encode z.val))) := by
  classical
  intro B encode parent
  obtain ⟨raw, hraw⟩ := proof.exists_wordReplies B
  let reply (addr : List Bool) : List Bool :=
    if ∃ path, ∃ cell : reedSolomonBasisProofCells basis path,
        addr = (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2 then
      BinaryField.fieldBits B (BinaryField.fieldOfBits B (raw addr))
    else []
  have hcell : ∀ path (cell : reedSolomonBasisProofCells basis path),
      reply (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2 =
        encode (proof path cell) := by
    intro path cell
    have hmem : ∃ path', ∃ cell' : reedSolomonBasisProofCells basis path',
        (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2 =
          (reedSolomonProofCellRequest B path' cell'.val.1 cell'.val.2).2 :=
      ⟨path, cell, rfl⟩
    simp only [reply, ite_eq_left hmem, hraw path cell]
    rfl
  refine ⟨reply, fun addr => ?_, hcell, fun addr hnot => ite_eq_right hnot, fun input => ?_⟩
  · dsimp only [reply]
    split_ifs
    · rw [BinaryField.length_fieldBits]
    · exact Nat.zero_le w
  · have hdecode : ∀ path (cell : reedSolomonBasisProofCells basis path),
        BinaryField.fieldOfBits B
          (reply (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2) =
            proof path cell := fun path cell => by
      rw [hcell path cell]
      exact BinaryField.fieldOfBits_fieldBits B (proof path cell)
    simpa only [parent, encode, B, reedSolomonProofCellRequest_tag, Bool.false_eq_true, ite_true,
      ite_false, hdecode] using eval_run_reedSolomonEncodedOracleCheck_eq_structuredRandomCheck hw
      htable basis fun q => if q.1 then reply q.2 else input q.2

/-- For an input codeword, a complete structured proof is realized by a fixed proof reply
function supported on its legal cell addresses, with every reply word of length at most `w`.
The encoded verifier accepts with probability one for every input reply function that decodes
to the codeword at its encoded coordinates. -/
theorem exists_proof_reedSolomonEncodedOracleCheck_of_mem {w k : ℕ} (hw : 2 ≤ w)
    {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    {L : Submodule (ZMod 2) (BinaryField w)} (b : Module.Basis (Fin k) (ZMod 2) L)
    {word : L → BinaryField w} (hword : word ∈ Code.reedSolomon Subtype.val (Nat.card L / 8)) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
    let parent := List.ofFn (encode ∘ Subtype.val ∘ b)
    ∃ (structured : ReedSolomonBasisProof b) (proof : List Bool → List Bool),
      structured.randomCheck word = PMF.pure true ∧
      (∀ addr, (proof addr).length ≤ w) ∧
      (∀ path (cell : reedSolomonBasisProofCells b path),
        proof (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2 =
          encode (structured path cell)) ∧
      (∀ addr,
        (¬ ∃ path, ∃ cell : reedSolomonBasisProofCells b path,
          addr = (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2) →
        proof addr = []) ∧
      ∀ input : List Bool → List Bool,
        (∀ z : L, BinaryField.fieldOfBits B (input (encode z.val)) = word z) →
        ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
          (fun q => pure (if q.1 then proof q.2 else input q.2))) = PMF.pure true := by
  intro B encode parent
  obtain ⟨structured, haccept⟩ :=
    ReedSolomonBasisProof.exists_randomCheck_eq_pure_true_of_mem b hword
  obtain ⟨reply, hlen, hcell, hsupp, hreply⟩ :=
    exists_proofReplies_eval_eq_structuredRandomCheck hw htable structured
  exact ⟨structured, reply, haccept, hlen, hcell, hsupp,
    fun input hagree => (hreply input).trans (funext hagree ▸ haccept)⟩

private theorem eval_checkOnTape_eq_pure_true_of_eval_check_eq_pure_true (w : ℕ)
    (table : List (List (List Bool))) (parent : List (List Bool))
    (reply : Bool × List Bool → List Bool) (tape : List Bool)
    (htape : tape.length = reedSolomonTapeBudget parent.length)
    (h : ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
      (fun q => pure (reply q))) = PMF.pure true) :
    ProbComp.eval ((reedSolomonEncodedOracleCheckOnTape w table parent tape).run
      (fun q => pure (reply q))) = PMF.pure true := by
  let plan := reedSolomonEncodedOnTapePlan w table parent tape
  let accept := reedSolomonLeafCheck table plan.width (plan.assemble (plan.requests.map reply))
  have hpoint : ProbComp.eval ((reedSolomonEncodedOracleCheckOnTape w table parent tape).run
      (fun q => pure (reply q))) = PMF.pure accept := by
    rw [run_reedSolomonEncodedOracleCheckOnTape_eq_assemble, ProbComp.eval_pure]
  rw [eval_run_reedSolomonEncodedOracleCheck_eq_onTape] at h
  have hmem : accept ∈ (PMF.pure true).support := by
    rw [← h, PMF.mem_support_bind_iff]
    exact ⟨tape, BitString.mem_support_uniformList_iff.mpr htape, by rw [hpoint]; simp⟩
  rwa [← (PMF.mem_support_pure_iff _ _).mp hmem]

private theorem exists_paired_proofs_of_mem {Op : Type} {w k : ℕ}
    (hw : 2 ≤ w) {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    {L : Submodule (ZMod 2) (BinaryField w)} (basis : Basis (Fin k) (ZMod 2) L)
    (dataChannel proofChannel shiftedProofChannel : Op) (exponent : ℕ)
    {word : L → BinaryField w}
    (hword : word ∈ Code.reedSolomon Subtype.val (Nat.card L / 8 - exponent)) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let encode := BinaryField.fieldBits B
    let parent := List.ofFn (encode ∘ Subtype.val ∘ basis)
    ∃ original shifted : List Bool → List Bool, ∀ (reply : Op × List Bool → List Bool),
      (∀ z : L, BinaryField.fieldOfBits B (reply (dataChannel, encode z.val)) = word z) →
      (∀ addr, reply (proofChannel, addr) = original addr) →
      (∀ addr, reply (shiftedProofChannel, addr) = shifted addr) →
      ∀ tape : List Bool, tape.length = reedSolomonTapeBudget k →
        ProbComp.eval ((reedSolomonEncodedOracleCheckOnTapePaired dataChannel proofChannel
          shiftedProofChannel w table parent tape exponent).run (fun q => pure (reply q))) =
          PMF.pure true := by
  intro B encode parent
  have horiginal : word ∈ Code.reedSolomon Subtype.val (Nat.card L / 8) := by
    obtain ⟨p, hp, rfl⟩ := Code.mem_reedSolomon.mp hword
    exact Code.eval_mem_reedSolomon _ (hp.trans_le (by exact_mod_cast Nat.sub_le _ _))
  have hshifted : (fun z : L => z.val ^ exponent * word z) ∈
      Code.reedSolomon Subtype.val (Nat.card L / 8) := by
    have h := Code.mul_eval_mem_reedSolomon (α := Subtype.val) (k := Nat.card L / 8)
      (g := (Polynomial.X : (BinaryField w)[X]) ^ exponent)
      (by simpa only [Polynomial.natDegree_X_pow] using hword)
    simpa only [Polynomial.eval_pow, Polynomial.eval_X] using h
  obtain ⟨_, original, _, _, _, _, horiginalProof⟩ :=
    exists_proof_reedSolomonEncodedOracleCheck_of_mem hw htable basis horiginal
  obtain ⟨_, shifted, _, _, _, _, hshiftedProof⟩ :=
    exists_proof_reedSolomonEncodedOracleCheck_of_mem hw htable basis hshifted
  refine ⟨original, shifted, fun reply hwordReply hp hs tape htape => ?_⟩
  have htape' : tape.length = reedSolomonTapeBudget parent.length := by
    simpa only [parent, List.length_ofFn] using htape
  have hfirst : ProbComp.eval ((reedSolomonEncodedOracleCheckOnTapeWithChannels dataChannel
      proofChannel w table parent tape).run (fun q => pure (reply q))) = PMF.pure true := by
    rw [run_reedSolomonEncodedOracleCheckOnTapeWithChannels]
    refine eval_checkOnTape_eq_pure_true_of_eval_check_eq_pure_true _ _ _ _ _ htape' ?_
    rw [show (fun q : Bool × List Bool =>
        (pure (reply (if q.1 then proofChannel else dataChannel, q.2)) : ProbComp (List Bool))) =
        fun q => pure (if q.1 then original q.2 else reply (dataChannel, q.2)) from
      funext fun q => by cases q.1 <;> simp [hp]]
    exact horiginalProof (fun addr => reply (dataChannel, addr)) hwordReply
  simp only [reedSolomonEncodedOracleCheckOnTapePaired, ProbOracleComp.run_bind,
    ProbComp.eval_bind, hfirst, PMF.pure_bind, ite_true]
  rw [run_reedSolomonEncodedOracleCheckOnTapeShifted htable
    (BinaryField.fieldOfBits_one (by omega : w ≠ 0))]
  refine eval_checkOnTape_eq_pure_true_of_eval_check_eq_pure_true _ _ _ _ _ htape' ?_
  simp only [hs]
  exact hshiftedProof (fun addr => encode (BinaryField.fieldOfBits B addr ^ exponent *
      BinaryField.fieldOfBits B (reply (dataChannel, addr)))) fun z => by
    change BinaryField.fieldOfBits B (encode (BinaryField.fieldOfBits B (encode z.val) ^ exponent *
      BinaryField.fieldOfBits B (reply (dataChannel, encode z.val)))) = _
    simp only [encode, BinaryField.fieldOfBits_fieldBits, hwordReply]

/-- For every fixed reply function, rejection by the encoded verifier bounds the
decoded input's relative symbol distance to the Reed–Solomon code, up to
`880 ^ Nat.clog 2 (k - 5)` at rank `k`.

The verifier uses `BinaryField w` with `2 ≤ w` and a valid multiplication table.
Each request carries an input or proof tag and a bit-list address. Replies are arbitrary
bit lists, decoded from their first `w` bits with missing bits set to zero.

The proof uses the inductive distance transfer of [BenSassonSudan2008], Lemma 6.11
(pp. 591–594). For `k ≥ 3`, the strict cutoff `Nat.card L / 8` gives the same inclusive
degree `2 ^ (k - 3) - 1` as in the paper. Below rank three the code contains only the
zero word. The bound follows from decision agreement with the field-valued check
on the structured proof decoded from the replies. -/
theorem exists_reedSolomon_close_of_encoded_rejection {w k : ℕ} (hw : 2 ≤ w)
    {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    {L : Submodule (ZMod 2) (BinaryField w)} (b : Basis (Fin k) (ZMod 2) L)
    (reply : Bool × List Bool → List Bool) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
    let parent := List.ofFn (encode ∘ Subtype.val ∘ b)
    let word := fun z : L => BinaryField.fieldOfBits B (reply (false, encode z.val))
    ∃ codeword ∈ Code.reedSolomon Subtype.val (Nat.card L / 8),
      (Nat.card {z : L | word z ≠ codeword z} : ℝ≥0∞) / Nat.card L ≤
        (880 : ℝ≥0∞) ^ Nat.clog 2 (k - 5) *
          ProbComp.eval ((reedSolomonEncodedOracleCheck w table parent).run
            (fun q => pure (reply q))) false := by
  intro B encode parent word
  rw [eval_run_reedSolomonEncodedOracleCheck_eq_structuredRandomCheck hw htable b reply]
  exact ReedSolomonBasisProof.exists_reedSolomon_close_of_randomCheck _ word

/-- The encoded Reed–Solomon rejection loss is polynomial in the field rank.
This coarse bound also covers ranks at or below the recursion cutoff. -/
theorem reedSolomonEncoded_rejectionFactor_le (rank : ℕ) :
    (880 : ℝ≥0∞) ^ Nat.clog 2 (rank - 5) ≤ (2 * ((rank + 1 : ℕ) : ℝ≥0∞)) ^ 10 := by
  let depth := Nat.clog 2 (rank - 5)
  have hdepth : depth ≤ Nat.clog 2 (rank + 1) := Nat.clog_mono_right 2 (by omega)
  have hpow : 2 ^ depth ≤ 2 * (rank + 1) :=
    (Nat.pow_le_pow_right Nat.two_pos hdepth).trans
      (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _))
  calc
    (880 : ℝ≥0∞) ^ depth ≤ ((2 : ℝ≥0∞) ^ 10) ^ depth :=
      pow_le_pow_left (by norm_num) _
    _ = ((2 : ℝ≥0∞) ^ depth) ^ 10 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 10]
    _ ≤ (2 * ((rank + 1 : ℕ) : ℝ≥0∞)) ^ 10 :=
      pow_le_pow_left (by exact_mod_cast hpow) _

/-- With a uniform tape of the verifier's coin budget, rejection in the shifted check bounds
the relative symbol distance of the multiplied word to the native one-eighth code. The input
channel supplies the original word and the proof channel supplies a proof for its multiple. -/
private theorem exists_reedSolomon_close_of_shifted_rejection {Op : Type} {w k : ℕ} (hw : 2 ≤ w)
    {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    {L : Submodule (ZMod 2) (BinaryField w)} (b : Basis (Fin k) (ZMod 2) L)
    (inputChannel proofChannel : Op) (exponent : ℕ) (reply : Op × List Bool → List Bool) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let encode := BinaryField.fieldBits B
    let parent := List.ofFn (encode ∘ Subtype.val ∘ b)
    let word := fun z : L => z.val ^ exponent *
      BinaryField.fieldOfBits B (reply (inputChannel, encode z.val))
    let rejection := ((BitString.uniformList (reedSolomonTapeBudget k)).bind fun tape =>
      ProbComp.eval ((reedSolomonEncodedOracleCheckOnTapeShifted inputChannel proofChannel
        w table parent tape exponent).run (fun q => pure (reply q)))) false
    ∃ codeword ∈ Code.reedSolomon Subtype.val (Nat.card L / 8),
      (Nat.card {z : L | word z ≠ codeword z} : ℝ≥0∞) / Nat.card L ≤
        (880 : ℝ≥0∞) ^ Nat.clog 2 (k - 5) * rejection := by
  intro B encode parent word rejection
  let shifted (q : Bool × List Bool) := if q.1 then reply (proofChannel, q.2) else
    encode (BinaryField.fieldOfBits B q.2 ^ exponent *
      BinaryField.fieldOfBits B (reply (inputChannel, q.2)))
  have h := exists_reedSolomon_close_of_encoded_rejection hw htable b shifted
  dsimp only at h
  rw [eval_run_reedSolomonEncodedOracleCheck_eq_onTape, List.length_ofFn] at h
  have hword : (fun z : L => BinaryField.fieldOfBits B (shifted (false, encode z.val))) = word :=
    funext fun z => by
      simp only [shifted, Bool.false_eq_true, ite_false, encode, BinaryField.fieldOfBits_fieldBits,
        word]
  have hrej : ((BitString.uniformList (reedSolomonTapeBudget k)).bind fun tape =>
      ProbComp.eval ((reedSolomonEncodedOracleCheckOnTape w table parent tape).run
        (fun q => pure (shifted q)))) false = rejection := by
    simp only [rejection, run_reedSolomonEncodedOracleCheckOnTapeShifted htable
      (BinaryField.fieldOfBits_one (by omega : w ≠ 0)), shifted, B, encode]
  exact hword ▸ hrej ▸ h

private theorem le_paired_rejection (p q : PMF Bool) :
    let r := (p.bind fun b => if b then q else PMF.pure false) false
    p false ≤ r ∧ q false ≤ r := by
  intro r
  constructor
  · rw [← PMF.bind_pure p]
    exact Probability.PMF.bind_apply_mono_on_support p false fun b _ => by
      cases b <;> simp [PMF.pure_apply]
  · exact Probability.PMF.le_bind_apply_on_support p fun b _ => by
      cases b <;> simp [PMF.pure_apply, PMF.coe_le_one]

/-- Low rejection by the paired check on a uniform tape gives proximity to the smaller
Reed–Solomon cutoff. The scaled rejection probability must be strictly below the relative
threshold for one more than the error budget. Twice that budget must leave enough coordinates
to identify the two approximating polynomials. This is the additive fixed-reply proximity
step in the proof of [BenSassonSudan2008], Proposition 6.14, §6.5, pp. 594–595. -/
theorem exists_reedSolomon_close_of_paired_rejection {Op : Type} {w k : ℕ} (hw : 2 ≤ w)
    {table : List (List (List Bool))}
    (htable : BinaryField.IsMulTable (BinaryField.basis (by omega : w ≠ 0)) table)
    {L : Submodule (ZMod 2) (BinaryField w)} (basis : Basis (Fin k) (ZMod 2) L)
    (inputChannel proofChannel shiftedProofChannel : Op) (exponent : ℕ)
    (reply : Op × List Bool → List Bool) {errors : ℕ}
    (hbudget : 2 * errors + (Nat.card L / 8 + exponent) ≤ Nat.card L) :
    let B := BinaryField.basis (by omega : w ≠ 0)
    let encode := BinaryField.fieldBits B
    let parent := List.ofFn (encode ∘ Subtype.val ∘ basis)
    let word := fun z : L => BinaryField.fieldOfBits B (reply (inputChannel, encode z.val))
    let coins := BitString.uniformList (reedSolomonTapeBudget k)
    let rejection := fun check : List Bool → FunctionOracleComp Op Bool =>
      (coins.bind fun tape => ProbComp.eval ((check tape).run (fun q => pure (reply q)))) false
    let factor := (880 : ℝ≥0∞) ^ Nat.clog 2 (k - 5)
    factor * rejection (fun tape => reedSolomonEncodedOracleCheckOnTapePaired inputChannel
      proofChannel shiftedProofChannel w table parent tape exponent) <
      ((errors + 1 : ℕ) : ℝ≥0∞) / Nat.card L →
    ∃ codeword ∈ Code.reedSolomon Subtype.val (Nat.card L / 8 - exponent),
      Nat.card {z : L | word z ≠ codeword z} ≤ errors := by
  intro B encode parent word coins rejection factor hpaired
  classical
  let original := reedSolomonEncodedOracleCheckOnTapeWithChannels
    inputChannel proofChannel w table parent
  let shifted := fun tape => reedSolomonEncodedOracleCheckOnTapeShifted
    inputChannel shiftedProofChannel w table parent tape exponent
  let paired := fun tape => reedSolomonEncodedOracleCheckOnTapePaired
    inputChannel proofChannel shiftedProofChannel w table parent tape exponent
  let law (check : List Bool → FunctionOracleComp Op Bool) (tape : List Bool) :=
    ProbComp.eval ((check tape).run (fun q => pure (reply q)))
  have hpointwise (tape : List Bool) :
      law original tape false ≤ law paired tape false ∧
        law shifted tape false ≤ law paired tape false := by
    have hpair : law paired tape =
        (law original tape).bind (fun b => if b then law shifted tape else PMF.pure false) := by
      simp only [law, paired, original, reedSolomonEncodedOracleCheckOnTapePaired,
        ProbOracleComp.run_bind, ProbComp.eval_bind]
      exact congrArg _ (funext fun b => by cases b <;> simp [shifted])
    exact hpair ▸ le_paired_rejection _ _
  have horig : factor * rejection original < ((errors + 1 : ℕ) : ℝ≥0∞) / Nat.card L :=
    (mul_le_mul_of_nonneg_left (Probability.PMF.bind_apply_mono_on_support coins false
      (fun tape _ => (hpointwise tape).1)) zero_le).trans_lt hpaired
  have hshift : factor * rejection shifted < ((errors + 1 : ℕ) : ℝ≥0∞) / Nat.card L :=
    (mul_le_mul_of_nonneg_left (Probability.PMF.bind_apply_mono_on_support coins false
      (fun tape _ => (hpointwise tape).2)) zero_le).trans_lt hpaired
  let answer (q : Bool × List Bool) := reply (if q.1 then proofChannel else inputChannel, q.2)
  obtain ⟨u, hu, hdist⟩ := exists_reedSolomon_close_of_encoded_rejection hw htable basis answer
  rw [eval_run_reedSolomonEncodedOracleCheck_eq_onTape, List.length_ofFn] at hdist
  have huError : (Nat.card {z : L | word z ≠ u z} : ℝ≥0∞) / Nat.card L <
      ((errors + 1 : ℕ) : ℝ≥0∞) / Nat.card L := by
    simp only [answer, Bool.false_eq_true, ite_false] at hdist
    simp only [rejection, coins, original,
      run_reedSolomonEncodedOracleCheckOnTapeWithChannels] at horig
    exact hdist.trans_lt horig
  obtain ⟨v, hv, hshiftDist⟩ := exists_reedSolomon_close_of_shifted_rejection hw htable basis
    inputChannel shiftedProofChannel exponent reply
  let shiftedWord := fun z : L => z.val ^ exponent * word z
  have hvError : (Nat.card {z : L | shiftedWord z ≠ v z} : ℝ≥0∞) / Nat.card L <
      ((errors + 1 : ℕ) : ℝ≥0∞) / Nat.card L := hshiftDist.trans_lt hshift
  have le_of_relative {n e : ℕ}
      (h : (n : ℝ≥0∞) / Nat.card L < ((e + 1 : ℕ) : ℝ≥0∞) / Nat.card L) : n ≤ e := by
    have hne : (Nat.card L : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hfinite := ENNReal.natCast_ne_top (Nat.card L)
    rw [ENNReal.div_lt_iff (Or.inl hne) (Or.inl hfinite), ENNReal.div_mul_cancel hne hfinite] at h
    exact Nat.le_of_lt_succ (by exact_mod_cast h)
  refine ⟨u, ?_, le_of_relative huError⟩
  have he := add_le_add (le_of_relative huError) (le_of_relative hvError)
  rw [natCard_ne_eq_hammingDist word u, natCard_ne_eq_hammingDist shiftedWord v] at he
  rw [← Polynomial.natDegree_X_pow (R := BinaryField w) (n := exponent)]
  apply Code.mem_reedSolomon_of_close_mul_eval Subtype.val_injective
    (w := word) hu hv
  simpa only [Polynomial.natDegree_X_pow, Polynomial.eval_pow, Polynomial.eval_X,
    ← Nat.card_eq_fintype_card, shiftedWord] using
      (Nat.add_le_add_right he _).trans (by simpa only [two_mul] using hbudget)

private noncomputable def canonicalPairedBasis {w : ℕ} (hw0 : w ≠ 0) :
    Basis (Fin w) (ZMod 2) (⊤ : Submodule (ZMod 2) (BinaryField w)) :=
  (BinaryField.basis hw0).map Submodule.topEquiv.symm

private theorem canonicalPairedCoordinates {tail : List Bool} (hw0 : tail.length ≠ 0)
    (hmod : tail ++ [true] = BinaryField.modulusBits tail.length) :
    let F := AdjoinRoot (polyOfBits (tail ++ [true]))
    let canonical := BinaryField.basis hw0
    let B := BinaryField.modulusBasis tail
    let T := (⊤ : Submodule (ZMod 2) (BinaryField tail.length))
    ∃ e : F ≃ₐ[ZMod 2] BinaryField tail.length,
      (∀ word, e (BinaryField.fieldOfBits B word) = BinaryField.fieldOfBits canonical word) ∧
      (∀ x, BinaryField.fieldBits canonical (e x) = BinaryField.fieldBits B x) ∧
      List.ofFn (BinaryField.fieldBits canonical ∘ Subtype.val ∘ canonicalPairedBasis hw0) =
        List.ofFn (BinaryField.fieldBits B ∘ B) ∧
      Nat.card T = Nat.card F ∧
      BinaryField.IsMulTable canonical (BinaryField.powerMulTable (tail ++ [true])) := by
  intro F canonical B T
  have hpoly : polyOfBits (tail ++ [true]) = leastIrreducible tail.length := by
    rw [hmod]
    exact BinaryField.polyOfBits_modulusBits hw0
  let e := AdjoinRoot.algEquivOfEq (ZMod 2) _ _ hpoly
  have hdecode (word : List Bool) :
      e (BinaryField.fieldOfBits B word) = BinaryField.fieldOfBits canonical word :=
    BinaryField.map_fieldOfBits_of_canonical_modulus hw0 hpoly word
  have hencode (x : AdjoinRoot (polyOfBits (tail ++ [true]))) :
      BinaryField.fieldBits canonical (e x) = BinaryField.fieldBits B x := by
    apply (BinaryField.fieldOfBits_eq_iff_of_length canonical (BinaryField.length_fieldBits _ _)
      (BinaryField.length_fieldBits B _)).mp
    rw [BinaryField.fieldOfBits_fieldBits, ← hdecode, BinaryField.fieldOfBits_fieldBits]
  refine ⟨e, hdecode, hencode, congrArg List.ofFn (funext fun i => ?_), ?_, ?_⟩
  · change BinaryField.fieldBits canonical (canonical i) = BinaryField.fieldBits B (B i)
    rw [← hencode]
    apply congrArg (BinaryField.fieldBits canonical)
    simp only [B, canonical, BinaryField.modulusBasis_apply, BinaryField.basis_apply, map_pow]
    exact congrArg (· ^ i.val) (AdjoinRoot.algEquivOfEq_root (R := ZMod 2) _ _ hpoly).symm
  · let E : T ≃ₗ[ZMod 2] BinaryField tail.length := Submodule.topEquiv
    exact Nat.card_congr (E.toEquiv.trans e.symm.toEquiv)
  · rw [hmod]
    exact BinaryField.isMulTable_fieldTable hw0

/-- On the full power basis for the canonical modulus, data replies decoding to a low-degree
polynomial extend to an accepting oracle on three distinct channels. The paired check accepts
on every tape of the prescribed length and is unaffected by changes outside those channels. -/
theorem exists_proofs_canonicalPairedCheck_of_degree_lt {Op : Type} {tail : List Bool}
    (hw : 2 ≤ tail.length) (hmod : tail ++ [true] = BinaryField.modulusBits tail.length)
    (dataChannel proofChannel shiftedProofChannel : Op)
    (hdataProof : dataChannel ≠ proofChannel) (hdataShifted : dataChannel ≠ shiftedProofChannel)
    (hproofShifted : proofChannel ≠ shiftedProofChannel) {cutoff : ℕ} :
    let w := tail.length
    let F := AdjoinRoot (polyOfBits (tail ++ [true]))
    let B := BinaryField.modulusBasis tail
    let parent := List.ofFn (BinaryField.fieldBits B ∘ B)
    let n := Nat.card F
    cutoff ≤ n / 8 → ∀ p : F[X], p.degree < cutoff → ∀ input : List Bool → List Bool,
      (∀ x, BinaryField.fieldOfBits B (input (BinaryField.fieldBits B x)) = p.eval x) →
      ∃ reply : Op × List Bool → List Bool, (∀ addr, reply (dataChannel, addr) = input addr) ∧
        ∀ (other : Op × List Bool → List Bool),
        (∀ addr, other (dataChannel, addr) = reply (dataChannel, addr)) →
        (∀ addr, other (proofChannel, addr) = reply (proofChannel, addr)) →
        (∀ addr, other (shiftedProofChannel, addr) = reply (shiftedProofChannel, addr)) →
        ∀ tape : List Bool, tape.length = reedSolomonTapeBudget w →
          ProbComp.eval ((reedSolomonEncodedOracleCheckOnTapePaired dataChannel proofChannel
            shiftedProofChannel w (BinaryField.powerMulTable (tail ++ [true])) parent tape
            (n / 8 - cutoff)).run (fun q => pure (other q))) = PMF.pure true := by
  intro w F B parent n hcutoff p hp input hinput
  classical
  have hw0 : w ≠ 0 := by omega
  obtain ⟨e, hdecode, hencode, hparent, hcard, htable⟩ := canonicalPairedCoordinates hw0 hmod
  let canonical := BinaryField.basis hw0
  let top := (⊤ : Submodule (ZMod 2) (BinaryField w))
  let q := p.map e.toRingHom
  have hword : (fun z : top => q.eval z.val) ∈
      Code.reedSolomon Subtype.val (Nat.card top / 8 - (n / 8 - cutoff)) := by
    rw [hcard, Nat.sub_sub_self hcutoff]
    have hinj : Function.Injective e.toRingHom := e.injective
    exact Code.eval_mem_reedSolomon _
      (by simpa only [q, Polynomial.degree_map_eq_of_injective hinj] using hp)
  obtain ⟨original, shifted, hproof⟩ :=
    exists_paired_proofs_of_mem hw htable (canonicalPairedBasis hw0) dataChannel
      proofChannel shiftedProofChannel (n / 8 - cutoff) hword
  let reply (r : Op × List Bool) :=
    if r.1 = dataChannel then input r.2
    else if r.1 = proofChannel then original r.2 else shifted r.2
  have hdata (addr : List Bool) : reply (dataChannel, addr) = input addr := by simp [reply]
  refine ⟨reply, hdata, fun other hwordReply horiginal hshifted tape htape => ?_⟩
  have hreply (z : top) : BinaryField.fieldOfBits canonical
      (other (dataChannel, BinaryField.fieldBits canonical z.val)) = q.eval z.val := by
    have he := congrArg e (hinput (e.symm z.val))
    rw [hdecode, ← hencode, e.apply_symm_apply] at he
    have hmap := Polynomial.eval_map_apply (p := p) e.toRingHom (e.symm z.val)
    change q.eval (e (e.symm z.val)) = e (p.eval (e.symm z.val)) at hmap
    rw [e.apply_symm_apply] at hmap
    rw [hwordReply, hdata]
    exact he.trans hmap.symm
  have hproofReply (addr : List Bool) : other (proofChannel, addr) = original addr := by
    simp [horiginal, reply, hdataProof.symm]
  have hshiftedReply (addr : List Bool) : other (shiftedProofChannel, addr) = shifted addr := by
    simp [hshifted, reply, hdataShifted.symm, hproofShifted.symm]
  have h := hproof other hreply hproofReply hshiftedReply tape htape
  rwa [hparent] at h

/-- The paired check on the full power basis for the canonical modulus gives a polynomial
in the affine decoder's quotient field. A sufficiently small rejection probability bounds
its absolute disagreement with the decoded replies at the reduced degree cutoff. -/
private theorem exists_polynomial_close_of_canonicalPairedRejection_of_error_budget
    {Op : Type} {tail : List Bool}
    (hw : 2 ≤ tail.length) (hmod : tail ++ [true] = BinaryField.modulusBits tail.length)
    (dataChannel proofChannel shiftedProofChannel : Op) (exponent : ℕ)
    (reply : Op × List Bool → List Bool) {errors : ℕ} :
    let w := tail.length
    let F := AdjoinRoot (polyOfBits (tail ++ [true]))
    let B := BinaryField.modulusBasis tail
    let parent := List.ofFn (BinaryField.fieldBits B ∘ B)
    let n := Nat.card F
    let rejection := ((BitString.uniformList (reedSolomonTapeBudget w)).bind fun tape =>
      ProbComp.eval ((reedSolomonEncodedOracleCheckOnTapePaired dataChannel proofChannel
        shiftedProofChannel w (BinaryField.powerMulTable (tail ++ [true])) parent tape
        exponent).run (fun q => pure (reply q)))) false
    2 * errors + (n / 8 + exponent) ≤ n →
    (880 : ℝ≥0∞) ^ Nat.clog 2 (w - 5) * rejection < ((errors + 1 : ℕ) : ℝ≥0∞) / n →
    ∃ p : F[X], p.degree < (n / 8 - exponent : ℕ) ∧
      Nat.card {x : F | BinaryField.fieldOfBits B (reply (dataChannel, BinaryField.fieldBits B x)) ≠
        p.eval x} ≤ errors := by
  intro w F B parent n rejection hbudget hreject
  have hw0 : w ≠ 0 := by omega
  let canonical := BinaryField.basis hw0
  obtain ⟨e, hdecode, hencode, hparent, hcard, htable⟩ := canonicalPairedCoordinates hw0 hmod
  let top := (⊤ : Submodule (ZMod 2) (BinaryField w))
  let T : top ≃ₗ[ZMod 2] BinaryField w := Submodule.topEquiv
  let domain := e.toEquiv.trans T.symm.toEquiv
  have h := exists_reedSolomon_close_of_paired_rejection hw htable (canonicalPairedBasis hw0)
    dataChannel proofChannel shiftedProofChannel exponent reply (by rwa [hcard])
  dsimp only at h
  rw [hcard, hparent] at h
  obtain ⟨c, hc, herrors⟩ := h hreject
  obtain ⟨q, hq, rfl⟩ := Code.mem_reedSolomon.mp hc
  let p := q.map e.symm.toRingHom
  refine ⟨p, ?_, ?_⟩
  · have hinj : Function.Injective e.symm.toRingHom := e.symm.injective
    simpa only [p, Polynomial.degree_map_eq_of_injective hinj] using hq
  have heval (x : F) : p.eval x = e.symm (q.eval (e x)) := by
    have hmap := Polynomial.eval_map_apply (p := q) e.symm.toRingHom (e x)
    change p.eval (e.symm (e x)) = e.symm (q.eval (e x)) at hmap
    rwa [e.symm_apply_apply] at hmap
  let decoded (x : F) := BinaryField.fieldOfBits B
    (reply (dataChannel, BinaryField.fieldBits B x))
  let decodedCanonical (z : top) := BinaryField.fieldOfBits canonical
    (reply (dataChannel, BinaryField.fieldBits canonical z.val))
  let disagreements : {x : F // decoded x ≠ p.eval x} ≃
      {z : top // decodedCanonical z ≠ q.eval z.val} := Equiv.subtypeEquiv domain fun x => by
    change decoded x ≠ p.eval x ↔ BinaryField.fieldOfBits canonical
      (reply (dataChannel, BinaryField.fieldBits canonical (e x))) ≠ q.eval (e x)
    rw [hencode, ← hdecode, heval, ← e.injective.ne_iff, e.apply_symm_apply]
  exact (Nat.card_congr disagreements).le.trans herrors

/-- On the canonical full field, a paired check shifted to `cutoff` recovers a polynomial
with fewer than one disagreement per `denominator` coordinates if rejection is below the
reciprocal of `denominator` times the native soundness factor. The denominator is at least
three so the two approximants have enough common points to identify the shifted polynomial.
Targets above the native cutoff use shift zero and inherit the stronger native degree bound. -/
theorem exists_polynomial_close_of_canonicalPairedRejection {Op : Type} {tail : List Bool}
    (hw : 2 ≤ tail.length) (hmod : tail ++ [true] = BinaryField.modulusBits tail.length)
    (dataChannel proofChannel shiftedProofChannel : Op) (reply : Op × List Bool → List Bool)
    {cutoff denominator : ℕ} (hdenom : 3 ≤ denominator) :
    let w := tail.length
    let F := AdjoinRoot (polyOfBits (tail ++ [true]))
    let B := BinaryField.modulusBasis tail
    let parent := List.ofFn (BinaryField.fieldBits B ∘ B)
    let n := Nat.card F
    let rejection := ((BitString.uniformList (reedSolomonTapeBudget w)).bind fun tape =>
      ProbComp.eval ((reedSolomonEncodedOracleCheckOnTapePaired dataChannel proofChannel
        shiftedProofChannel w (BinaryField.powerMulTable (tail ++ [true])) parent tape
        (n / 8 - cutoff)).run (fun q => pure (reply q)))) false
    rejection < 1 / ((denominator : ℝ≥0∞) * (880 : ℝ≥0∞) ^ Nat.clog 2 (w - 5)) →
    ∃ p : F[X], p.degree < (min cutoff (n / 8) : ℕ) ∧ denominator * Nat.card
      {x : F | BinaryField.fieldOfBits B
        (reply (dataChannel, BinaryField.fieldBits B x)) ≠ p.eval x} < n := by
  intro w F B parent n rejection hreject
  let _ : Finite F := Finite.of_equiv _ B.equivFun.toEquiv.symm
  have hn : 0 < n := Nat.card_pos
  have hd : 0 < denominator := by omega
  let errors := (n - 1) / denominator
  have herrors : denominator * errors ≤ n - 1 := Nat.mul_div_le _ _
  have hround : n ≤ denominator * (errors + 1) := by
    have hdiv := Nat.div_add_mod (n - 1) denominator
    have hmodlt := Nat.mod_lt (n - 1) hd
    dsimp only [errors]
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hbudget : 2 * errors + (n / 8 + (n / 8 - cutoff)) ≤ n := by
    have hb := (Nat.mul_le_mul_right errors hdenom).trans herrors
    omega
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hd0 : (denominator : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hrelative : (1 : ℝ≥0∞) / denominator ≤ ((errors + 1 : ℕ) : ℝ≥0∞) / n := by
    refine (ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl (ENNReal.natCast_ne_top _))).mpr ?_
    rw [mul_comm, ← mul_div_assoc, mul_one]
    apply (ENNReal.div_le_iff hd0 (ENNReal.natCast_ne_top _)).mpr
    rw [mul_comm]
    exact_mod_cast hround
  let factor := (880 : ℝ≥0∞) ^ Nat.clog 2 (w - 5)
  have hscaled : factor * rejection < (1 : ℝ≥0∞) / denominator := by
    refine (ENNReal.lt_div_iff_mul_lt (Or.inl hd0) (Or.inl (ENNReal.natCast_ne_top _))).mpr ?_
    rw [mul_comm factor, mul_assoc, mul_comm factor]
    exact ENNReal.mul_lt_of_lt_div hreject
  obtain ⟨p, hp, hdist⟩ := exists_polynomial_close_of_canonicalPairedRejection_of_error_budget
    hw hmod dataChannel proofChannel shiftedProofChannel (n / 8 - cutoff) reply hbudget
    (hscaled.trans_le hrelative)
  exact ⟨p, hp.trans_le (by exact_mod_cast
      (show n / 8 - (n / 8 - cutoff) ≤ min cutoff (n / 8) by omega)),
    (Nat.mul_le_mul_left denominator hdist).trans_lt (herrors.trans_lt (by omega))⟩

namespace ReedSolomonModulusInput

/-- The canonical binary-modulus verifier has a uniform halting implementation and
a structured field-symbol proof with a bounded number of slots. The program uses at
most 64 external queries and `k + 4 * Nat.clog 2 (k - 5)` private bits on a rank-`k`
domain. The machine clock is polynomial in the field width `w`.

This combines the resource and correctness guarantees for the encoded version of
the verifier of [BenSassonSudan2008], Definition 6.7 and §§6.3–6.4. The explicit
input supplies the canonical binary modulus and power-basis coordinates. One
external call reads one symbol, using the first `w` bits of its reply with zero
padding. The proof size counts field elements at the structured proof addresses.
For rank at least three the strict cutoff `Nat.card L / 8` corresponds to the
paper's inclusive degree cutoff. At smaller ranks the printed bound is nonintegral.
Lean extends the verifier to those ranks using the zero code. -/
theorem exists_canonicalVerifier_bounds :
    ∃ (t : ReedSolomonModulusInput → ℕ) (c d : ℕ),
      ComputesOracleInTimeAndQueriesOn enc encBool t (fun _ => 64) verify ∧
      ∀ {w k : ℕ} (hw : 2 ≤ w) {L : Submodule (ZMod 2) (BinaryField w)}
          (basis : Basis (Fin k) (ZMod 2) L),
        let B := BinaryField.basis (by omega : w ≠ 0)
        let encode := fun x => List.ofFn (BinaryField.basisEquivBits B x)
        let instanceInput : ReedSolomonModulusInput :=
          ⟨BinaryField.modulusBits w, List.ofFn (encode ∘ Subtype.val ∘ basis)⟩
        let decode := fun (input : List Bool → List Bool) (z : L) =>
          BinaryField.fieldOfBits B (input (encode z.val))
        let decodeProof : (Bool × List Bool → List Bool) → ReedSolomonBasisProof basis :=
          fun reply path cell =>
            BinaryField.fieldOfBits B
              (reply (true, (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2))
        let realizesProof := fun (proof : ReedSolomonBasisProof basis)
            (proofReply : List Bool → List Bool) =>
          (∀ addr, (proofReply addr).length ≤ w) ∧
          (∀ path (cell : reedSolomonBasisProofCells basis path),
            proofReply (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2 =
              encode (proof path cell)) ∧
          (∀ addr,
            (¬ ∃ path, ∃ cell : reedSolomonBasisProofCells basis path,
              addr = (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2) →
            proofReply addr = [])
        let verdict := fun (reply : Bool × List Bool → List Bool) =>
          ProbComp.eval (instanceInput.verify.run (fun q => pure (reply q)))
        t instanceInput ≤ c * (w + 1) ^ d ∧
        OracleComp.IsCostBounded (Sum.elim id (fun _ => 0)) instanceInput.verify
          (reedSolomonTapeBudget k) ∧
        Finite (Σ path, reedSolomonBasisProofCells basis path) ∧
        Nat.card (Σ path, reedSolomonBasisProofCells basis path) ≤
          8 * 2 ^ k * 13 ^ Nat.clog 2 (k - 5) ∧
        (∀ reply : Bool × List Bool → List Bool,
          verdict reply =
            (decodeProof reply).randomCheck (decode (fun address => reply (false, address)))) ∧
        (∀ proof : ReedSolomonBasisProof basis, ∃ proofReply : List Bool → List Bool,
          realizesProof proof proofReply ∧
          ∀ input : List Bool → List Bool,
            verdict (fun q => if q.1 then proofReply q.2 else input q.2) =
              proof.randomCheck (decode input)) ∧
        (∀ word ∈ Code.reedSolomon Subtype.val (Nat.card L / 8),
          ∃ (proof : ReedSolomonBasisProof basis) (proofReply : List Bool → List Bool),
            proof.randomCheck word = PMF.pure true ∧
            realizesProof proof proofReply ∧
            ∀ input : List Bool → List Bool,
              decode input = word →
                verdict (fun q => if q.1 then proofReply q.2 else input q.2) = PMF.pure true) ∧
        (∀ reply : Bool × List Bool → List Bool,
          ∃ codeword ∈ Code.reedSolomon Subtype.val (Nat.card L / 8),
            (Nat.card {z : L | decode (fun address => reply (false, address)) z ≠ codeword z} :
              ℝ≥0∞) / Nat.card L ≤ (880 : ℝ≥0∞) ^ Nat.clog 2 (k - 5) * verdict reply false) := by
  obtain ⟨t, c, d, hcompute, htime⟩ := exists_width_timeAndQueries_verify
  refine ⟨t, c, d, hcompute, ?_⟩
  intro w k hw L basis B encode instanceInput decode decodeProof realizesProof verdict
  have hw₀ : w ≠ 0 := by omega
  have hrank : k ≤ w := by
    simpa only [finrank_eq_card_basis basis, finrank_eq_card_basis B, Fintype.card_fin] using
      L.finrank_le
  have hverify : instanceInput.verify =
      reedSolomonEncodedOracleCheck w (BinaryField.fieldTable w) instanceInput.basisWords :=
    verify_modulusBits hw₀ _
  have htable := BinaryField.isMulTable_fieldTable hw₀
  refine ⟨htime instanceInput w (BinaryField.length_modulusBits hw₀) ?_ ?_,
    ?_, finite_reedSolomonBasisProofCells basis, natCard_reedSolomonBasisProofCells_le basis,
    ?_, ?_, ?_, ?_⟩
  · simpa only [instanceInput, List.length_ofFn] using hrank
  · intro word hword
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hword
    simp only [encode, Function.comp_apply, List.length_ofFn, le_refl]
  · rw [hverify]
    simpa only [id_eq, Nat.mul_one, Nat.mul_zero, Nat.add_zero, instanceInput, List.length_ofFn]
      using isCostBounded_reedSolomonEncodedOracleCheck id 0 w
        (BinaryField.fieldTable w) instanceInput.basisWords
  · intro reply
    have hreq : ∀ path (cell : reedSolomonBasisProofCells basis path),
        (true, (reedSolomonProofCellRequest B path cell.val.1 cell.val.2).2) =
          reedSolomonProofCellRequest B path cell.val.1 cell.val.2 := fun path cell => by
      rw [← reedSolomonProofCellRequest_tag B path cell.val.1 cell.val.2]
    simpa only [verdict, decodeProof, hverify, hreq] using
      eval_run_reedSolomonEncodedOracleCheck_eq_structuredRandomCheck hw htable basis reply
  · intro proof
    obtain ⟨reply, hlen, hcell, hsupp, hreply⟩ :=
      exists_proofReplies_eval_eq_structuredRandomCheck hw htable proof
    exact ⟨reply, ⟨hlen, hcell, hsupp⟩, fun input => by
      simpa only [verdict, hverify] using hreply input⟩
  · intro word hword
    obtain ⟨proof, reply, haccept, hlen, hcell, hsupp, hreply⟩ :=
      exists_proof_reedSolomonEncodedOracleCheck_of_mem hw htable basis hword
    exact ⟨proof, reply, haccept, ⟨hlen, hcell, hsupp⟩, fun input hinput => by
      simpa only [verdict, hverify] using hreply input (congrFun hinput)⟩
  · exact fun reply => by
      simpa only [verdict, hverify] using
        exists_reedSolomon_close_of_encoded_rejection hw htable basis reply

end ReedSolomonModulusInput

end Cslib.PCP
