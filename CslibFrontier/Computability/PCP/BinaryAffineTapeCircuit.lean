/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.PCP.BinaryAffineReedSolomon
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Boolean circuits for prepared affine verifier tapes

A circuit instance fixes the tape plan and uses its request order. Every request
receives two field-width blocks. The count of ones in the first block gives the length of
the reply in the second, so all bounded replies, including the empty word, have a
fixed-width representation. The evaluator decodes the blocks in request order and uses a
finite lookup table.

## Main results

* `Cslib.PCP.BinaryAffinePairedTapePlan.decodeReplies_pack`: encoding an oracle and
  decoding the blocks keeps exactly its bounded replies.
* `Cslib.PCP.BinaryAffinePairedTapePlan.exists_circuitFamily`: a polynomial-time circuit
  constructor with one output bit and a polynomial gate bound in the encoded plan.
-/

public section

namespace Cslib.PCP

open BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing.MultiTapeTM ComputableInPolyTime

namespace BinaryAffinePairedTapePlan

open scoped BinaryAffinePairedTapePlan BinaryAffineTapeComparisons

private def replyWidth (a : BinaryAffinePairedTapePlan) : ℕ :=
  a.comparisons.modulusTail.length

/-- Each request takes one field-width block for the length and one for the reply bits. -/
def inputWidth (a : BinaryAffinePairedTapePlan) : ℕ := a.requests.length * (2 * a.replyWidth)

/-- There are two field-width blocks for every request. -/
theorem inputWidth_eq (a : BinaryAffinePairedTapePlan) :
    a.inputWidth = a.requests.length * (2 * a.comparisons.modulusTail.length) := by
  rw [inputWidth, replyWidth]

/-- Pack one bounded reply as a length mask followed by its padded data. -/
def packReply (width : ℕ) (word : List Bool) : List Bool :=
  let length := min width word.length
  (List.replicate length true ++ List.replicate (width - length) false) ++ listRow width 0 word

/-- Read a reply using the count of set bits in the length block. -/
def unpackReply (width : ℕ) (bits : List Bool) : List Bool :=
  (bits.drop width).take ((bits.take width).count true)

/-- The length mask and data block both occupy the entire field width. -/
theorem length_packReply (width : ℕ) (word : List Bool) :
    (packReply width word).length = 2 * width := by
  simp only [packReply, List.length_append, List.length_replicate, length_listRow]
  have := Nat.min_le_left width word.length
  omega

/-- Packing and decoding retains the field-width prefix of the supplied reply. -/
theorem unpackReply_packReply (width : ℕ) (word : List Bool) :
    unpackReply width (packReply width word) = word.take width := by
  let length := min width word.length
  let mask := List.replicate length true ++ List.replicate (width - length) false
  have hlen : mask.length = width := by
    simp only [mask, List.length_append, List.length_replicate]
    have : length ≤ width := Nat.min_le_left _ _
    omega
  change ((mask ++ listRow width 0 word).drop width).take
    (((mask ++ listRow width 0 word).take width).count true) = _
  have ht : (mask ++ listRow width 0 word).take width = mask := by
    rw [← hlen, List.take_left]
  have hd : (mask ++ listRow width 0 word).drop width = listRow width 0 word := by
    rw [← hlen, List.drop_left]
  rw [ht, hd]
  have hc : mask.count true = length := by simp [mask, List.count_replicate]
  rw [hc]
  simp only [listRow, Nat.zero_mul, List.drop_zero, List.take_take]
  rw [min_eq_left (show length ≤ width from Nat.min_le_left _ _),
    List.take_append_of_le_length (show length ≤ word.length from Nat.min_le_right _ _)]
  calc
    _ = (word.take word.length).take width := by rw [List.take_take]
    _ = _ := by rw [List.take_length]

/-- Encode the bounded replies to the requests in the order used by the circuit. -/
def pack (a : BinaryAffinePairedTapePlan)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) : List Bool :=
  a.requests.flatMap fun q => packReply a.replyWidth (reply q)

/-- Encode a reply function as one Boolean word of exactly the circuit's input width. -/
theorem length_pack (a : BinaryAffinePairedTapePlan)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    (a.pack reply).length = a.inputWidth := by
  rw [pack, List.length_flatMap_of_forall_length_eq fun _ _ => length_packReply _ _, inputWidth]

/-- Decode the reply blocks and associate each word with its request. For arbitrary input
lengths, missing bits are read as zero. -/
def decodeReplies (a : BinaryAffinePairedTapePlan) (bits : List Bool) :
    List ((AffineProximityWordOp Bool Bool × List Bool) × List Bool) :=
  a.requests.zip
    ((listRows a.requests.length (2 * a.replyWidth) bits).map (unpackReply a.replyWidth))

/-- Concatenated input blocks decode independently in request order. -/
theorem decodeReplies_blocks (a : BinaryAffinePairedTapePlan)
    (block : AffineProximityWordOp Bool Bool × List Bool → List Bool)
    (hlen : ∀ q ∈ a.requests, (block q).length = 2 * a.comparisons.modulusTail.length) :
    a.decodeReplies (a.requests.flatMap block) =
      a.requests.map fun q => (q, unpackReply a.comparisons.modulusTail.length (block q)) := by
  rw [decodeReplies]
  change a.requests.zip ((listRows a.requests.length (2 * a.replyWidth)
    (a.requests.map block).flatten).map (unpackReply a.replyWidth)) = _
  have hs : ∀ word ∈ a.requests.map block, word.length = 2 * a.replyWidth := by
    intro word hw
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hw
    exact hlen q hq
  rw [← List.length_map (f := block), listRows_flatten _ hs, List.map_map]
  rw [List.zip_map_right, List.zip_eq_zipWith, List.zipWith_self, List.map_map]
  rfl

/-- The packed input reconstructs each reply up to the field width, even when the request list
contains repeats or a reply is shorter than the field width. -/
theorem decodeReplies_pack (a : BinaryAffinePairedTapePlan)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    a.decodeReplies (a.pack reply) =
      a.requests.map fun q => (q, (reply q).take a.comparisons.modulusTail.length) := by
  rw [pack, decodeReplies_blocks]
  · simp only [replyWidth, unpackReply_packReply]
  · exact fun _ _ => length_packReply _ _

/-- The finite lookup table returns the decoded block for any listed request. -/
theorem lookup_decodeReplies_blocks (a : BinaryAffinePairedTapePlan)
    (block : AffineProximityWordOp Bool Bool × List Bool → List Bool)
    (hlen : ∀ q ∈ a.requests, (block q).length = 2 * a.comparisons.modulusTail.length)
    {q : AffineProximityWordOp Bool Bool × List Bool} (hq : q ∈ a.requests) :
    (a.decodeReplies (a.requests.flatMap block)).lookup q =
      some (unpackReply a.comparisons.modulusTail.length (block q)) := by
  rw [decodeReplies_blocks a block hlen]
  exact List.lookup_graph (fun r => unpackReply a.comparisons.modulusTail.length (block r)) hq

/-- The finite lookup table returns the bounded packed reply to any listed request. -/
theorem lookup_decodeReplies_pack (a : BinaryAffinePairedTapePlan)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool)
    {q : AffineProximityWordOp Bool Bool × List Bool} (hq : q ∈ a.requests) :
    (a.decodeReplies (a.pack reply)).lookup q =
      some ((reply q).take a.comparisons.modulusTail.length) := by
  rw [pack, replyWidth, lookup_decodeReplies_blocks _ _ (fun _ _ => length_packReply _ _) hq,
    unpackReply_packReply]

/-- The circuit output is the Boolean verdict obtained from the decoded reply table. -/
def evaluate (a : BinaryAffinePairedTapePlan) (bits : List Bool) : List Bool :=
  [a.decision (fun q => ((a.decodeReplies bits).lookup q).getD [])]

/-- The output contains the decision for the decoded finite reply table. -/
theorem evaluate_eq (a : BinaryAffinePairedTapePlan) (bits : List Bool) :
    a.evaluate bits = [a.decision (fun q => ((a.decodeReplies bits).lookup q).getD [])] := by
  rw [evaluate]

private theorem computableInPolyTime_replyWidth :
    ComputableInPolyTime replyWidth enc encUnary :=
  length_bits.comp (BinaryAffineTapeComparisons.enc_modulusTail_polyTime
    (enc_comparisons_polyTime id'))

/-- The circuit's input width is polynomial-time computable in unary. -/
theorem computableInPolyTime_inputWidth : ComputableInPolyTime inputWidth enc encUnary :=
  unary_mul' ((length_list encRequest).comp computableInPolyTime_requests)
    (unary_mul' (const 2) computableInPolyTime_replyWidth)

private theorem computableInPolyTime_decodeReplies :
    ComputableInPolyTime (Function.uncurry decodeReplies) (encProd enc encBits)
      BinaryAffinePairedTapePlan.encReplies := by
  let input := encProd enc encBits
  let key := BinaryAffinePairedTapePlan.encRequest
  have hreq := computableInPolyTime_requests.comp (fst enc encBits)
  have hwidth := computableInPolyTime_replyWidth.comp (fst enc encBits)
  have hrows := bitsRowsWithInput ((length_list key).comp hreq)
    (unary_mul' (const 2) hwidth) (snd enc encBits)
  have hunpack : ComputableInPolyTime (fun (p : ℕ × List Bool) => unpackReply p.1 p.2)
      (encProd encUnary encBits) encBits :=
    bitsTakeWithInput (bitsDropWithInput (snd _ _) (fst _ _))
      (bitsCountWithInput (bitsTakeWithInput (snd _ _) (fst _ _)) (const true))
  exact (zip key encBits).comp (hreq.prod (mapWith hunpack hwidth hrows))

/-- A uniform one-output circuit family evaluates the prepared verifier on the packed bits,
with polynomial construction time and gate count in the framed static data. -/
theorem exists_circuitFamily :
    ∃ (circuits : (a : BinaryAffinePairedTapePlan) → Circuit signature a.inputWidth 1)
      (bound : Polynomial ℕ),
      ComputableInPolyTime (fun a => (circuits a).code) enc encCode ∧
      (∀ a, (circuits a).size ≤ bound.eval (enc a).length) ∧
      ∀ (a : BinaryAffinePairedTapePlan) (bits : List Bool), bits.length = a.inputWidth →
        evalCircuitOutputs (circuits a).code bits = a.evaluate bits := by
  have heval : ComputableInPolyTime (Function.uncurry evaluate) (encProd enc encBits) encBits :=
    bitsCons (computableInPolyTime_decision.comp
      ((fst enc encBits).prod computableInPolyTime_decodeReplies)) (const [])
  exact CircuitValue.exists_uniformCircuitFamily_exact computableInPolyTime_inputWidth
    (const 1) heval (fun _ _ _ => by
      simp only [evaluate, Function.uncurry_apply_pair, List.length_singleton])

end BinaryAffinePairedTapePlan

end Cslib.PCP
