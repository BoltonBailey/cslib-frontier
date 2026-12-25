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

/-!
# Polylogarithmic-size circuits for the fixed-tape SAT checks

The prepared tape plan keeps only field words, the specialized constraint terms and the
Reed–Solomon leaf data. Its circuit evaluates packed replies in the order of the plan's
request list. The size bound applies to every tape of the designated sample length.
Each circuit serves as a local check in the shared-proof clause formula.

## Main results

* `Cslib.PCP.evaluate_wrappedDeBruijnSATVerifierTapePlan_pack`: packing the
  bounded replies to the listed requests preserves every fixed-tape verdict.
* `Cslib.PCP.exists_wrappedDeBruijnSATVerifierTapeCircuits`: uniform circuit construction
  with polylogarithmic size on sampled tapes.
-/

public section

namespace Cslib.PCP

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL Probability
open Turing.MultiTapeTM ComputableInPolyTime

/-- Packing the supplied oracle replies preserves the fixed-tape verdict. -/
theorem evaluate_wrappedDeBruijnSATVerifierTapePlan_pack (φ : CNF ℕ) (tape : List Bool)
    (reply : AffineProximityWordOp Bool Bool × List Bool → List Bool) :
    let plan := wrappedDeBruijnSATVerifierTapePlan φ tape
    plan.evaluate (plan.pack reply) = [wrappedDeBruijnSATVerifierDecision φ tape reply] := by
  intro plan
  let packedReply := fun q => ((plan.decodeReplies (plan.pack reply)).lookup q).getD []
  obtain ⟨hreq, hwidth⟩ := wrappedDeBruijnSATVerifierTapePlan_requests_and_width φ tape
  change plan.comparisons.modulusTail.length = wrappedDeBruijnSATVerifierReplyWidth φ at hwidth
  have hagree :
      ∀ q ∈ wrappedDeBruijnSATVerifierRequests φ tape,
        (packedReply q).take (wrappedDeBruijnSATVerifierReplyWidth φ) =
          (reply q).take (wrappedDeBruijnSATVerifierReplyWidth φ) := by
    intro q hq
    have h := plan.lookup_decodeReplies_pack reply (q := q) (hreq.symm ▸ hq)
    simp only [packedReply, h, Option.getD_some, hwidth, List.take_take, min_self]
  rw [BinaryAffinePairedTapePlan.evaluate_eq]
  change [plan.decision packedReply] = _
  apply congrArg (fun b : Bool => [b])
  rw [← wrappedDeBruijnSATVerifierDecision_eq_plan]
  exact wrappedDeBruijnSATVerifierDecision_congr φ tape hagree

/-- Compile the prepared SAT tape decisions into uniform De Morgan circuits. For tapes of the
sample length, their gate count is polylogarithmic in the clause and literal count. -/
theorem exists_wrappedDeBruijnSATVerifierTapeCircuits :
    ∃ (circuits : (φ : CNF ℕ) → (tape : List Bool) →
      Circuit signature (wrappedDeBruijnSATVerifierTapePlan φ tape).inputWidth 1) (C d : ℕ),
      ComputableInPolyTime (fun p : CNF ℕ × List Bool => (circuits p.1 p.2).code)
        (encProd encCNF encBits) encCode ∧
      (∀ (φ : CNF ℕ) (tape : List Bool), tape.length = wrappedDeBruijnSATVerifierTapeLength φ →
        (circuits φ tape).size ≤ C * ((φ.length + φ.vars.length).size + 1) ^ d) ∧
      ∀ φ tape bits, bits.length = (wrappedDeBruijnSATVerifierTapePlan φ tape).inputWidth →
        evalCircuitOutputs (circuits φ tape).code bits =
          (wrappedDeBruijnSATVerifierTapePlan φ tape).evaluate bits := by
  obtain ⟨circuits, bound, hcode, hsize, hsem⟩ := BinaryAffinePairedTapePlan.exists_circuitFamily
  obtain ⟨C, d, hlen⟩ := exists_encodedLength_wrappedDeBruijnSATVerifierTapePlan_le
  obtain ⟨K, k, hbound⟩ :=
    (PolyBounded.of_polynomiallyBounded id (PolynomiallyBounded.polynomial_eval bound)).exists_le
  refine ⟨fun φ tape => circuits (wrappedDeBruijnSATVerifierTapePlan φ tape),
    K * (C + 1) ^ k, d * k,
    hcode.comp computableInPolyTime_wrappedDeBruijnSATVerifierTapePlan, ?_,
    fun φ tape => hsem (wrappedDeBruijnSATVerifierTapePlan φ tape)⟩
  intro φ tape htape
  let plan := wrappedDeBruijnSATVerifierTapePlan φ tape
  let L := (φ.length + φ.vars.length).size + 1
  have hpos : 1 ≤ L ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have henc := hlen φ tape htape
  calc
    (circuits plan).size ≤ bound.eval (BinaryAffinePairedTapePlan.enc plan).length := hsize plan
    _ ≤ K * ((BinaryAffinePairedTapePlan.enc plan).length + 1) ^ k := hbound _
    _ ≤ K * ((C + 1) * L ^ d) ^ k := by
      apply Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add henc hpos
    _ = K * (C + 1) ^ k * L ^ (d * k) := by rw [Nat.mul_pow, pow_mul, Nat.mul_assoc]

end Cslib.PCP
