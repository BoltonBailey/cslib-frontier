/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.AffineLabelReads
public import CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial
import CslibFrontier.Tactic.RealizePPT

/-!
# The affine consistency comparison on function oracles

Read the labeling values at the affine addresses in slot order, then read the comparison
value at the supplied point. The constraint's variables are the labeling values followed
by the point. The checker compares the resulting fixed-width field word with the normalized
comparison reply. This is the consistency phase of the affine verifier from #12028.

## Main results

* `Cslib.PCP.AffineWordComparison.run_check`: the fixed-reply comparison in the decoded field.
* `Cslib.PCP.AffineWordComparison.isOraclePPTOn_check`: strict oracle polynomial time for
  the word queries and the final comparison.
-/

public section

namespace Cslib.PCP

open BinaryField BitString Module Probability Turing.MultiTapeTM

/-- The word inputs to the fixed-point affine comparison. -/
structure AffineWordComparison where
  /-- Lower coefficients of the monic binary modulus, in increasing degree order. -/
  modulusTail : List Bool
  /-- The multiplication table for field words in the basis used by the oracles. -/
  table : List (List (List Bool))
  /-- The affine labeling queries, in constraint variable order. -/
  slots : List AffineLabelSlot
  /-- The constraint polynomial, with the point indexed immediately after the slots. -/
  terms : List PolynomialTerm
  /-- The supplied point word, used as the comparison channel's request payload. -/
  point : List Bool

namespace AffineWordComparison

/-- The delimited modulus tail, table, slots, and terms, followed by the raw point word.
Each table, slot, and term list frames its entries individually. -/
enc_structure enc : AffineWordComparison where
  modulusTail : encBits, table : encTable, slots : (encList AffineLabelSlot.enc),
  terms : (encList PolynomialTerm.enc), point : encBits

/-- Evaluate the constraint at the supplied labels and compare it with the supplied word.
The labels follow slot order and the evaluation point is the final variable. -/
def agrees (p : AffineWordComparison) (labels : List (List Bool))
    (comparison : List Bool) : Bool :=
  evalPolynomialWords p.table p.terms (labels ++ [p.point]) ==
    listRow p.table.length 0 comparison

/-- The equality tested by the affine comparison on the supplied words. -/
theorem agrees_eq (p : AffineWordComparison) (labels : List (List Bool))
    (comparison : List Bool) :
    p.agrees labels comparison =
      (evalPolynomialWords p.table p.terms (labels ++ [p.point]) ==
        listRow p.table.length 0 comparison) := by
  rw [agrees]

/-- Run the affine consistency comparison using the supplied labeling and comparison channels.
The comparison reply is read to the table width, with any missing bits filled by zero. -/
def check {Op : Type} (labelChannel comparisonChannel : Op) (p : AffineWordComparison) :
    FunctionOracleComp Op Bool := do
  let labels ← readAffineLabels labelChannel p.slots p.modulusTail p.point
  p.agrees labels <$> (List.take p.table.length <$>
    ProbOracleComp.query (comparisonChannel, p.point))

/-- The comparison reads each affine label and the comparison word once. -/
theorem isCostBounded_check {Op : Type} (coinCost : ℕ → ℕ) (queryCost : ℕ)
    (labelChannel comparisonChannel : Op) (p : AffineWordComparison) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (p.check labelChannel comparisonChannel) ((p.slots.length + 1) * queryCost) := by
  rw [check, Nat.add_mul, Nat.one_mul]
  refine (isCostBounded_readAffineLabels coinCost queryCost labelChannel p.slots
    p.modulusTail p.point).bind fun labels => ?_
  simp only [OracleComp.isCostBounded_map_iff, ProbOracleComp.query]
  exact OracleComp.IsCostBounded.query (Sum.inr (comparisonChannel, p.point))

/-- The affine comparison queries one address per slot and the comparison word at the point. -/
theorem queriesSatisfy_check {Op : Type} (labelChannel comparisonChannel : Op)
    (p : AffineWordComparison) {allowed : Op × List Bool → Prop}
    (hlabel : ∀ slot ∈ p.slots, allowed (labelChannel, slot.address p.modulusTail p.point))
    (hpoint : allowed (comparisonChannel, p.point)) :
    (p.check labelChannel comparisonChannel).QueriesSatisfy allowed := by
  unfold check
  refine (queriesSatisfy_readAffineLabels labelChannel p.slots p.modulusTail p.point hlabel).bind
    fun _ => ?_
  simp only [OracleComp.queriesSatisfy_map_iff]
  exact ProbOracleComp.QueriesSatisfy.query hpoint

/-- With fixed replies the comparison evaluates the constraint on the capped labels
and comparison word. This law needs no field or multiplication-table hypothesis. -/
theorem run_check_eq_pure {Op : Type} (labelChannel comparisonChannel : Op)
    (p : AffineWordComparison) (reply : Op × List Bool → List Bool) :
    (p.check labelChannel comparisonChannel).run (fun q => pure (reply q)) =
      pure (p.agrees (p.slots.map fun slot =>
        (reply (labelChannel, slot.address p.modulusTail p.point)).take p.modulusTail.length)
        ((reply (comparisonChannel, p.point)).take p.table.length)) := by
  simp only [check, ProbOracleComp.run_bind, run_readAffineLabels, pure_bind,
    ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure]

/-- Truncating every reply at the modulus width preserves the comparison when the table is
no wider than the modulus. -/
theorem run_check_take {Op : Type} (labelChannel comparisonChannel : Op)
    (p : AffineWordComparison) (hwidth : p.table.length ≤ p.modulusTail.length)
    (reply : Op × List Bool → List Bool) :
    (p.check labelChannel comparisonChannel).run
      (fun q => pure ((reply q).take p.modulusTail.length)) =
    (p.check labelChannel comparisonChannel).run (fun q => pure (reply q)) := by
  simp only [run_check_eq_pure, List.take_take, min_self, min_eq_left hwidth]

/-- For fixed raw replies and a correct multiplication table, the check compares the decoded
comparison symbol with the constraint evaluated on the decoded labeling replies and point.
The labeling replies use the same capped prefixes as `readAffineLabels`. -/
theorem run_check {Op F : Type} [Field F] [DecidableEq F] [Algebra (ZMod 2) F] {n : ℕ}
    {B : Basis (Fin n) (ZMod 2) F} (labelChannel comparisonChannel : Op)
    (p : AffineWordComparison) (htable : IsMulTable B p.table)
    (reply : Op × List Bool → List Bool) :
    let labels := p.slots.map fun slot =>
      (reply (labelChannel, slot.address p.modulusTail p.point)).take p.modulusTail.length
    let values := labels ++ [p.point]
    (p.check labelChannel comparisonChannel).run (fun q => pure (reply q)) =
      pure (decide (fieldOfBits B (reply (comparisonChannel, p.point)) =
        MvPolynomial.eval (fun i => fieldOfBits B (values.getD i []))
          (polynomialOfTerms B p.terms))) := by
  dsimp only
  rw [run_check_eq_pure]
  apply congrArg pure
  apply Bool.eq_iff_iff.mpr
  have houtput (values : List (List Bool)) :
      (evalPolynomialWords p.table p.terms values).length = n :=
    (length_evalPolynomialWords _ _ _).trans htable.1
  have hcomparison (word : List Bool) : (listRow p.table.length 0 word).length = n :=
    (length_listRow _ _ _).trans htable.1
  rw [agrees, beq_iff_eq, decide_eq_true_eq,
    ← fieldOfBits_eq_iff_of_length B (houtput _) (hcomparison _),
    fieldOfBits_evalPolynomialWords htable]
  rw [htable.1, listRow_zero, fieldOfBits_ofFn_eq_basisEquivBits_symm,
    basisEquivBits_symm_apply, ofList_take]
  exact eq_comm

attribute [local fun_prop] computableInPolyTime_evalPolynomialWords

/-- The complete fixed-point comparison is strict multitape oracle polynomial time in the
explicit encoded data, including the cost of making requests and reading the bounded replies. -/
theorem isOraclePPTOn_check {Op : Type} [DecidableEq Op] [Finite Op]
    (labelChannel comparisonChannel : Op) :
    IsOraclePPTOn enc encBool (check labelChannel comparisonChannel) := by
  have _ := isOraclePPTOn_readAffineLabels labelChannel
    (enc_slots_polyTime .id') (enc_modulusTail_polyTime .id') (enc_point_polyTime .id')
  realize_ppt [check, agrees]

end AffineWordComparison

end Cslib.PCP
