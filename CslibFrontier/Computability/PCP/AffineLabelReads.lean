/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Languages.Probabilistic.Traverse.SupportWith
import CslibFrontier.Tactic.PolyTime

/-!
# Word queries for affine labeling

Each slot sends the fixed-width remainder for `scale * point + offset` to the labeling
oracle. The reader preserves slot order and reads at most the modulus degree in bits from
each reply. This is the labeling-query phase needed by the affine verifier in #8457.

## Main results

* `Cslib.PCP.AffineLabelSlot.mk_polyOfBits_address`: address semantics in the quotient ring.
* `Cslib.PCP.AffineLabelSlot.length_address`: address words have the modulus degree in bits.
* `Cslib.PCP.isOraclePPTOn_readAffineLabels`: strict oracle time for the reader.
-/

public section

namespace Cslib.PCP

open Probability Turing.MultiTapeTM ComputableInPolyTime

/-- The scale and offset of one affine labeling query, as binary coefficient words. -/
structure AffineLabelSlot where
  /-- Coefficients of the multiplier, in increasing degree order. -/
  scale : List Bool
  /-- Coefficients of the translation, in increasing degree order. -/
  offset : List Bool

namespace AffineLabelSlot

/-- The framed scale word followed by the unframed offset word. -/
enc_structure enc : AffineLabelSlot where
  scale : encBits, offset : encBits

/-- Compute the affine address in power-basis coordinates at the width of `modulusTail`.
The leading one of the monic modulus is implicit. -/
def address (slot : AffineLabelSlot) (modulusTail point : List Bool) : List Bool :=
  let g := modulusTail ++ [true]
  (modMulBits g (modBits g point) slot.scale).zipWith xor (modBits g slot.offset)

/-- The affine address has one bit per coefficient below the leading term of the modulus. -/
theorem length_address (slot : AffineLabelSlot) (modulusTail point : List Bool) :
    (slot.address modulusTail point).length = modulusTail.length := by
  have hwidth := (modMulBits_spec modulusTail _ slot.scale
    (length_modBits modulusTail point)).2.1
  rw [address, List.length_zipWith, hwidth, length_modBits, min_self]

/-- The address represents the affine map on the classes of the supplied coefficient words. -/
theorem mk_polyOfBits_address (slot : AffineLabelSlot) (modulusTail point : List Bool) :
    let g := polyOfBits (modulusTail ++ [true])
    AdjoinRoot.mk g (polyOfBits (slot.address modulusTail point)) =
      AdjoinRoot.mk g (polyOfBits slot.scale) * AdjoinRoot.mk g (polyOfBits point) +
        AdjoinRoot.mk g (polyOfBits slot.offset) := by
  dsimp only
  have hpoint := length_modBits modulusTail point
  obtain ⟨_, hwidth, hproduct⟩ :=
    modMulBits_spec modulusTail _ slot.scale hpoint
  rw [address, polyOfBits_zipWith_xor (hwidth.trans (length_modBits _ _).symm),
    map_add, hproduct, map_mul, mk_polyOfBits_modBits, mk_polyOfBits_modBits, mul_comm]

/-- Computing one affine address takes polynomial time in the supplied words. -/
@[fun_prop] theorem computableInPolyTime_address {α : Type} {input : α ↪ List Bool}
    {slot : α → AffineLabelSlot} {tail point : α → List Bool}
    (hslot : ComputableInPolyTime slot input enc)
    (htail : ComputableInPolyTime tail input encBits)
    (hpoint : ComputableInPolyTime point input encBits) :
    ComputableInPolyTime (fun a => (slot a).address (tail a) (point a)) input encBits := by
  unfold address
  have := BinaryField.computableInPolyTime_modBits
  have := BinaryField.computableInPolyTime_modMulBits
  fun_prop

end AffineLabelSlot

/-- Query the labeling channel in slot order, retaining the modulus-degree prefix of each reply. -/
def readAffineLabels {Op : Type} (channel : Op) (slots : List AffineLabelSlot)
    (modulusTail point : List Bool) : FunctionOracleComp Op (List (List Bool)) :=
  (slots.map fun slot => slot.address modulusTail point).mapM fun address =>
    List.take modulusTail.length <$> ProbOracleComp.query (channel, address)

/-- Reading the affine labels makes one word query per slot. -/
theorem isCostBounded_readAffineLabels {Op : Type} (coinCost : ℕ → ℕ) (queryCost : ℕ)
    (channel : Op) (slots : List AffineLabelSlot) (modulusTail point : List Bool) :
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (readAffineLabels channel slots modulusTail point) (slots.length * queryCost) := by
  unfold readAffineLabels
  have hlen : (slots.map fun slot => slot.address modulusTail point).length = slots.length :=
    List.length_map _
  rw [← hlen]
  refine OracleComp.IsCostBounded.mapM fun address _ => ?_
  simp only [OracleComp.isCostBounded_map_iff, ProbOracleComp.query]
  exact OracleComp.IsCostBounded.query (Sum.inr (channel, address))

/-- Each label request is determined by its slot and the supplied point. -/
theorem queriesSatisfy_readAffineLabels {Op : Type} (channel : Op)
    (slots : List AffineLabelSlot) (modulusTail point : List Bool)
    {allowed : Op × List Bool → Prop}
    (h : ∀ slot ∈ slots, allowed (channel, slot.address modulusTail point)) :
    (readAffineLabels channel slots modulusTail point).QueriesSatisfy allowed := by
  unfold readAffineLabels
  refine OracleComp.QueriesSatisfy.mapM fun address ha => ?_
  obtain ⟨slot, hs, rfl⟩ := List.mem_map.mp ha
  exact (OracleComp.queriesSatisfy_map_iff _ _).mpr
    (ProbOracleComp.QueriesSatisfy.query (h slot hs))

/-- The reader charges for constructing the addresses, issuing every query, and reading each
reply prefix. It runs in polynomial time on the supplied modulus, point and explicit slot list. -/
theorem isOraclePPTOn_readAffineLabels {Op α : Type} [DecidableEq Op] [Finite Op]
    (channel : Op) {input : α ↪ List Bool}
    {slots : α → List AffineLabelSlot} {modulusTail point : α → List Bool}
    (hslots : ComputableInPolyTime slots input (encList AffineLabelSlot.enc))
    (hmodulus : ComputableInPolyTime modulusTail input encBits)
    (hpoint : ComputableInPolyTime point input encBits) :
    IsOraclePPTOn input (encList encBits)
      (fun a => readAffineLabels channel (slots a) (modulusTail a) (point a)) := by
  exact IsOraclePPTOn.mapM_query_take channel (by polytime) (by polytime)

/-- Against fixed replies the reader returns the bounded reply words in slot order. -/
theorem run_readAffineLabels {Op : Type} (channel : Op) (slots : List AffineLabelSlot)
    (modulusTail point : List Bool) (reply : Op × List Bool → List Bool) :
    (readAffineLabels channel slots modulusTail point).run (fun q => pure (reply q)) =
      pure (slots.map fun slot =>
        (reply (channel, slot.address modulusTail point)).take modulusTail.length) := by
  simp only [readAffineLabels, ProbOracleComp.run_mapM, ProbOracleComp.run_map,
    ProbOracleComp.run_query, map_pure, List.mapM_pure, List.map_map, Function.comp_def]

end Cslib.PCP
