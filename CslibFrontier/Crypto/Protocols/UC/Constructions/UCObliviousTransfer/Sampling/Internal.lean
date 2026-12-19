/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.DualMode
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp

/-!
# Internal Sampling-Bridge Combinators for PVW08 OT

Private Layer-A `sampleExp`-to-uniform `CloseTo` bind combinators, CRS/encoding canonicality
helpers, and dyadic budget arithmetic shared by `UCObliviousTransfer.Sampling.Protocol` and
`UCObliviousTransfer.Sampling.Simulator`. Never re-exported publicly by
`UCObliviousTransfer.Sampling`.
-/

public section

namespace Cslib.Crypto.Protocols.UC.PVWOTInternal

open Cslib.Crypto Probability
open scoped ENNReal NNReal

/-- Add two `ℝ≥0∞`-coerced dyadic error terms sharing the denominator `2 ^ κ`. -/
theorem coe_div_two_pow_add (a b : ℝ≥0) (κ : ℕ) :
    (((a / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) + (((b / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) =
      ((((a + b) / 2 ^ κ : ℝ≥0) : ℝ≥0∞)) := by
  rw [← ENNReal.coe_add, ← add_div]

/-- Replace one `F.sampleExp κ desc` draw by a uniform `ZMod (F.order desc)` draw across
`ε`-close continuations, incurring `1 / 2 ^ κ` statistical distance. -/
theorem closeTo_sampleExp_bind {α : Type} (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) {ε : ℝ≥0∞} (f g : ZMod (F.order desc) → PMF α)
    (hf : ∀ r, CloseTo (f r) (g r) ε) :
    CloseTo ((F.sampleExp κ desc).eval.bind fun r => f (r : ZMod (F.order desc)))
      ((PMF.uniformOfFintype (ZMod (F.order desc))).bind g)
      ((((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) := by
  have hL : ((F.sampleExp κ desc).eval.bind fun r => f (r : ZMod (F.order desc))) =
      ((F.sampleExp κ desc).eval.map (Nat.cast : ℕ → ZMod (F.order desc))).bind f := by
    rw [PMF.bind_map]
    rfl
  rw [hL]
  exact (F.closeTo_uniform_sampleExp κ desc).symm.bind fun r _ => hf r

/-- Replace two independent `F.sampleExp κ desc` draws by uniform `ZMod (F.order desc)` draws
across `ε`-close continuations, incurring `2 / 2 ^ κ` statistical distance. -/
theorem closeTo_sampleExp_bind2 {α : Type} (F : PrimeOrderGroupFamily) (desc : F.Desc)
    (κ : ℕ) {ε : ℝ≥0∞} (f g : ZMod (F.order desc) → ZMod (F.order desc) → PMF α)
    (hf : ∀ r₁ r₂, CloseTo (f r₁ r₂) (g r₁ r₂) ε) :
    CloseTo
      ((F.sampleExp κ desc).eval.bind fun r₁ =>
        (F.sampleExp κ desc).eval.bind fun r₂ =>
          f (r₁ : ZMod (F.order desc)) (r₂ : ZMod (F.order desc)))
      ((PMF.uniformOfFintype (ZMod (F.order desc))).bind fun r₁ =>
        (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun r₂ => g r₁ r₂)
      ((((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + ε) := by
  have h2 : (((2 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) =
      (((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) + (((1 : ℝ≥0) / 2 ^ κ : ℝ≥0) : ℝ≥0∞) := by
    rw [coe_div_two_pow_add, one_add_one_eq_two]
  rw [h2, add_assoc]
  exact closeTo_sampleExp_bind F desc κ
    (fun r₁ => (F.sampleExp κ desc).eval.bind fun r₂ => f r₁ (r₂ : ZMod (F.order desc)))
    (fun r₁ => (PMF.uniformOfFintype (ZMod (F.order desc))).bind fun r₂ => g r₁ r₂)
    fun r₁ => closeTo_sampleExp_bind F desc κ (f r₁) (g r₁) fun r₂ => hf r₁ r₂

/-- The DDH CRS triple `(g^a, g^b, (g^a)^b)` built via `F.smul` equals
`crsOfExponents F desc a b (a * b)`. -/
theorem ddhCRS_eq_crsOfExponents (F : PrimeOrderGroupFamily) (desc : F.Desc) (a b : ℕ) :
    ({ h := F.smul (desc, a, F.encode desc (F.generator desc)),
       u := F.smul (desc, b, F.encode desc (F.generator desc)),
       v := F.smul (desc, b, F.smul (desc, a, F.encode desc (F.generator desc))) } : CRSTriple) =
      crsOfExponents F desc (a : ZMod (F.order desc)) (b : ZMod (F.order desc))
        ((a : ZMod (F.order desc)) * (b : ZMod (F.order desc))) := by
  simp only [crsOfExponents, F.smul_encode, smul_smul, mul_comm]

/-- A receiver message passing both `F.isElem` checks is the encoding of two group elements. -/
theorem exists_encode_of_isElem_recvMsg (F : DecodablePrimeOrderGroupFamily) (desc : F.Desc)
    {pk : PVWRecvMsg} (h : (F.isElem (desc, pk.a) && F.isElem (desc, pk.b)) = true) :
    ∃ ga gb : F.Carrier desc, pk = { a := F.encode desc ga, b := F.encode desc gb } := by
  obtain ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ga, hga⟩ := (F.isElem_eq_true_iff desc pk.a).mp ha
  obtain ⟨gb, hgb⟩ := (F.isElem_eq_true_iff desc pk.b).mp hb
  cases pk
  exact ⟨ga, gb, congrArg₂ PVWRecvMsg.mk hga.symm hgb.symm⟩

end Cslib.Crypto.Protocols.UC.PVWOTInternal
