/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.GraphJacobian
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower

/-!
# Binary resources for the graph cut evaluator

This step of Sections 17–19 of [OpenAI2026HamiltonianPermanent] gives a binary
layout for the chart, compressed rows, displacement and field multiplication
data. Its length is polynomial in the number of parameters, basis dimension
and binary length of the prime.

## Main results

* `length_encBasisField_le_card_width` bounds one field word by five times the ceiling
  of the binary logarithm of the field size.
* `length_basisArithmeticAdvice_le` accounts for the multiplication table.
* `length_encGraphEvaluatorAdvice_le` includes the cost of framing the rows and displacement.
-/

public noncomputable section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Turing.MultiTapeTM

section Field

variable {E : Type} {p b : ℕ} [Fact p.Prime] [Field E] [Algebra (ZMod p) E]

/-- Store the prime-field coordinates in basis order as framed fixed-width
binary residues. Each residue uses `Nat.clog 2 p` bits. -/
@[expose] def encBasisField (B : Module.Basis (Fin b) (ZMod p) E) : E ↪ List Bool :=
  B.equivFun.toEquiv.toEmbedding.trans
    (encFinFn b ((ZMod.finEquiv p).symm.toEquiv.toEmbedding.trans (Cslib.Encoding.encFin p)))

/-- The field word includes the framing of every basis coordinate. -/
theorem length_encBasisField (B : Module.Basis (Fin b) (ZMod p) E) (a : E) :
    (encBasisField B a).length = b * (2 * Nat.clog 2 p + 1) := by
  change (encFinFn b _ (B.equivFun a)).length = _
  rw [length_encFinFn]
  simp [Cslib.Encoding.length_encFin]

/-- The shared field advice stores the modulus in binary, the coordinate word
of one, and a framed table of the products of pairs of basis elements. -/
def basisArithmeticAdvice (B : Module.Basis (Fin b) (ZMod p) E) : List Bool :=
  let e := encBasisField B
  encProd encNat (encProd e (encPi (Index := Fin b × Fin b) e))
    (p, 1, fun ij : Fin b × Fin b => B ij.1 * B ij.2)

/-- A dense multiplication tensor takes a quadratic number of basis words.
The binary modulus and the word for one are also charged. -/
theorem length_basisArithmeticAdvice_le (B : Module.Basis (Fin b) (ZMod p) E) :
    let w := b * (2 * Nat.clog 2 p + 1)
    (basisArithmeticAdvice B).length ≤
      2 * (Nat.clog 2 p + 1) + 1 + (b * b + 1) * (2 * w + 1) := by
  dsimp only
  rw [basisArithmeticAdvice, length_encProd, length_encProd, length_encBasisField]
  have hp := length_encNat_le_of_le_two_pow (Nat.le_pow_clog Nat.one_lt_two p)
  have hm := length_encPi_le (encBasisField B) (fun ij : Fin b × Fin b => B ij.1 * B ij.2)
    (fun _ => (length_encBasisField B _).le)
  simp only [Fintype.card_prod, Fintype.card_fin] at hm
  simp only [Nat.add_mul, one_mul]
  omega

end Field

variable {E I : Type} [Fintype I]

/-- The advice for all cleared equations in one chart. -/
structure GraphEvaluatorAdvice (I E : Type) where
  /-- The chart's coordinate with denominator one. -/
  chart : Option I
  /-- The compression data for each equation. -/
  rows : I → GraphCutAdvice I E
  /-- The displacement of each chart coordinate. -/
  displacement : I → E

/-- Encode the two scalar fields, then the framed table of linear coefficients. -/
enc_structure encGraphCutAdvice (e : E ↪ List Bool) : GraphCutAdvice I E where
  base : e,
  offset : e,
  linear : (encPi (Index := I) e)

/-- Encode the chart index, compressed rows and displacement in that order.
The chart index is encoded as the empty word or one tag followed by a fixed-width index. -/
enc_structure encGraphEvaluatorAdvice (e : E ↪ List Bool) : GraphEvaluatorAdvice I E where
  chart : (encSilentOption (Cslib.Encoding.encFintype I)),
  rows : (encPi (Index := I) (encGraphCutAdvice (I := I) e)),
  displacement : (encPi (Index := I) e)

/-- Bound the framed advice for a square cut system in terms of its field-word
length and number of parameters. -/
theorem length_encGraphEvaluatorAdvice_le (e : E ↪ List Bool) (a : GraphEvaluatorAdvice I E)
    {w : ℕ} (he : ∀ v, (e v).length ≤ w) :
    let h := Fintype.card I
    let row := (h + 3) * (2 * w + 1)
    (encGraphEvaluatorAdvice e a).length ≤
      2 * (Nat.clog 2 h + 1) + 1 + (2 * (h * (2 * row + 1)) + 1) + h * (2 * w + 1) := by
  dsimp only
  have hrow (r : GraphCutAdvice I E) :
      (encGraphCutAdvice e r).length ≤ (Fintype.card I + 3) * (2 * w + 1) := by
    rw [encGraphCutAdvice_apply, encGraphCutAdviceFields, length_encProd, length_encProd,
      Nat.add_mul]
    have h := length_encPi_le e r.linear (fun i => he (r.linear i))
    have hb := he r.base
    have ho := he r.offset
    dsimp only
    omega
  have hj : (encSilentOption (Cslib.Encoding.encFintype I) a.chart).length ≤
      Nat.clog 2 (Fintype.card I) + 1 := by
    cases a.chart <;> simp [Cslib.Encoding.length_encFintype]
  have hr := length_encPi_le (encGraphCutAdvice e) a.rows (fun i => hrow (a.rows i))
  have hv := length_encPi_le e a.displacement (fun i => he (a.displacement i))
  rw [encGraphEvaluatorAdvice_apply, encGraphEvaluatorAdviceFields, length_encProd, length_encProd]
  dsimp only
  omega

variable {p b : ℕ} [Fact p.Prime] [Field E] [Algebra (ZMod p) E]

private theorem natCard_eq_basisDim_pow (B : Module.Basis (Fin b) (ZMod p) E) :
    Nat.card E = p ^ b := by
  rw [Nat.card_congr B.equivFun.toEquiv, Nat.card_fun, Nat.card_fin,
    Nat.card_eq_fintype_card (α := ZMod p), ZMod.card]

/-- The framed basis representation uses at most five times the ceiling of the
binary logarithm of the field cardinality. -/
theorem length_encBasisField_le_card_width (B : Module.Basis (Fin b) (ZMod p) E) (a : E) :
    (encBasisField B a).length ≤ 5 * Nat.clog 2 (Nat.card E) := by
  let r := Nat.log 2 p
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp₀ : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hr : 1 ≤ r := Nat.le_log_of_pow_le (by decide) (by simpa using hp)
  have hw : Nat.clog 2 p ≤ r + 1 := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
    (Nat.lt_pow_succ_log_self Nat.one_lt_two p).le
  have hpow : 2 ^ (r * b) ≤ Nat.card E := by
    rw [natCard_eq_basisDim_pow B, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hp₀) b
  have hrb : r * b ≤ Nat.clog 2 (Nat.card E) := by
    simpa only [Nat.clog_pow _ _ Nat.one_lt_two] using Nat.clog_mono_right 2 hpow
  have hb : b ≤ r * b := by simpa only [one_mul] using Nat.mul_le_mul_right b hr
  have hwb : Nat.clog 2 p * b ≤ r * b + b := by
    simpa only [Nat.add_mul, one_mul] using Nat.mul_le_mul_right b hw
  rw [length_encBasisField, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, mul_comm b 2, Nat.mul_assoc,
    mul_comm b (Nat.clog 2 p)]
  omega

end Cslib.Circuits.Arithmetic.ParseTable
