/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawEntryFrame
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawGraphEntry
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.DPi

/-!
# Fixed-width guesses for a torus entry

Coordinates and exponents occupy fixed slots. The residue and comparison guesses
are literal bit strings, including strings that do not represent valid residues.

## Main results

* `length_publicTorusEntryOfGuesses_le` bounds the full framed length including both basis tables.
* `publicTorusEntryOfGuesses_raw` recovers the raw query when the shifted coordinates
  and exponents fit their slots.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable
open Cslib.ForMathlib.FiniteField.Laurent
open CartierRow Turing.MultiTapeTM Cslib.Encoding
open Cslib.BitString

variable {k ι : Type*} [Field k] [Finite k] [Fintype ι] [DecidableEq ι] {p a b : ℕ}
  [Fact p.Prime] [CharP k p] [Algebra (ZMod p) k]

/-- The fixed-width representation of one shifted support row and its torus digits. -/
@[expose] def publicTorusAxisOfBits (row : EntryCoordinateQuery) (I M : ℕ)
    (point : List (List Bool)) : PublicTorusAxis :=
  ⟨row.power, row.width, row.unitOrder, row.offset, lowBits I row.source,
    lowBits I row.target, lowBits M row.monomial, point⟩

/-- Fill the public frame with fixed-width rows and the literal torus and comparison bits. -/
@[expose] noncomputable def publicTorusEntryOfGuesses {c : ℕ} (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W coordWidth monomialWidth : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (words : Option ι → Fin b → BitString (Nat.clog 2 p))
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (guess : BitString (Nat.clog 2 p)) :
    PublicTorusEntry :=
  let raw := rawTorusEntryOfGuesses e B u S H W V i j μ words code guess
  let N := Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ
  { modulus := raw.modulus
    digits := raw.digits
    one := raw.one
    sourceRows := raw.sourceRows
    targetRows := raw.targetRows
    source := lowBits (Nat.clog 2 a) i.2.val
    target := lowBits (Nat.clog 2 a) j.2.val
    code := code
    guess := List.ofFn guess
    axes := List.ofFn fun l =>
      let row := entryCoordinateOfIndices (p ^ u) S N H i j μ (e.symm l)
      publicTorusAxisOfBits row coordWidth monomialWidth
        (List.ofFn fun r : Fin b => List.ofFn (words (e.symm l) r)) }

/-- Length bound for a public torus entry with `c` axes, `a` basis vectors of index width `A`,
prime width `P`, field word width `W`, `b` digits per torus point, coordinate queries of
length at most `Q`, index and exponent widths `I` and `M`, and a circuit code of length
`code`. -/
@[expose] def publicTorusEntryBound (c a A P W b Q I M code : ℕ) : ℕ :=
  let C := b * (2 * P + 1)
  let Ax := c * (2 * (Q + 4 * I + 2 * M + C + 1) + 1)
  11 + 3 * P + 2 * W + 2 * Ax + 2 * C + 4 * (a * (2 * C + 1)) + 4 * A + 2 * code

/-- The public frame charges fixed-width index and exponent words, the auxiliary coordinate
vectors, both rectangular basis tables, and the serialized arithmetic circuit. -/
theorem length_publicTorusEntryOfGuesses_le {c : ℕ} (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S H W I M Q : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (words : Option ι → Fin b → BitString (Nat.clog 2 p))
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (guess : BitString (Nat.clog 2 p))
    (hQ : ∀ l, (encEntryCoordinateQuery (entryCoordinateOfIndices (p ^ u) S
      (Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ) H i j μ l)).length ≤ Q) :
    (encPublicTorusEntry
      (publicTorusEntryOfGuesses e B u S H W I M V i j μ words code guess)).length ≤
      publicTorusEntryBound c a (Nat.clog 2 a) (Nat.clog 2 p) W b Q I M
        (Circuit.encCode (ArithOp.encoding encNat) code).length := by
  let P := Nat.clog 2 p
  let C := b * (2 * P + 1)
  let A := c * (2 * (Q + 4 * I + 2 * M + C + 1) + 1)
  change _ ≤ 11 + 3 * P + 2 * W + 2 * A + 2 * C + 4 * (a * (2 * C + 1)) + 4 * Nat.clog 2 a +
    2 * (Circuit.encCode (ArithOp.encoding encNat) code).length
  let input := publicTorusEntryOfGuesses e B u S H W I M V i j μ words code guess
  have hp : (encNat input.modulus).length ≤ P + 1 :=
    length_encNat_le_of_le_two_pow (Nat.le_pow_clog Nat.one_lt_two p)
  have hW : (encUnary input.digits).length = W := by
    change (encUnary W).length = W
    simp [encUnary_apply]
  have hi : (encBits input.source).length = Nat.clog 2 a := length_lowBits _ _
  have hj : (encBits input.target).length = Nat.clog 2 a := length_lowBits _ _
  have hg : (encBits input.guess).length = P := List.length_ofFn
  have hOne : (encList encNat input.one).length ≤ C := length_torusRow_le _
  have hSrc : (encList (encList encNat) input.sourceRows).length ≤ a * (2 * C + 1) :=
    length_encFinFn_le a (encList encNat) _ fun _ => length_torusRow_le _
  have hDst : (encList (encList encNat) input.targetRows).length ≤ a * (2 * C + 1) :=
    length_encFinFn_le a (encList encNat) _ fun _ => length_torusRow_le _
  have hAx : (encList encPublicTorusAxis input.axes).length ≤ A := by
    apply length_encFinFn_le
    intro l
    have hq := hQ (e.symm l)
    simp only [encEntryCoordinateQuery_apply, encEntryCoordinateQueryFields, length_encProd] at hq
    have hpoint :
        (encList encBits (List.ofFn fun d : Fin b => List.ofFn (words (e.symm l) d))).length ≤ C :=
      length_encFinFn_le b encBits _ fun _ => List.length_ofFn.le
    simp only [publicTorusAxisOfBits, encPublicTorusAxis_apply, encPublicTorusAxisFields,
      length_encProd, Turing.MultiTapeTM.encBits_apply, length_lowBits]
    omega
  change (encPublicTorusEntry input).length ≤ _
  simp only [encPublicTorusEntry_apply, encPublicTorusEntryFields, length_encProd]
  have hcode : input.code = code := rfl
  rw [hcode]
  omega

/-- Decoding the literal public words recovers the raw entry for the same guesses. -/
theorem publicTorusEntryOfGuesses_raw {c H : ℕ} (e : Option ι ≃ Fin c)
    (B : Module.Basis (Fin a) (ZMod p) k) (u S W I M : ℕ)
    (V : Module.Basis (Fin b) (ZMod p) (EvaluationField k p ((p ^ u - 1) * S)))
    (i j : Index ι (Fin a) H) (μ : Option ι → ℕ)
    (words : Option ι → Fin b → BitString (Nat.clog 2 p))
    (code : List (ArithOp ℕ × List ℕ) × List ℕ) (guess : BitString (Nat.clog 2 p))
    (hI : 2 * H < 2 ^ I) (hM : ∀ l, μ l < 2 ^ M) :
    (publicTorusEntryOfGuesses e B u S H W I M V i j μ words code guess).raw =
      rawTorusEntryOfGuesses e B u S H W V i j μ words code guess := by
  have hi : i.2.val < 2 ^ Nat.clog 2 a :=
    i.2.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two a)
  have hj : j.2.val < 2 ^ Nat.clog 2 a :=
    j.2.isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two a)
  have hs (l : Option ι) :
      (entryCoordinateOfIndices (p ^ u) S (Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ)
        H i j μ l).source < 2 ^ I := (storedCoordinate_le i l).trans_lt hI
  have ht (l : Option ι) :
      (entryCoordinateOfIndices (p ^ u) S (Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ)
        H i j μ l).target < 2 ^ I := (storedCoordinate_le j l).trans_lt hI
  simp only [publicTorusEntryOfGuesses, PublicTorusEntry.raw, ofBits_lowBits hi, ofBits_lowBits hj,
    ofBits_ofFn, rawTorusEntryOfGuesses, rawTorusEntryOfIndices, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext l
  simp only [Function.comp_apply, PublicTorusAxis.raw, publicTorusAxisOfBits,
    ofBits_lowBits (hs (e.symm l)), ofBits_lowBits (ht (e.symm l)), List.map_ofFn]
  have hMl : (entryCoordinateOfIndices (p ^ u) S
      (Nat.card (EvaluationField k p ((p ^ u - 1) * S))ˣ) H i j μ (e.symm l)).monomial <
        2 ^ M := hM (e.symm l)
  rw [ofBits_lowBits hMl]
  simp only [Function.comp_def, ofBits_ofFn]

end Cslib.Circuits.Arithmetic.ParseTable
