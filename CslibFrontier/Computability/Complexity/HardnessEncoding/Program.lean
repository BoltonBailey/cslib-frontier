/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.Schedule
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
public import CslibFrontier.Computability.Complexity.AffineDisperser.Coordinates
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Enumeration
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Foundations.FieldTheory.Finite.Basic

/-!
# The worst-case-to-average-case encoding as a program on bit lists

The encoded slices `Cslib.HardnessEncoding.encodedSlice L M` of a language `L` are computed by a
program on bit lists (`Cslib.HardnessEncoding.encodedProgram`) that makes `2 ^ (M b)` queries to a
decider of `L` and otherwise only does arithmetic in the explicit binary field `Cslib.BinaryField`
of degree `w = 4 b`, in coordinates:

* the modulus is found by trial division (`Cslib.leastIrreducibleCode`), and the
  multiplication table of the power basis lists the remainders of `X ^ (u + v)`
  (`Cslib.BinaryField.fieldTable`, `Cslib.BinaryField.isMulTable_fieldTable`);
* sums are `Cslib.BitString.listXor`, products `Cslib.BinaryField.fieldMul`, and inverses the
  powers `y ^ (2 ^ w - 2)` (`Cslib.HardnessEncoding.fieldInv`);
* the Lagrange basis polynomial of a node `a` among the embedded bit strings of length `b`, at a
  point `t`, is the product of `t - a'` over the other nodes `a'`, divided by the product of
  `a - a'` (`Cslib.HardnessEncoding.lagrangeVal`);
* the low-degree extension of the truth table at a point is the sum, over the inputs `z` accepted
  by the decider, of the products over the blocks of `z` of the Lagrange basis polynomials
  (`Cslib.HardnessEncoding.ldeVal`), and the output is the parity of the bits of that value
  selected by the last `w` input bits (`Cslib.BitString.listDot`, the parity of the
  coordinates selected by a bit list).

On every input `y`, with the length parameter `|y|`, the program computes the encoded slice of `L`
at length `|y|` (`Cslib.HardnessEncoding.encodedProgram_eq`).

## Main definitions

* `Cslib.HardnessEncoding.lagrangeVal`: a Lagrange basis polynomial at a point, in coordinates.
* `Cslib.HardnessEncoding.interpolateVal` evaluates a list of node-value pairs at a point.
* `Cslib.HardnessEncoding.ldeVal`: the low-degree extension of a truth table at a point.
* `Cslib.HardnessEncoding.encodedProgram`: the program.

## Main results

* `Cslib.HardnessEncoding.fieldOfBits_fieldInv`: coordinate inversion computes `x⁻¹` in
  `Cslib.BinaryField w` for `2 ≤ w`.
* `Cslib.HardnessEncoding.fieldOfBits_ldeVal`: the program computes the low-degree extension.
* `Cslib.HardnessEncoding.fieldOfBits_interpolateVal` identifies the coordinate sum with
  Lagrange interpolation.
* `Cslib.HardnessEncoding.encodedProgram_eq`: the program computes the encoded slices.

## References

* [M. Sudan, L. Trevisan, S. Vadhan, *Pseudorandom generators without the XOR lemma*]
  [SudanTrevisanVadhan2001]
* [R. Lidl, H. Niederreiter, *Finite Fields*, Chapters 1 and 3][LidlNiederreiter1997]
-/

@[expose] public section

open Cslib.BinaryField

namespace Cslib.HardnessEncoding

open Finset Polynomial Cslib.AffineDisperser Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.BitString (listDot bitEquiv bitEquiv_symm_false bitEquiv_symm_true listXor)

/-! ### The program -/

/-- The inverse in coordinates: `y ^ (2 ^ w - 2)`, as the square of `y ^ (2 ^ (w - 1) - 1)`. -/
def fieldInv (tab : List (List (List Bool))) (w : ℕ) (y : List Bool) : List Bool :=
  fieldMul tab (powerPred tab y (w - 2)) (powerPred tab y (w - 2))

/-- The product of `t + a'` over the words `a'` of `E` other than `a`, in coordinates. -/
def lagrangeNum (tab : List (List (List Bool))) (w : ℕ) (E : List (List Bool))
    (a t : List Bool) : List Bool :=
  E.foldl (fun acc a' => if a' = a then acc else fieldMul tab acc (listXor w [t, a'])) [true]

/-- **A Lagrange basis polynomial at a point, in coordinates**: the value at `t` of the Lagrange
basis polynomial of the node `a` among the nodes `E`. -/
def lagrangeVal (tab : List (List (List Bool))) (w : ℕ) (E : List (List Bool))
    (a t : List Bool) : List Bool :=
  fieldMul tab (lagrangeNum tab w E a t) (fieldInv tab w (lagrangeNum tab w E a a))

/-- Evaluate the interpolant of a list of coordinate-word pairs. Each pair gives a node
followed by its value. -/
def interpolateVal (tab : List (List (List Bool))) (w : ℕ)
    (samples : List (List Bool × List Bool)) (t : List Bool) : List Bool :=
  listXor w (samples.map fun (a, y) =>
    fieldMul tab (lagrangeVal tab w (samples.map Prod.fst) a t) y)

/-- The product over the blocks `i < M` of `z` of the Lagrange basis polynomial of block `i` at
the point `xs i`. -/
def termVal (tab : List (List (List Bool))) (w b M : ℕ) (E xs : List (List Bool))
    (z : List Bool) : List Bool :=
  (List.range M).foldl
    (fun acc i =>
      fieldMul tab acc (lagrangeVal tab w E (BitString.listBlock b z i) (xs.getD i []))) [true]

/-- **The low-degree extension at a point, in coordinates**: the sum of the terms of the inputs
`pts` accepted by the truth table. -/
def ldeVal (tab : List (List (List Bool))) (w b M : ℕ) (E pts xs : List (List Bool)) :
    List Bool :=
  listXor w (pts.map (termVal tab w b M E xs))

/-- **The encoding program given an explicit list of accepted points** `pts` and block length `b`:
on input `y`, the parity of the bits, selected by the last `w = 4 b` bits of `y`, of the
low-degree extension over the binary field of degree `w` of `pts`, at the point whose coordinates
are the first `M` blocks of `w` bits of `y`. -/
def encodedProgramFromPts (M : ℕ) (pts : List (List Bool)) (y : List Bool) (b : ℕ) : Bool :=
  if b = 0 then false else
    listDot ((y.drop (M * (4 * b))).take (4 * b))
      (ldeVal (fieldTable (4 * b)) (4 * b) b M (BitString.enumList b) pts
        ((List.range M).map fun i => (y.drop (i * (4 * b))).take (4 * b)))

/-- **The encoding program** with block length `b`: on the input `y`, the parity of the bits,
selected by the last `w = 4 b` bits of `y`, of the low-degree extension over the binary field of
degree `w` of the truth table of `gL` on `M b` bits, at the point whose coordinates are the first
`M` blocks of `w` bits of `y`. -/
def encodedProgramAt (M : ℕ) (gL : List Bool → Bool) (y : List Bool) (b : ℕ) : Bool :=
  encodedProgramFromPts M ((BitString.enumList (M * b)).filter fun z => gL (z.take (M * b))) y b

/-- **The encoding program** with length parameter `ℓ`: block length `blockLength M ℓ`. -/
def encodedProgram (M : ℕ) (gL : List Bool → Bool) (y : List Bool) (ℓ : ℕ) : Bool :=
  encodedProgramAt M gL y (blockLength M ℓ)

/-! ### The explicit binary field in coordinates -/

local notation "𝔅" => BinaryField.basis

variable {w : ℕ}

/-- Addition in coordinates: `listXor w [a, b]` has the sum of the coordinates. -/
private theorem fieldOfBits_listXor_pair (hw : w ≠ 0) (a b : List Bool) :
    fieldOfBits (𝔅 hw) (listXor w [a, b]) = fieldOfBits (𝔅 hw) a + fieldOfBits (𝔅 hw) b := by
  rw [fieldOfBits_listXor]
  simp

/-- In a field of `2 ^ w` elements, `w ≥ 2`, the inverse is the power `2 ^ w - 2`. -/
theorem fieldOfBits_fieldInv (hw : 2 ≤ w) {tab : List (List (List Bool))}
    (htab : IsMulTable (𝔅 (by omega : w ≠ 0)) tab) (a : List Bool) :
    fieldOfBits (𝔅 (by omega : w ≠ 0)) (fieldInv tab w a) =
      (fieldOfBits (𝔅 (by omega : w ≠ 0)) a)⁻¹ := by
  have hw0 : w ≠ 0 := by omega
  rw [fieldInv, fieldOfBits_fieldMul htab, fieldOfBits_powerPred htab, ← pow_add,
    show w - 2 + 1 = w - 1 by omega]
  have hq : Fintype.card (BinaryField w) = 2 ^ w := BinaryField.card hw0
  have he : 2 ^ (w - 1) - 1 + (2 ^ (w - 1) - 1) = 2 ^ w - 2 := by
    have h1 : 2 ^ w = 2 * 2 ^ (w - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ w)]
    have h2 : 1 ≤ 2 ^ (w - 1) := Nat.one_le_two_pow
    omega
  rw [he]
  generalize fieldOfBits (𝔅 hw0) a = x
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, inv_zero, zero_pow]
    have : 4 ≤ 2 ^ w := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
    omega
  · exact hq ▸ Cslib.ForMathlib.FiniteField.pow_card_sub_two_eq_inv x hx

/-! ### Correctness -/

/-- The embedded bit string is the element with its bits as coordinates. -/
private theorem embed_eq_fieldOfBits (hw : w ≠ 0) {b : ℕ} (hbw : b ≤ w) (a : BitString b) :
    BinaryField.embed hw hbw a = fieldOfBits (𝔅 hw) (List.ofFn a) := by
  rw [BinaryField.embed_apply, fieldOfBits_basis]
  congr 1 with j : 1
  split_ifs with hj
  · exact (List.getD_ofFn_of_lt a hj false).symm
  · exact (List.getD_eq_default _ _ (by simp; omega)).symm

/-- The numerator of a Lagrange basis polynomial: the product of `t - a'` over the other nodes. -/
private theorem fieldOfBits_lagrangeNum {ι : Type*} [DecidableEq ι] (hw : w ≠ 0)
    {tab : List (List (List Bool))}
    (htab : IsMulTable (𝔅 hw) tab) (v : ι ↪ List Bool) (nodes : List ι) (hn : nodes.Nodup)
    (a : ι) (t : List Bool) :
    fieldOfBits (𝔅 hw) (lagrangeNum tab w (nodes.map v) (v a) t) =
      ∏ a' ∈ nodes.toFinset.erase a, (fieldOfBits (𝔅 hw) t - fieldOfBits (𝔅 hw) (v a')) := by
  classical
  rw [lagrangeNum, List.foldl_map]
  simp only [v.injective.eq_iff]
  rw [fieldOfBits_foldl_ite htab (· = a), fieldOfBits_one, one_mul,
    ← List.prod_toFinset _ (hn.filter _)]
  have hset : (nodes.filter fun x => !decide (x = a)).toFinset = nodes.toFinset.erase a := by
    ext x
    simp [and_comm]
  rw [hset]
  refine Finset.prod_congr rfl fun a' _ => ?_
  rw [fieldOfBits_listXor_pair, CharTwo.sub_eq_add]

/-- Evaluate a Lagrange basis polynomial for the given list of node indices and coordinate words.
The multiplication table describes the power basis of the binary field. -/
theorem fieldOfBits_lagrangeVal_of_nodes {ι : Type*} [DecidableEq ι] (hw : 2 ≤ w)
    {tab : List (List (List Bool))} (htab : IsMulTable (𝔅 (by omega : w ≠ 0)) tab)
    (v : ι ↪ List Bool) (nodes : List ι) (hn : nodes.Nodup) (a : ι) (t : List Bool) :
    fieldOfBits (𝔅 (by omega : w ≠ 0)) (lagrangeVal tab w (nodes.map v) (v a) t) =
      (Lagrange.basis nodes.toFinset (fieldOfBits (𝔅 (by omega : w ≠ 0)) ∘ v) a).eval
        (fieldOfBits (𝔅 (by omega : w ≠ 0)) t) := by
  have hw0 : w ≠ 0 := by omega
  rw [lagrangeVal, fieldOfBits_fieldMul htab, fieldOfBits_fieldInv hw htab,
    fieldOfBits_lagrangeNum hw0 htab _ _ hn, fieldOfBits_lagrangeNum hw0 htab _ _ hn,
    Lagrange.eval_basis, prod_div_distrib, div_eq_mul_inv]
  rfl

/-- **A Lagrange basis polynomial at a point**: `lagrangeVal` computes the value at `t` of the
Lagrange basis polynomial of the node `a` among the embedded bit strings of length `b`. -/
theorem fieldOfBits_lagrangeVal (hw : 2 ≤ w) {b : ℕ} (hbw : b ≤ w) (a : BitString b)
    (t : List Bool) :
    fieldOfBits (𝔅 (by omega : w ≠ 0))
        (lagrangeVal (fieldTable w) w (BitString.enumList b) (List.ofFn a) t) =
      (Lagrange.basis univ (BinaryField.embed (by omega : w ≠ 0) hbw) a).eval
        (fieldOfBits (𝔅 (by omega : w ≠ 0)) t) := by
  classical
  have hw0 : w ≠ 0 := by omega
  let v : BitString b ↪ List Bool := ⟨List.ofFn, List.ofFn_injective⟩
  have hs : (BitString.enum b).toFinset = univ := by ext; simp
  have he : fieldOfBits (𝔅 hw0) ∘ v = BinaryField.embed hw0 hbw :=
    funext fun x => (embed_eq_fieldOfBits hw0 hbw x).symm
  change fieldOfBits (𝔅 hw0) (lagrangeVal (fieldTable w) w _ (v a) t) = _
  rw [BitString.enumList_eq_map_ofFn]
  exact (fieldOfBits_lagrangeVal_of_nodes hw (isMulTable_fieldTable hw0) v
    (BitString.enum b) (BitString.nodup_enum b) a t).trans (by rw [hs, he])

/-- Decoding the program result gives the evaluation of Mathlib's Lagrange expression.
Interpreting that expression as an interpolant requires distinct decoded nodes. The injection
`v` and `nodes.Nodup` give distinct raw words, which can still coincide after decoding.
For example, at width three, `[true]` and `[true, false, false]` decode to the same element. -/
theorem fieldOfBits_interpolateVal {ι : Type*} [DecidableEq ι] (hw : 2 ≤ w)
    {tab : List (List (List Bool))} (htab : IsMulTable (𝔅 (by omega : w ≠ 0)) tab)
    (v : ι ↪ List Bool) (nodes : List ι) (hn : nodes.Nodup) (r : ι → List Bool)
    (t : List Bool) :
    let decode := fieldOfBits (𝔅 (by omega : w ≠ 0))
    decode (interpolateVal tab w (nodes.map fun i => (v i, r i)) t) =
      (Lagrange.interpolate nodes.toFinset (decode ∘ v) (decode ∘ r)).eval (decode t) := by
  dsimp only
  rw [interpolateVal, fieldOfBits_listXor]
  simp only [List.map_map]
  let decode := fieldOfBits (𝔅 (by omega : w ≠ 0))
  change (nodes.map fun i => decode
    (fieldMul tab (lagrangeVal tab w (nodes.map v) (v i) t) (r i))).sum = _
  simp_rw [decode, fieldOfBits_fieldMul htab,
    fieldOfBits_lagrangeVal_of_nodes hw htab v nodes hn]
  rw [← List.sum_toFinset _ hn, Lagrange.interpolate_apply, eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [eval_mul, eval_C, Function.comp_apply, mul_comm]

/-- **A term of the extension**: `termVal` computes the product over the blocks of `z` of the
Lagrange basis polynomials at the coordinates of the point. -/
private theorem fieldOfBits_termVal (hw : 2 ≤ w) {M b : ℕ} (hbw : b ≤ w) (xs : List (List Bool))
    (z : BitString (M * b)) :
    fieldOfBits (𝔅 (by omega : w ≠ 0))
        (termVal (fieldTable w) w b M (BitString.enumList b) xs (List.ofFn z)) =
      ∏ i : Fin M, (Lagrange.basis univ (BinaryField.embed (by omega : w ≠ 0) hbw)
        (BitString.block z i)).eval (fieldOfBits (𝔅 (by omega : w ≠ 0)) (xs.getD i [])) := by
  have hw0 : w ≠ 0 := by omega
  rw [termVal, fieldOfBits_foldl_fieldMul (isMulTable_fieldTable hw0), fieldOfBits_one, one_mul,
    ← List.prod_toFinset _ List.nodup_range, List.toFinset_range, Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [BitString.listBlock_ofFn, fieldOfBits_lagrangeVal hw]

/-- **The program computes the low-degree extension**: `ldeVal` on the accepted inputs of a
decider `gL` of `L` is the extension of the truth table of `L` on `M b` bits at the point with
coordinates `xs`. -/
theorem fieldOfBits_ldeVal (hw : 2 ≤ w) {M b : ℕ} (hbw : b ≤ w) {L : Language Bool}
    {gL : List Bool → Bool} (hgL : ∀ z, z ∈ L ↔ gL z = true) (xs : List (List Bool)) :
    fieldOfBits (𝔅 (by omega : w ≠ 0)) (ldeVal (fieldTable w) w b M (BitString.enumList b)
        ((BitString.enumList (M * b)).filter fun z => gL (z.take (M * b))) xs) =
      truthTableExtension (BinaryField.embed (by omega : w ≠ 0) hbw) (L.slice (M * b))
        fun i => fieldOfBits (𝔅 (by omega : w ≠ 0)) (xs.getD i []) := by
  classical
  have hw0 : w ≠ 0 := by omega
  set e := BinaryField.embed hw0 hbw
  set x : Fin M → BinaryField w := fun i => fieldOfBits (𝔅 hw0) (xs.getD i [])
  rw [ldeVal, fieldOfBits_listXor, List.map_map,
    BitString.enumList_eq_map_ofFn (M * b),
    List.filter_map, List.map_map]
  have hfilter : ((fun z : List Bool => gL (z.take (M * b))) ∘ List.ofFn) =
      fun z : BitString (M * b) => gL (List.ofFn z) := by
    funext z
    rw [Function.comp_apply, List.take_of_length_le (by simp)]
  rw [hfilter, ← List.sum_toFinset _ ((BitString.nodup_enum _).filter _)]
  simp only [Function.comp_apply, fieldOfBits_termVal hw hbw]
  rw [truthTableExtension, Code.lowDegreeExtension]
  rw [← Equiv.sum_comp BitString.blocksEquiv]
  simp only [Equiv.symm_apply_apply]
  simp only [BitString.blocksEquiv_apply, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun z _ => rfl
  ext z
  simp [Language.slice_eq_true_iff, hgL]

/-- The coordinates of block `i` of the input are its bits: the program reads the point of the
encoding. -/
theorem fieldOfBits_drop_take (hw : w ≠ 0) {M : ℕ} {y : List Bool}
    {Y : BitString (M * w + w)}
    (hY : ∀ k, Y k = y.getD k false) (i : Fin M) :
    fieldOfBits (𝔅 hw) ((y.drop (i * w)).take w) =
      (BitString.pointEquiv (BinaryField.equivBits hw).toEquiv).symm
        (fun k => Y (Fin.castAdd w k)) i := by
  rw [fieldOfBits_basis, BitString.pointEquiv_symm_apply]
  apply congrArg (BinaryField.equivBits hw).symm
  funext j
  rw [BitString.block_apply, hY, Fin.val_castAdd, finProdFinEquiv_apply_val,
    List.getD_take_drop y (i * w) j.isLt false]
  congr 1
  ring

/-- The last `w` bits of the input, as a list. -/
theorem drop_take_eq_ofFn {M : ℕ} {y : List Bool} {Y : BitString (M * w + w)}
    (hY : ∀ k, Y k = y.getD k false) (hle : M * w + w ≤ y.length) :
    (y.drop (M * w)).take w = List.ofFn fun j => Y (Fin.natAdd (M * w) j) := by
  refine List.ext_getElem (by
    simp only [List.length_take, List.length_drop, List.length_ofFn]
    omega) fun j h₁ h₂ => ?_
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, hY, Fin.val_natAdd,
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn] at h₂; omega)]

/-- The parity selected by the last `w` bits is the dot product of the bits of the field element
with them. -/
theorem listDot_fieldOfBits (hw : w ≠ 0) {a : List Bool} (r : BitString w) :
    listDot (List.ofFn r) a = BinaryField.equivBits hw (fieldOfBits (𝔅 hw) a) ⬝ᵥ r := by
  rw [BitString.listDot_eq_sum_getD, List.length_ofFn, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_ofFn_of_lt _ j.isLt, equivBits_fieldOfBits, mul_comm]

/-- **The program computes the encoded slices**: on every input `y`, with a decider `gL` of `L`
and the length parameter `|y|`, the program returns the encoded slice of `L` at length `|y|`. -/
theorem encodedProgram_eq {L : Language Bool} {gL : List Bool → Bool}
    (hgL : ∀ z, z ∈ L ↔ gL z = true) (M : ℕ) (y : List Bool) :
    encodedProgram M gL y y.length = encodedSlice L M y.length fun i => y[i] := by
  rw [encodedProgram, encodedProgramAt, encodedProgramFromPts, encodedSlice]
  by_cases hb : blockLength M y.length = 0
  · rw [ite_eq_left hb, dite_eq_left hb]
  rw [ite_eq_right hb, dite_eq_right hb]
  have hw : 2 ≤ 4 * blockLength M y.length := by omega
  have hw0 : 4 * blockLength M y.length ≠ 0 := by omega
  have hle := encodedLength_le M y.length
  have hY : ∀ k, (fun i : Fin y.length => y[i]) (Fin.castLE hle k) = y.getD k false := fun k =>
    (List.getD_eq_getElem y false (by have := k.isLt; omega)).symm
  rw [hardnessEncode, drop_take_eq_ofFn hY hle, listDot_fieldOfBits hw0,
    fieldOfBits_ldeVal hw (by omega) hgL]
  apply congrArg (· ⬝ᵥ _)
  apply congrArg (BinaryField.equivBits hw0)
  apply congrArg (truthTableExtension _ _)
  funext i
  rw [List.getD_map_range _ [] i.isLt, fieldOfBits_drop_take hw0 hY]

end Cslib.HardnessEncoding
