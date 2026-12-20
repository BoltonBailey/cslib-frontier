/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.BitString.Enumeration
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Affine representation of wrapped de Bruijn neighbors

Represent a vertex by a binary payload and a cyclic layer. Pack the layer into the low
coefficients of a polynomial and the payload into the high coefficients. For a primitive
binary polynomial of degree `s`, there are `2^s - 1` nonzero powers of its root. Inserting
zero completes the `2^s` layers. The two transitions involving zero can be represented by
an extra constant term in the affine shifts. The clock constructor rounds the requested layer
count up to a power of two, with at least two layers, and finds the primitive modulus by search.

The resulting injective representation sends both wrapped de Bruijn neighbors into a
family of at most sixteen affine shifts in a larger polynomial quotient. This is the
algebraic step toward the short PCP construction in [BenSassonSudan2008], §5.2.
The source's count of distinct nonzero clock powers is off by one. Inserting zero
uses sixteen shifts in place of eight. The remaining construction is tracked in #8457.
The vertex encoding computes the layer coefficients by polynomial reduction and appends the
payload. The affine shift words represent the four correction coefficients in the same order
as the algebraic shift. The correction bits are read from the layer index, the highest layer
coefficient, and the last payload bit. Shifting the packed word by one position and adding
this correction computes the packed successor directly.
The target modulus search chooses a field with room for one additional coefficient beyond the
packed word when the packed vertex count is a power of two.
The verifier modulus search uses the query count and constraint degree bound to give the
larger field size required for the algebraic consistency check.

Unpacked, a vertex is a word of width `k + 1` with a cyclic layer, and each edge bit gives one
successor in the next layer. This is the wrapped de Bruijn graph of [BenSassonSudan2008],
§5.2, Definition 5.5, following [PolishchukSpielman1994]. Its routing rests on the de Bruijn
property: from any word, the `k + 1` edge bits of a walk determine its endpoint, and every
endpoint is reached by exactly one bit sequence.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnClockCode`: the binary polynomial code for the selected clock.
* `Cslib.PCP.wrappedDeBruijnClockTail`: its coefficient word without the leading one.
* `Cslib.PCP.wrappedDeBruijnClockOrder`: the multiplicative order of its root.
* `Cslib.PCP.wrappedDeBruijnTargetCode`: the binary polynomial code for the ambient field.
* `Cslib.PCP.wrappedDeBruijnVerifierFieldCode`: the modulus code for the verifier's ambient field.
* `Cslib.PCP.wrappedDeBruijnVerifierModulusTail`: the same modulus as a coefficient word with an
  implicit leading one.
* `Cslib.PCP.wrappedDeBruijnVertexWord`: the packed coefficients of a vertex.
* `Cslib.PCP.wrappedDeBruijnLayerIndex?`: recover the layer from the packed prefix.
* `Cslib.PCP.wrappedDeBruijnShiftWord`: the coefficients of an affine shift.
* `Cslib.PCP.wrappedDeBruijnCorrectionBits`: select the shift from a packed vertex and edge bit.
* `Cslib.PCP.wrappedDeBruijnNeighborWord`: compute the packed word of the successor.
* `Cslib.PCP.WrappedDeBruijnVertex`: words of width `k + 1` paired with `m + 1` cyclic layers.
* `Cslib.PCP.wrappedDeBruijnSuccessor`: the successor of a vertex along an edge bit.
* `Cslib.PCP.wrappedDeBruijnWalk`: the endpoint of the walk following a sequence of edge bits.

## Main results

* `Cslib.PCP.wrappedDeBruijnClockCode_spec`: the selected modulus supplies a full clock with at
  least `max layers 2` layers and fewer than twice that many.
* `Cslib.PCP.wrappedDeBruijnClockTail_spec`: the omitted-leading-bit encoding preserves the
  clock and its layer bounds, and the computed order is exact.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnClockCode`: the clock code can be computed in
  polynomial time from a unary layer request, with the result in unary.
* `Cslib.PCP.wrappedDeBruijnTargetCode_spec`: the selected target has more elements than the
  vertex count and at most twice as many.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnTargetCode`: the target code is polynomial-time
  in the unary vertex count.
* `Cslib.PCP.wrappedDeBruijnVerifierFieldCode_spec`: the field size lies in the consistency
  check's interval and strictly exceeds the evaluation-domain size.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnVerifierFieldCode`: the verifier code is
  polynomial-time in its unary parameters.
* `Cslib.PCP.wrappedDeBruijnVerifierModulusTail_spec`: appending the leading one gives the selected
  modulus polynomial. Its field has strictly more elements than the domain.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnVerifierModulusTail`: writing the tail takes
  polynomial time in the unary field parameters.
* `Cslib.PCP.polyOfBits_wrappedDeBruijnVertexWord`: interpreting the packed word gives the
  wrapped vertex polynomial.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnVertexWord`: the packing is polynomial-time
  in the modulus and payload words and the unary layer index.
* `Cslib.PCP.wrappedDeBruijnLayerIndex?_vertexWord`: the lookup inverts the layer packing.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnLayerIndex`: the lookup is polynomial-time
  in the word lengths and unary clock order.
* `Cslib.PCP.mk_polyOfBits_wrappedDeBruijnShiftWord`: the decoded word gives the affine shift.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnShiftWord`: computing the shift is polynomial
  in the word lengths and unary payload-width parameter.
* `Cslib.PCP.wrappedDeBruijnCorrectionBits_eq`: the four extracted bits encode the algebraic
  shift index.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCorrectionBits`: reading the correction bits
  is polynomial-time with unary clock parameters and a raw packed word.
* `Cslib.PCP.wrappedDeBruijnNeighborWord_eq`: the encoded affine step gives the packed word
  of the existing wrapped de Bruijn successor.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnNeighborWord`: the encoded step is polynomial
  in the input word lengths and unary order and layer.
* `Cslib.PCP.wrappedDeBruijnEmbedding_injective`: injectivity of the packed vertices.
* `Cslib.PCP.wrappedDeBruijnEmbedding_step`: the two neighbors use explicitly indexed shifts.
* `Cslib.PCP.wrappedDeBruijnEmbedding_evaluationDomain`: the packed vertices and their disjoint
  translate form the subspace of one wider coefficient block in the target quotient.
* `Cslib.PCP.wrappedDeBruijnEmbedding_evaluationDomain_enumList`: the fixed-width coefficient
  words enumerate the evaluation domain without duplicate residues.
* `Cslib.PCP.val_wrappedDeBruijnWalk_layer`: a walk of length `t` advances the layer by `t`.
* `Cslib.PCP.wrappedDeBruijnWalk_word`: after `k + 1` steps the word is the starting word plus
  the reversed bits.
* `Cslib.PCP.existsUnique_wrappedDeBruijnWalk`: between two vertices `k + 1` layers apart there
  is exactly one walk of length `k + 1`.
-/

public section

namespace Cslib.PCP

/-- Select a primitive binary modulus for a clock with the least power-of-two layer count at
least `max layers 2`. The result encodes the coefficients from the constant term upward. -/
@[expose]
def wrappedDeBruijnClockCode (layers : ℕ) : ℕ :=
  (BinaryField.findPrimitiveCode (2 ^ Nat.clog 2 (max layers 2))).getD 0

/-- The chosen polynomial is irreducible, and its quotient root gives a full clock with enough
layers. The clock size is less than twice the request after raising it to at least two. -/
theorem wrappedDeBruijnClockCode_spec (layers : ℕ) :
    let p := polyOfCode (wrappedDeBruijnClockCode layers)
    Irreducible p ∧ p.natDegree = Nat.clog 2 (max layers 2) ∧
      ∃ g : (AdjoinRoot p)ˣ, (g : AdjoinRoot p) = AdjoinRoot.root p ∧
        orderOf g + 1 = 2 ^ p.natDegree ∧
        max layers 2 ≤ orderOf g + 1 ∧ orderOf g + 1 < 2 * max layers 2 := by
  have hs : 0 < Nat.clog 2 (max layers 2) := Nat.clog_pos one_lt_two (by omega)
  obtain ⟨m, _, hfind, hirr, hdegree, horder⟩ := BinaryField.exists_findPrimitiveCode hs.ne'
  dsimp only
  rw [wrappedDeBruijnClockCode, hfind, Option.getD_some]
  let : Fact (Irreducible (polyOfCode m)) := ⟨hirr⟩
  let g := Units.mk0 (AdjoinRoot.root (polyOfCode m))
    fun h => (Nat.one_lt_two_pow hs.ne').ne (by simpa only [h, orderOf_zero, zero_add] using horder)
  have hg : orderOf g + 1 = 2 ^ Nat.clog 2 (max layers 2) := by
    rw [← orderOf_units, Units.val_mk0, horder]
  have hbelow := Nat.pow_pred_clog_lt_self 2 (show 1 < max layers 2 by omega)
  refine ⟨hirr, hdegree, g, rfl, hdegree ▸ hg, hg ▸ by nat_log, ?_⟩
  rw [hg, ← Nat.succ_pred_eq_of_pos hs, pow_succ]
  omega

/-- The selected clock modulus code is polynomial-time in the unary layer request.
The result is a unary polynomial code. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnClockCode :
    Turing.MultiTapeTM.ComputableInPolyTime wrappedDeBruijnClockCode
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  polytime [wrappedDeBruijnClockCode]

/-- Select the clock's little-endian coefficient word with the leading one omitted. -/
@[expose]
def wrappedDeBruijnClockTail (layers : ℕ) : List Bool :=
  (wrappedDeBruijnClockCode layers).bits.dropLast

/-- The multiplicative order of the selected clock root. There is one additional layer for
the zero field element. -/
@[expose]
def wrappedDeBruijnClockOrder (layers : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (max layers 2) - 1

/-- The executable clock word represents the same irreducible modulus polynomial as
`wrappedDeBruijnClockCode layers`, whose root has the selected order. The requested layers fit in
the clock, which uses fewer than twice as many layers as the request raised to at least two. -/
theorem wrappedDeBruijnClockTail_spec (layers : ℕ) :
    let tail := wrappedDeBruijnClockTail layers
    let p := polyOfBits (tail ++ [true])
    tail.length = Nat.clog 2 (max layers 2) ∧ Irreducible p ∧
      ∃ g : (AdjoinRoot p)ˣ, (g : AdjoinRoot p) = AdjoinRoot.root p ∧
        orderOf g + 1 = 2 ^ tail.length ∧ orderOf g = wrappedDeBruijnClockOrder layers ∧
        max layers 2 ≤ orderOf g + 1 ∧ orderOf g + 1 < 2 * max layers 2 ∧
        p = polyOfCode (wrappedDeBruijnClockCode layers) := by
  obtain ⟨hirr, hdegree, g, hg, hfull, hlo, hhi⟩ := wrappedDeBruijnClockCode_spec layers
  have hcode : wrappedDeBruijnClockCode layers ≠ 0 :=
    fun h => hirr.ne_zero (h.symm ▸ polyOfCode_zero)
  obtain ⟨_, hpoly, hlen⟩ := bits_dropLast_polyOfCode_spec hcode
  refine ⟨hlen.trans hdegree, ?_⟩
  rw [wrappedDeBruijnClockTail, hpoly]
  exact ⟨hirr, g, hg, hlen.symm ▸ hfull,
    Nat.eq_sub_of_add_eq (hfull.trans (congrArg (2 ^ ·) hdegree)), hlo, hhi, rfl⟩

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The selected clock coefficient word can be computed in polynomial time in the unary
layer request. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnClockTail :
    ComputableInPolyTime wrappedDeBruijnClockTail encUnary encBits :=
  ComputableInDegree.bitsDropLast.computableInPolyTime.comp
    (BinaryField.computableInPolyTime_bits_unary.comp
      computableInPolyTime_wrappedDeBruijnClockCode)

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The selected clock order has a polynomial-time unary output from the unary layer request. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnClockOrder :
    ComputableInPolyTime wrappedDeBruijnClockOrder encUnary encUnary := by
  have := unary_pow_clog_const (by polytime : ComputableInPolyTime (fun n => max n 2)
    encUnary encUnary) 2 2
  polytime [wrappedDeBruijnClockOrder]

/-- Choose the least-code irreducible modulus for the smallest binary field with strictly more
elements than the positive vertex count. A zero count returns the code zero. -/
@[expose]
def wrappedDeBruijnTargetCode (vertices : ℕ) : ℕ :=
  leastIrreducibleCode (4 * vertices) (Nat.log 2 vertices + 1)

/-- For zero vertices, `wrappedDeBruijnTargetCode 0` returns code `0`. -/
@[simp]
theorem wrappedDeBruijnTargetCode_zero : wrappedDeBruijnTargetCode 0 = 0 := rfl

/-- For a nonzero vertex count, `wrappedDeBruijnTargetCode vertices` decodes to the canonical
least irreducible polynomial of degree `Nat.log 2 vertices + 1`. -/
theorem polyOfCode_wrappedDeBruijnTargetCode {vertices : ℕ} (hv : vertices ≠ 0) :
    polyOfCode (wrappedDeBruijnTargetCode vertices) =
      leastIrreducible (Nat.log 2 vertices + 1) :=
  polyOfCode_leastIrreducibleCode (Nat.succ_ne_zero _) (by nat_log)

/-- The target field has degree one more than the floor binary logarithm of the vertex count.
In particular, for a full clock and packed width `n`, a vertex count of `2 ^ n` gives a field of
degree `n + 1` with exactly twice as many elements. -/
theorem wrappedDeBruijnTargetCode_spec {vertices : ℕ} (hv : vertices ≠ 0) :
    let q := polyOfCode (wrappedDeBruijnTargetCode vertices)
    Irreducible q ∧ q.natDegree = Nat.log 2 vertices + 1 ∧
      Nat.card (AdjoinRoot q) = 2 ^ q.natDegree ∧
      vertices < Nat.card (AdjoinRoot q) ∧ Nat.card (AdjoinRoot q) ≤ 2 * vertices := by
  have hd : Nat.log 2 vertices + 1 ≠ 0 := Nat.succ_ne_zero _
  have hcard : Nat.card (AdjoinRoot (leastIrreducible (Nat.log 2 vertices + 1))) =
      2 ^ (Nat.log 2 vertices + 1) :=
    Nat.card_eq_fintype_card.trans (BinaryField.card hd)
  dsimp only
  rw [polyOfCode_wrappedDeBruijnTargetCode hv, natDegree_leastIrreducible hd, hcard]
  exact ⟨irreducible_leastIrreducible _, rfl, rfl, by nat_log, by nat_log⟩

/-- Compute the target modulus in polynomial time with a unary vertex count and unary code. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnTargetCode :
    Turing.MultiTapeTM.ComputableInPolyTime wrappedDeBruijnTargetCode
      Turing.MultiTapeTM.encUnary Turing.MultiTapeTM.encUnary := by
  polytime [wrappedDeBruijnTargetCode]

/-- Choose the modulus code for the algebraic verifier. In [BenSassonSudan2008],
Definition 3.6 and Theorem 3.7(2), pp. 563–564, `queries` bounds the number of affine
evaluation slots, `degree` bounds the individual degree of the constraint polynomial in
each corresponding answer variable, and `points` is the cardinality of the vanishing
domain `H`. Return the code zero for a domain with fewer than two points. -/
@[expose]
def wrappedDeBruijnVerifierFieldCode (queries degree points : ℕ) : ℕ :=
  wrappedDeBruijnTargetCode (100 * (queries * degree + 1) * (points - 1))

/-- The verifier modulus in constant-term-first binary order, omitting the leading one.
For fewer than two domain points, the code is zero and the returned tail is empty. -/
@[expose]
def wrappedDeBruijnVerifierModulusTail (queries degree points : ℕ) : List Bool :=
  (wrappedDeBruijnVerifierFieldCode queries degree points).bits.dropLast

/-- For fewer than two domain points (`points ≤ 1`), `wrappedDeBruijnVerifierFieldCode` returns
code `0`. -/
theorem wrappedDeBruijnVerifierFieldCode_of_le_one {queries degree points : ℕ}
    (hp : points ≤ 1) : wrappedDeBruijnVerifierFieldCode queries degree points = 0 := by
  simp only [wrappedDeBruijnVerifierFieldCode, Nat.sub_eq_zero_of_le hp, mul_zero,
    wrappedDeBruijnTargetCode_zero]

/-- For fewer than two domain points (`points ≤ 1`), `wrappedDeBruijnVerifierModulusTail` returns
the empty list `[]`. -/
theorem wrappedDeBruijnVerifierModulusTail_of_le_one {queries degree points : ℕ}
    (hp : points ≤ 1) : wrappedDeBruijnVerifierModulusTail queries degree points = [] := by
  simp [wrappedDeBruijnVerifierModulusTail, wrappedDeBruijnVerifierFieldCode_of_le_one hp]

/-- Field-size selection for [BenSassonSudan2008], Definition 3.6 and Theorem 3.7(2),
pp. 563–564. Here `queries` bounds affine evaluation slots, `degree` bounds the individual
degree of the constraint polynomial in each affine answer variable, and `points` is `|H|`.
The field strictly exceeds both `|H|` and the consistency threshold, and its size is at most
twice that threshold. The interval requires at least two domain points. -/
theorem wrappedDeBruijnVerifierFieldCode_spec {queries degree points : ℕ} (hpoints : 1 < points) :
    let threshold := 100 * (queries * degree + 1) * (points - 1)
    let q := polyOfCode (wrappedDeBruijnVerifierFieldCode queries degree points)
    Irreducible q ∧ Nat.card (AdjoinRoot q) = 2 ^ q.natDegree ∧
      points < Nat.card (AdjoinRoot q) ∧
      threshold < Nat.card (AdjoinRoot q) ∧ Nat.card (AdjoinRoot q) ≤ 2 * threshold := by
  have hsize : points ≤ 100 * (queries * degree + 1) * (points - 1) :=
    (show points ≤ 100 * (points - 1) by omega).trans
      (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  obtain ⟨hirr, _, hcard, hlt, hle⟩ :=
    wrappedDeBruijnTargetCode_spec (by omega : 100 * (queries * degree + 1) * (points - 1) ≠ 0)
  exact ⟨hirr, hcard, hsize.trans_lt hlt, hlt, hle⟩

/-- For a domain with at least two points, appending the monic bit reconstructs the selected
verifier modulus. There are strictly more field-element words than domain points. -/
theorem wrappedDeBruijnVerifierModulusTail_spec {queries degree points : ℕ}
    (hpoints : 1 < points) :
    let tail := wrappedDeBruijnVerifierModulusTail queries degree points
    polyOfBits (tail ++ [true]) =
      polyOfCode (wrappedDeBruijnVerifierFieldCode queries degree points) ∧
      points < 2 ^ tail.length := by
  obtain ⟨hirr, hcard, hsize, _, _⟩ :=
    wrappedDeBruijnVerifierFieldCode_spec (queries := queries) (degree := degree) hpoints
  have hcode : wrappedDeBruijnVerifierFieldCode queries degree points ≠ 0 :=
    fun h => hirr.ne_zero (h.symm ▸ polyOfCode_zero)
  obtain ⟨_, hpoly, hdegree⟩ := bits_dropLast_polyOfCode_spec hcode
  exact ⟨hpoly, hsize.trans_eq (hcard.trans (congrArg (2 ^ ·) hdegree.symm))⟩

/-- The packed modulus width is the degree of the smallest binary field whose cardinality
strictly exceeds the consistency threshold. -/
theorem length_wrappedDeBruijnVerifierModulusTail {queries degree points : ℕ}
    (hpoints : 1 < points) :
    (wrappedDeBruijnVerifierModulusTail queries degree points).length =
      Nat.log 2 (100 * (queries * degree + 1) * (points - 1)) + 1 := by
  have hpos : 0 < points - 1 := Nat.sub_pos_of_lt hpoints
  rw [← natDegree_polyOfBits_append_true, (wrappedDeBruijnVerifierModulusTail_spec hpoints).1]
  exact (wrappedDeBruijnTargetCode_spec (by positivity)).2.1

/-- Restoring the monic bit gives the least-code irreducible modulus word at the
selected width. -/
theorem wrappedDeBruijnVerifierModulusTail_canonical {queries degree points : ℕ}
    (hpoints : 1 < points) :
    let tail := wrappedDeBruijnVerifierModulusTail queries degree points
    tail ++ [true] = (leastIrreducibleCode (2 ^ (tail.length + 1)) tail.length).bits := by
  intro tail
  have hpos : 0 < points - 1 := Nat.sub_pos_of_lt hpoints
  have hlen := length_wrappedDeBruijnVerifierModulusTail (queries := queries) (degree := degree)
    hpoints
  have hpoly : polyOfCode (wrappedDeBruijnVerifierFieldCode queries degree points) =
      leastIrreducible tail.length :=
    (polyOfCode_wrappedDeBruijnTargetCode (by positivity)).trans (congrArg _ hlen.symm)
  have hcode : wrappedDeBruijnVerifierFieldCode queries degree points ≠ 0 :=
    fun h => (irreducible_leastIrreducible tail.length).ne_zero
      (hpoly.symm.trans (h ▸ polyOfCode_zero))
  exact (bits_dropLast_polyOfCode_spec hcode).1.symm.trans <| congrArg Nat.bits <|
    polyOfCode_injective <| hpoly.trans <|
      (polyOfCode_leastIrreducibleCode (hlen ▸ Nat.succ_ne_zero _) le_rfl).symm

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The verifier modulus code is polynomial-time in all three unary parameters. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnVerifierFieldCode {I : Type} {enc : I ↪ List Bool}
    {queries degree points : I → ℕ}
    (hqueries : ComputableInPolyTime queries enc encUnary)
    (hdegree : ComputableInPolyTime degree enc encUnary)
    (hpoints : ComputableInPolyTime points enc encUnary) :
    ComputableInPolyTime
      (fun x => wrappedDeBruijnVerifierFieldCode (queries x) (degree x) (points x))
      enc encUnary := by
  polytime [wrappedDeBruijnVerifierFieldCode]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The verifier modulus tail is polynomial-time in the three unary field parameters. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnVerifierModulusTail {I : Type} {enc : I ↪ List Bool}
    {queries degree points : I → ℕ}
    (hqueries : ComputableInPolyTime queries enc encUnary)
    (hdegree : ComputableInPolyTime degree enc encUnary)
    (hpoints : ComputableInPolyTime points enc encUnary) :
    ComputableInPolyTime (fun x => wrappedDeBruijnVerifierModulusTail (queries x) (degree x)
      (points x)) enc encBits :=
  ComputableInDegree.bitsDropLast.computableInPolyTime.comp
    (BinaryField.computableInPolyTime_bits_unary.comp
      (computableInPolyTime_wrappedDeBruijnVerifierFieldCode hqueries hdegree hpoints))

/-- Algebraic clock element at layer `i`: `0` at layer zero, and `g ^ (i - 1)` otherwise. -/
@[expose]
def layerCode {K : Type*} [Field K] (g : Kˣ) (i : Fin (orderOf g + 1)) : K :=
  if i.val = 0 then 0 else (g : K) ^ (i.val - 1)

private theorem layerCode_injective {K : Type*} [Field K] (g : Kˣ) :
    Function.Injective (layerCode g) := by
  intro i j hij
  simp only [layerCode] at hij
  split_ifs at hij with hi hj hj
  · exact Fin.ext (hi.trans hj.symm)
  · exact (pow_ne_zero _ g.ne_zero hij.symm).elim
  · exact (pow_ne_zero _ g.ne_zero hij).elim
  · have he := pow_injOn_Iio_orderOf (x := g) (show i.val - 1 < orderOf g by omega)
      (show j.val - 1 < orderOf g by omega) (Units.ext (by simpa using hij))
    exact Fin.ext (by omega)

private theorem layerCode_succ {K : Type*} [Field K] [CharP K 2] [Finite K] (g : Kˣ)
    (i : Fin (orderOf g + 1)) :
    layerCode g (i + 1) = (g : K) * layerCode g i +
      (if i.val = 0 ∨ i.val = orderOf g then 1 else 0) := by
  have hpos := orderOf_pos g
  have hval : (i + 1).val = (i.val + 1) % (orderOf g + 1) := by
    rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < orderOf g + 1 by omega)]
  by_cases hlast : i.val = orderOf g
  · have hstep : (g : K) * (g : K) ^ (orderOf g - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hpos, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one,
        Units.val_one]
    simp [layerCode, hval, hlast, hpos.ne', hstep, CharTwo.add_self_eq_zero]
  · rw [Nat.mod_eq_of_lt (by omega)] at hval
    by_cases hzero : i.val = 0
    · simp [layerCode, hval, hzero]
    · simp [layerCode, hval, hzero, hlast, ← pow_succ',
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hzero)]

open Polynomial

/-- Canonical representative polynomial of degree below `p.natDegree` for layer `i`. -/
@[expose]
noncomputable def layerPolynomial {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (i : Fin (orderOf g + 1)) : (ZMod 2)[X] :=
  AdjoinRoot.modByMonicHom (Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero)
    (layerCode g i)

private theorem natDegree_layerPolynomial_lt {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (i : Fin (orderOf g + 1)) :
    (layerPolynomial g i).natDegree < p.natDegree := by
  have hp := Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero
  obtain ⟨r, hr⟩ := AdjoinRoot.mk_surjective (layerCode g i)
  rw [layerPolynomial, ← hr, AdjoinRoot.modByMonicHom_mk]
  exact natDegree_modByMonic_lt r hp fun h =>
    (Fact.out : Irreducible p).natDegree_pos.ne' (h.symm ▸ natDegree_one)

private theorem coeff_layerPolynomial_of_ge {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (i : Fin (orderOf g + 1)) {n : ℕ} (hn : p.natDegree ≤ n) :
    (layerPolynomial g i).coeff n = 0 :=
  coeff_eq_zero_of_natDegree_lt ((natDegree_layerPolynomial_lt g i).trans_le hn)

private theorem layerPolynomial_injective {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) : Function.Injective (layerPolynomial g) :=
  (AdjoinRoot.mk_leftInverse
    (Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero)).injective.comp
    (layerCode_injective g)

/-- Constant toggle bit (`1` on transitions touching layer zero, `0` otherwise). -/
@[expose]
def layerToggle (order index : ℕ) : ZMod 2 :=
  if index = 0 ∨ index = order then 1 else 0

/-- Pre-reduction dividend `X * layerPolynomial g i + C (layerToggle (orderOf g) i.val)`. -/
@[expose]
noncomputable def layerDividend {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (i : Fin (orderOf g + 1)) : (ZMod 2)[X] :=
  X * layerPolynomial g i + C (layerToggle (orderOf g) i.val)

private theorem layerDividend_div_eq_C {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (i : Fin (orderOf g + 1)) :
    layerDividend g i /ₘ p = C ((layerDividend g i /ₘ p).coeff 0) := by
  have hp := Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero
  have := natDegree_layerPolynomial_lt g i
  have had : (layerDividend g i).natDegree ≤ p.natDegree := by
    unfold layerDividend
    nat_degree
  refine eq_C_of_natDegree_le_zero ?_
  rw [natDegree_divByMonic _ hp]
  omega

private theorem layerPolynomial_step {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (hg : (g : AdjoinRoot p) = AdjoinRoot.root p)
    (i : Fin (orderOf g + 1)) :
    layerPolynomial g (i + 1) =
      layerDividend g i - p * C ((layerDividend g i /ₘ p).coeff 0) := by
  have hp := Cslib.monic_of_ne_zero (Fact.out : Irreducible p).ne_zero
  have : Module.Finite (ZMod 2) (AdjoinRoot p) := hp.finite_adjoinRoot
  have : Finite (AdjoinRoot p) := Module.finite_of_finite (ZMod 2)
  have : CharP (AdjoinRoot p) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot p)).injective 2
  have ha : AdjoinRoot.mk p (layerDividend g i) = layerCode g (i + 1) := by
    rw [layerDividend, map_add, map_mul, AdjoinRoot.mk_X, layerPolynomial,
      AdjoinRoot.mk_leftInverse hp (layerCode g i), layerCode_succ, hg]
    simp only [layerToggle]
    split_ifs <;> simp
  rw [layerPolynomial, ← ha, AdjoinRoot.modByMonicHom_mk, ← layerDividend_div_eq_C]
  exact eq_sub_iff_add_eq.mpr (modByMonic_add_div _ p)

/-- Shifted binary polynomial encoding payload word `w` starting at degree `s`. -/
@[expose]
noncomputable def payloadCode {k : ℕ} (s : ℕ) (w : Fin k → ZMod 2) : (ZMod 2)[X] :=
  ∑ j : Fin k, C (w j) * X ^ (s + j.val)

/-- Rotate a nonempty binary word cyclically and add the chosen bit at the first position. -/
@[expose]
def wrappedDeBruijnWordStep {k : ℕ} (b : ZMod 2) (w : Fin (k + 1) → ZMod 2) :
    Fin (k + 1) → ZMod 2 :=
  Fin.cases (w (Fin.last k) + b) (fun j => w j.castSucc)

/-- A vertex of the wrapped de Bruijn graph: a binary word of width `k + 1` and one of `m + 1`
cyclic layers. -/
@[ext]
structure WrappedDeBruijnVertex (k m : ℕ) : Type where
  /-- The binary word of width `k + 1`. -/
  word : Fin (k + 1) → ZMod 2
  /-- The cyclic layer index in `Fin (m + 1)`. -/
  layer : Fin (m + 1)

@[expose] section

instance {k m : ℕ} : DecidableEq (WrappedDeBruijnVertex k m) := fun u v =>
  decidable_of_iff (u.word = v.word ∧ u.layer = v.layer)
    ⟨fun ⟨hw, hl⟩ => WrappedDeBruijnVertex.ext hw hl, fun h => h ▸ ⟨rfl, rfl⟩⟩

instance {k m : ℕ} : Fintype (WrappedDeBruijnVertex k m) :=
  Fintype.ofEquiv ((Fin (k + 1) → ZMod 2) × Fin (m + 1))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun v => (v.word, v.layer)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

end

/-- There are `2 ^ (k + 1) * (m + 1)` vertices in the wrapped de Bruijn graph of width `k + 1`
and `m + 1` layers. -/
@[simp]
theorem WrappedDeBruijnVertex.card (k m : ℕ) :
    Fintype.card (WrappedDeBruijnVertex k m) = 2 ^ (k + 1) * (m + 1) := by
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] using
    (Fintype.ofEquiv_card _ : Fintype.card (WrappedDeBruijnVertex k m) = _)

/-- The successor of a wrapped de Bruijn vertex along edge bit `b`: step the word and advance
the layer cyclically. -/
@[expose]
def wrappedDeBruijnSuccessor {k m : ℕ} (b : ZMod 2) (v : WrappedDeBruijnVertex k m) :
    WrappedDeBruijnVertex k m :=
  ⟨wrappedDeBruijnWordStep b v.word, v.layer + 1⟩

/-- The endpoint of the walk from `v` that follows the edge bits in order, first bit first. -/
@[expose]
def wrappedDeBruijnWalk {k m : ℕ} (v : WrappedDeBruijnVertex k m) :
    {t : ℕ} → (Fin t → ZMod 2) → WrappedDeBruijnVertex k m
  | 0, _ => v
  | t + 1, bits =>
    wrappedDeBruijnSuccessor (bits (Fin.last t)) (wrappedDeBruijnWalk v (Fin.init bits))

/-- A walk of length `t` advances the layer by `t`, cyclically. -/
theorem val_wrappedDeBruijnWalk_layer {k m t : ℕ} (v : WrappedDeBruijnVertex k m)
    (bits : Fin t → ZMod 2) :
    ((wrappedDeBruijnWalk v bits).layer : ℕ) = (v.layer + t) % (m + 1) := by
  induction t with
  | zero => simp [wrappedDeBruijnWalk, Nat.mod_eq_of_lt v.layer.isLt]
  | succ t ih =>
    simp only [wrappedDeBruijnWalk, wrappedDeBruijnSuccessor, Fin.val_add, ih, Fin.val_one']
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

/-- The word after `t ≤ k + 1` steps: bits that entered at the front are read in reverse, and
the remaining positions hold the rotated starting word. -/
private theorem wrappedDeBruijnWalk_word_apply {k m t : ℕ} (ht : t ≤ k + 1)
    (v : WrappedDeBruijnVertex k m) (bits : Fin t → ZMod 2) (j : Fin (k + 1)) :
    (wrappedDeBruijnWalk v bits).word j =
      if h : j.val < t then v.word ⟨j + (k + 1) - t, by omega⟩ + bits ⟨t - 1 - j, by omega⟩
      else v.word ⟨j - t, by omega⟩ := by
  induction t generalizing j with
  | zero => simp [wrappedDeBruijnWalk]
  | succ t ih =>
    simp only [wrappedDeBruijnWalk, wrappedDeBruijnSuccessor, wrappedDeBruijnWordStep]
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [Fin.cases_zero, ih (by omega) (Fin.init bits) (Fin.last k)]
      split_ifs <;> grind
    · rw [Fin.cases_succ, ih (by omega) (Fin.init bits) i.castSucc]
      simp only [Fin.init, Fin.val_succ, Fin.val_castSucc, Fin.castSucc_mk]
      split_ifs <;> grind

/-- After `k + 1` steps the word is the starting word plus the reversed edge bits. -/
theorem wrappedDeBruijnWalk_word {k m : ℕ} (v : WrappedDeBruijnVertex k m)
    (bits : Fin (k + 1) → ZMod 2) :
    (wrappedDeBruijnWalk v bits).word = v.word + fun j => bits j.rev := by
  funext j
  rw [wrappedDeBruijnWalk_word_apply le_rfl]
  simp only [j.isLt, ↓reduceDIte, Pi.add_apply, Nat.add_sub_cancel]
  exact congrArg (v.word j + bits ·) (Fin.ext (by simp [Fin.val_rev]))

/-- The de Bruijn routing property: between two vertices `k + 1` layers apart there is exactly
one walk of length `k + 1`. -/
theorem existsUnique_wrappedDeBruijnWalk {k m : ℕ} (v u : WrappedDeBruijnVertex k m)
    (hu : (u.layer : ℕ) = (v.layer + (k + 1)) % (m + 1)) :
    ∃! bits : Fin (k + 1) → ZMod 2, wrappedDeBruijnWalk v bits = u := by
  refine ⟨fun i => u.word i.rev - v.word i.rev,
    WrappedDeBruijnVertex.ext ?_ ?_, fun bits hbits => ?_⟩
  · funext j
    simp [wrappedDeBruijnWalk_word]
  · exact Fin.ext ((val_wrappedDeBruijnWalk_layer _ _).trans hu.symm)
  · funext i
    have h := congrFun (congrArg WrappedDeBruijnVertex.word hbits) i.rev
    simp only [wrappedDeBruijnWalk_word, Pi.add_apply, Fin.rev_rev] at h
    exact eq_sub_of_add_eq' h

private theorem payloadCode_step {k s : ℕ} (b : ZMod 2) (w : Fin (k + 1) → ZMod 2) :
    payloadCode s (wrappedDeBruijnWordStep b w) =
      X * payloadCode s w + C (w (Fin.last k) + b) * X ^ s -
        C (w (Fin.last k)) * X ^ (s + k + 1) := by
  unfold payloadCode
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (f := fun j => C (w j) * X ^ (s + j.val))]
  simp only [wrappedDeBruijnWordStep, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, Nat.add_zero,
    Fin.val_succ, Fin.val_castSucc, ← Nat.add_assoc, pow_succ', mul_left_comm _ X,
    ← Finset.mul_sum, Fin.val_last, mul_add]
  ring

private theorem coeff_payloadCode {k s : ℕ} (w : Fin k → ZMod 2) (j : Fin k) :
    (payloadCode s w).coeff (s + j.val) = w j := by
  simp [payloadCode, Fin.val_inj]

private theorem coeff_payloadCode_zero {k s n : ℕ} (w : Fin k → ZMod 2)
    (h : n < s ∨ s + k ≤ n) : (payloadCode s w).coeff n = 0 := by
  simp only [payloadCode, finsetSum_coeff, coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

/-- The packed polynomial for a wrapped vertex, with layer coefficients below the word. -/
@[expose]
noncomputable def wrappedDeBruijnPolynomial {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (v : WrappedDeBruijnVertex k (orderOf g)) :
    (ZMod 2)[X] :=
  payloadCode p.natDegree v.word + layerPolynomial g v.layer

/-- Each high coefficient `p.natDegree + j` of `wrappedDeBruijnPolynomial g ⟨w, i⟩` is `w j`. -/
@[simp]
theorem coeff_wrappedDeBruijnPolynomial_payload {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1))
    (j : Fin (k + 1)) :
    (wrappedDeBruijnPolynomial g ⟨w, i⟩).coeff (p.natDegree + j.val) = w j := by
  rw [wrappedDeBruijnPolynomial, coeff_add, coeff_payloadCode,
    coeff_layerPolynomial_of_ge _ _ (Nat.le_add_right _ _), add_zero]

/-- Each low coefficient `n < p.natDegree` of `wrappedDeBruijnPolynomial g ⟨w, i⟩` equals the
layer representative's `n`-th coefficient. -/
theorem coeff_wrappedDeBruijnPolynomial_layer {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1))
    {n : ℕ} (hn : n < p.natDegree) :
    (wrappedDeBruijnPolynomial g ⟨w, i⟩).coeff n = (layerPolynomial g i).coeff n := by
  rw [wrappedDeBruijnPolynomial, coeff_add, coeff_payloadCode_zero _ (.inl hn), zero_add]

/-- Every coefficient of `wrappedDeBruijnPolynomial g ⟨w, i⟩` at index `p.natDegree + (k + 1) ≤ n`
vanishes. -/
theorem coeff_wrappedDeBruijnPolynomial_of_ge {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1))
    {n : ℕ} (hn : p.natDegree + (k + 1) ≤ n) :
    (wrappedDeBruijnPolynomial g ⟨w, i⟩).coeff n = 0 := by
  rw [wrappedDeBruijnPolynomial, coeff_add, coeff_payloadCode_zero _ (.inr hn),
    coeff_layerPolynomial_of_ge _ _ (by omega), zero_add]

private theorem wrappedDeBruijnPolynomial_injective {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (k : ℕ) :
    Function.Injective (wrappedDeBruijnPolynomial g (k := k)) := by
  rintro ⟨w, i⟩ ⟨w', i'⟩ h
  refine WrappedDeBruijnVertex.ext (funext fun j => ?_) (layerPolynomial_injective g ?_)
  · simpa only [coeff_wrappedDeBruijnPolynomial_payload] using
      congrArg (·.coeff (p.natDegree + j.val)) h
  · ext n
    by_cases hn : n < p.natDegree
    · simpa only [coeff_wrappedDeBruijnPolynomial_layer _ _ _ hn] using congrArg (·.coeff n) h
    · simp only [coeff_layerPolynomial_of_ge _ _ (Nat.le_of_not_gt hn)]

/-- Pack the layer remainder below the payload. The leading one of the monic modulus is implicit.
Layer zero uses the zero polynomial. Positive layer `i` uses the remainder of `X ^ (i - 1)`. -/
@[expose]
def wrappedDeBruijnVertexWord (modulusTail : List Bool) (i : ℕ) (payload : List Bool) : List Bool :=
  modBits (modulusTail ++ [true]) (List.replicate (i - 1) false ++ [decide (0 < i)]) ++ payload

/-- The word reserves exactly the modulus degree for the layer and keeps the whole payload. -/
@[simp]
theorem length_wrappedDeBruijnVertexWord (modulusTail : List Bool) (i : ℕ) (payload : List Bool) :
    (wrappedDeBruijnVertexWord modulusTail i payload).length =
      modulusTail.length + payload.length := by
  simp [wrappedDeBruijnVertexWord, length_modBits]

/-- Dropping the layer prefix recovers the payload. -/
@[simp]
theorem drop_wrappedDeBruijnVertexWord (modulusTail : List Bool) (i : ℕ) (payload : List Bool) :
    (wrappedDeBruijnVertexWord modulusTail i payload).drop modulusTail.length = payload := by
  rw [wrappedDeBruijnVertexWord, ← length_modBits modulusTail
    (List.replicate (i - 1) false ++ [decide (0 < i)]), List.drop_left]

private theorem polyOfBits_layerWord {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))] (g : (AdjoinRoot (polyOfBits (l ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (l ++ [true]))) = AdjoinRoot.root (polyOfBits (l ++ [true])))
    (i : Fin (orderOf g + 1)) :
    polyOfBits (modBits (l ++ [true])
      (List.replicate (i.val - 1) false ++ [decide (0 < i.val)])) = layerPolynomial g i := by
  rw [polyOfBits_modBits, ← AdjoinRoot.modByMonicHom_mk (monic_polyOfBits_append_true l),
    layerPolynomial]
  congr 1
  by_cases hi : i.val = 0
  · simp [hi, layerCode, BitString.bitEquiv_symm_false]
  · simp [layerCode, hi, Nat.pos_of_ne_zero hi, polyOfBits_replicate_append_true, AdjoinRoot.mk_X,
      ← hg]

/-- The executable coefficient word decodes to the packed wrapped vertex polynomial. -/
theorem polyOfBits_wrappedDeBruijnVertexWord {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))] (g : (AdjoinRoot (polyOfBits (l ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (l ++ [true]))) = AdjoinRoot.root (polyOfBits (l ++ [true])))
    {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) :
    polyOfBits (wrappedDeBruijnVertexWord l i.val (List.ofFn fun j => BitString.bitEquiv (w j))) =
      wrappedDeBruijnPolynomial g ⟨w, i⟩ := by
  rw [wrappedDeBruijnVertexWord, polyOfBits_append, length_modBits, polyOfBits_layerWord g hg i,
    wrappedDeBruijnPolynomial, natDegree_polyOfBits_append_true, add_comm]
  congr 1
  have heval := aeval_polyOfBits (X : (ZMod 2)[X]) (List.ofFn fun j => BitString.bitEquiv (w j))
  rw [aeval_X_left_apply, List.length_ofFn, Finset.sum_range] at heval
  rw [payloadCode, heval, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),
    List.getElem_ofFn, RingEquiv.symm_apply_apply, Algebra.smul_def, Polynomial.algebraMap_apply,
    Algebra.algebraMap_self_apply, Fin.eta, pow_add]
  ring

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Packing is polynomial-time in the word lengths and unary layer index, under the caller's
encoding. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnVertexWord {I : Type} {enc : I ↪ List Bool}
    {modulusTail payload : I → List Bool} {layer : I → ℕ}
    (hmod : ComputableInPolyTime modulusTail enc encBits)
    (hlayer : ComputableInPolyTime layer enc encUnary)
    (hpayload : ComputableInPolyTime payload enc encBits) :
    ComputableInPolyTime (fun x => wrappedDeBruijnVertexWord (modulusTail x) (layer x) (payload x))
      enc encBits := by
  polytime [wrappedDeBruijnVertexWord]

/-- Search layers zero through `order` for the first layer whose word matches the packed prefix.
Return `none` if no layer matches. The leading one of the monic modulus is implicit. -/
@[expose]
def wrappedDeBruijnLayerIndex? (modulusTail : List Bool) (order : ℕ)
    (packed : List Bool) : Option ℕ :=
  (List.range (order + 1)).find? fun j =>
    wrappedDeBruijnVertexWord modulusTail j [] == packed.take modulusTail.length

/-- The search recovers the packed layer when the bound is the multiplicative order of the root.
The payload may be any bit string. -/
theorem wrappedDeBruijnLayerIndex?_vertexWord {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))] (g : (AdjoinRoot (polyOfBits (l ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (l ++ [true]))) = AdjoinRoot.root (polyOfBits (l ++ [true])))
    (i : Fin (orderOf g + 1)) (payload : List Bool) :
    wrappedDeBruijnLayerIndex? l (orderOf g) (wrappedDeBruijnVertexWord l i.val payload) =
      some i.val := by
  have htake : (wrappedDeBruijnVertexWord l i.val payload).take l.length =
      wrappedDeBruijnVertexWord l i.val [] := by
    rw [wrappedDeBruijnVertexWord, wrappedDeBruijnVertexWord, List.append_nil,
      ← length_modBits l _, List.take_left]
  rw [wrappedDeBruijnLayerIndex?, htake]
  cases hfind : (List.range (orderOf g + 1)).find? _ with
  | none =>
    exact ((List.find?_eq_none.mp hfind) i.val (List.mem_range.mpr i.isLt) (by simp)).elim
  | some j =>
    have hpoly := congrArg polyOfBits (beq_iff_eq.mp (by simpa using List.find?_some hfind))
    simp only [wrappedDeBruijnVertexWord, List.append_nil,
      polyOfBits_layerWord g hg (⟨j, List.mem_range.mp (List.mem_of_find?_eq_some hfind)⟩ :
        Fin (orderOf g + 1)), polyOfBits_layerWord g hg i] at hpoly
    exact congrArg (fun a : Fin (orderOf g + 1) => some a.val) (layerPolynomial_injective g hpoly)

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Layer lookup is polynomial-time in the raw word lengths and unary order bound.
A found index is encoded in unary using the silent option encoding. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnLayerIndex {I : Type} {enc : I ↪ List Bool}
    {modulusTail packed : I → List Bool} {order : I → ℕ}
    (hmod : ComputableInPolyTime modulusTail enc encBits)
    (horder : ComputableInPolyTime order enc encUnary)
    (hpacked : ComputableInPolyTime packed enc encBits) :
    ComputableInPolyTime (fun x => wrappedDeBruijnLayerIndex? (modulusTail x) (order x) (packed x))
      enc (encSilentOption encUnary) := by
  polytime [wrappedDeBruijnLayerIndex?]

/-- The highest possible occupied slot is the last word coefficient. -/
theorem wrappedDeBruijnPolynomial_natDegree_le {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (v : WrappedDeBruijnVertex k (orderOf g)) :
    (wrappedDeBruijnPolynomial g v).natDegree ≤ p.natDegree + k := by
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_layerPolynomial_lt g v.layer).le.trans
    (Nat.le_add_right _ _)))
  exact natDegree_le_iff_coeff_eq_zero.mpr fun _ hn => coeff_payloadCode_zero _ (.inr (by omega))

/-- Interpret the packed coefficients in the quotient used for the affine graph. -/
@[expose]
noncomputable def wrappedDeBruijnEmbedding {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (q : (ZMod 2)[X]) (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (v : WrappedDeBruijnVertex k (orderOf g)) : AdjoinRoot q :=
  AdjoinRoot.mk q (wrappedDeBruijnPolynomial g v)

/-- The two layer and two payload corrections to multiplication by the class of `X`. -/
@[expose]
noncomputable def wrappedDeBruijnShift (p q : (ZMod 2)[X]) (k : ℕ)
    (c : Fin 4 → ZMod 2) : AdjoinRoot q :=
  AdjoinRoot.mk q
    (C (c 0) - p * C (c 1) + C (c 2) * X ^ p.natDegree -
      C (c 3) * X ^ (p.natDegree + k + 1))

/-- The coefficients of the affine shift for a monic modulus whose leading one is implicit.
The payload has width `k + 1`. The word uses the first four correction bits, with missing
bits read as zero, and keeps coefficients through degree `modulusTail.length + k + 1`. -/
@[expose]
def wrappedDeBruijnShiftWord (modulusTail : List Bool) (k : ℕ)
    (correction : List Bool) : List Bool :=
  let useModulus := correction.getD 1 false
  let low := if useModulus then modulusTail else List.replicate modulusTail.length false
  let high := (useModulus ^^ correction.getD 2 false) ::
    (List.replicate k false ++ [correction.getD 3 false])
  (correction.getD 0 false :: List.replicate (modulusTail.length + k + 1) false).zipWith xor
    (low ++ high)

/-- The word includes the full coefficient range of the affine shift, even for a zero shift. -/
@[simp]
theorem length_wrappedDeBruijnShiftWord (modulusTail : List Bool) (k : ℕ)
    (correction : List Bool) :
    (wrappedDeBruijnShiftWord modulusTail k correction).length = modulusTail.length + k + 2 := by
  simp only [wrappedDeBruijnShiftWord, List.length_zipWith, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, apply_ite List.length, ite_self]
  omega

/-- The shift word represents the same affine correction as the algebraic shift in the
target quotient. -/
theorem mk_polyOfBits_wrappedDeBruijnShiftWord (l : List Bool) (q : (ZMod 2)[X]) (k : ℕ)
    (c : Fin 4 → ZMod 2) :
    AdjoinRoot.mk q
      (polyOfBits (wrappedDeBruijnShiftWord l k (List.ofFn fun i => BitString.bitEquiv (c i)))) =
        wrappedDeBruijnShift (polyOfBits (l ++ [true])) q k c := by
  have hlow : polyOfBits (if BitString.bitEquiv (c 1) then l else List.replicate l.length false) =
      polyOfBits l * C (c 1) := by
    rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c 1) with h | h <;>
      simp [h, Bool.one_eq_true, Bool.zero_eq_false]
  rw [wrappedDeBruijnShift, natDegree_polyOfBits_append_true]
  congr 1
  simp only [wrappedDeBruijnShiftWord, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, List.getD_cons_zero,
    List.getD_cons_succ]
  rw [polyOfBits_zipWith_xor (by
    simp only [List.length_cons, List.length_append, List.length_replicate, List.length_nil,
      apply_ite List.length, ite_self]
    omega)]
  simp only [polyOfBits_cons, polyOfBits_nil, polyOfBits_append, polyOfBits_replicate_false,
    ← Bool.add_eq_xor, map_add, map_one, RingEquiv.symm_apply_apply, BitString.bitEquiv_symm_true,
    hlow, apply_ite List.length, List.length_replicate, ite_self, CharTwo.sub_eq_add,
    mul_zero, add_zero, zero_add, pow_add, pow_one]
  ring

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The shift word is polynomial-time in the modulus and correction words and unary `k`. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnShiftWord {I : Type} {enc : I ↪ List Bool}
    {modulusTail correction : I → List Bool} {k : I → ℕ}
    (hmod : ComputableInPolyTime modulusTail enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) (hc : ComputableInPolyTime correction enc encBits) :
    ComputableInPolyTime (fun x => wrappedDeBruijnShiftWord (modulusTail x) (k x) (correction x))
      enc encBits := by
  polytime [wrappedDeBruijnShiftWord]

/-- Select the four correction bits from the layer and the last payload bit. -/
@[expose]
noncomputable def wrappedDeBruijnShiftIndex {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2)
    (i : Fin (orderOf g + 1)) (b : ZMod 2) : Fin 4 → ZMod 2 :=
  ![layerToggle (orderOf g) i.val, (layerDividend g i /ₘ p).coeff 0,
    w (Fin.last k) + b, w (Fin.last k)]

/-- Coordinate `0` of `wrappedDeBruijnShiftIndex g w i b` is `1` iff `i` is zero or `orderOf g`. -/
@[simp]
theorem wrappedDeBruijnShiftIndex_zero {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2)
    (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    wrappedDeBruijnShiftIndex g w i b 0 = if i.val = 0 ∨ i.val = orderOf g then 1 else 0 := rfl

/-- Coordinate `2` of `wrappedDeBruijnShiftIndex g w i b` is `w (Fin.last k) + b`. -/
@[simp]
theorem wrappedDeBruijnShiftIndex_two {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2)
    (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    wrappedDeBruijnShiftIndex g w i b 2 = w (Fin.last k) + b := rfl

/-- Coordinate `3` of `wrappedDeBruijnShiftIndex g w i b` is `w (Fin.last k)`. -/
@[simp]
theorem wrappedDeBruijnShiftIndex_three {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2)
    (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    wrappedDeBruijnShiftIndex g w i b 3 = w (Fin.last k) := rfl

/-- Read the correction bits in affine shift order. The first is set on the two transitions
involving layer zero. The second is the highest layer coefficient. The last two are the last
payload bit with and without the edge bit added. Lookups beyond the packed word return zero. -/
@[expose]
def wrappedDeBruijnCorrectionBits (degree order layer : ℕ) (packed : List Bool)
    (edge : Bool) : List Bool :=
  let last := packed.getD (packed.length - 1) false
  [decide (layer = 0 ∨ layer = order), packed.getD (degree - 1) false, last ^^ edge, last]

/-- Each edge correction has four coordinates. -/
@[simp]
theorem length_wrappedDeBruijnCorrectionBits (degree order layer : ℕ) (packed : List Bool)
    (edge : Bool) : (wrappedDeBruijnCorrectionBits degree order layer packed edge).length = 4 := by
  simp [wrappedDeBruijnCorrectionBits]

/-- The two edge corrections differ in their third coordinate. -/
theorem wrappedDeBruijnCorrectionBits_false_ne_true (degree order layer : ℕ) (packed : List Bool) :
    wrappedDeBruijnCorrectionBits degree order layer packed false ≠
      wrappedDeBruijnCorrectionBits degree order layer packed true := by
  intro h
  have := congrArg (·[2]?) h
  simp [wrappedDeBruijnCorrectionBits] at this

/-- Coordinate `1` of `wrappedDeBruijnShiftIndex g w i b` equals the highest layer coefficient
`(wrappedDeBruijnPolynomial g ⟨w, i⟩).coeff (p.natDegree - 1)`. -/
@[simp]
theorem wrappedDeBruijnShiftIndex_one {p : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (w : Fin (k + 1) → ZMod 2)
    (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    wrappedDeBruijnShiftIndex g w i b 1 =
      (wrappedDeBruijnPolynomial g ⟨w, i⟩).coeff (p.natDegree - 1) := by
  have hp := monic_of_ne_zero (Fact.out : Irreducible p).ne_zero
  have hpos : 0 < p.natDegree := (Fact.out : Irreducible p).natDegree_pos
  have h := congrArg (·.coeff p.natDegree) (modByMonic_add_div (layerDividend g i) p)
  rw [layerDividend_div_eq_C, coeff_add, coeff_eq_zero_of_natDegree_lt
      (natDegree_modByMonic_lt _ hp fun h => hpos.ne' (h.symm ▸ natDegree_one)),
    zero_add, coeff_mul_C, hp.coeff_natDegree, one_mul] at h
  conv_rhs at h =>
    rw [layerDividend, ← Nat.sub_add_cancel hpos, coeff_add, coeff_X_mul, coeff_C_succ, add_zero]
  rw [wrappedDeBruijnShiftIndex, Matrix.cons_val_one, Matrix.cons_val_zero, h,
    coeff_wrappedDeBruijnPolynomial_layer g w i (Nat.sub_lt hpos zero_lt_one)]
  rfl

/-- On a packed wrapped vertex, the four computed bits encode its algebraic shift index. -/
theorem wrappedDeBruijnCorrectionBits_eq {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))] (g : (AdjoinRoot (polyOfBits (l ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (l ++ [true]))) = AdjoinRoot.root (polyOfBits (l ++ [true])))
    {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    let packed := wrappedDeBruijnVertexWord l i.val (List.ofFn fun j => BitString.bitEquiv (w j))
    wrappedDeBruijnCorrectionBits l.length (orderOf g) i.val packed (BitString.bitEquiv b) =
      List.ofFn fun j => BitString.bitEquiv (wrappedDeBruijnShiftIndex g w i b j) := by
  intro packed
  have h0 : decide (i.val = 0 ∨ i.val = orderOf g) =
      BitString.bitEquiv (wrappedDeBruijnShiftIndex g w i b 0) := by
    rw [wrappedDeBruijnShiftIndex_zero]
    split_ifs with hc
    · rw [decide_eq_true hc, map_one, Bool.one_eq_true]
    · rw [decide_eq_false hc, map_zero, Bool.zero_eq_false]
  have h1 : packed.getD (l.length - 1) false =
      BitString.bitEquiv (wrappedDeBruijnShiftIndex g w i b 1) :=
    BitString.bitEquiv.symm.injective <| by
      rw [RingEquiv.symm_apply_apply, wrappedDeBruijnShiftIndex_one,
        natDegree_polyOfBits_append_true, ← polyOfBits_wrappedDeBruijnVertexWord g hg w i,
        coeff_polyOfBits]
  have h3 : packed.getD (packed.length - 1) false =
      BitString.bitEquiv (wrappedDeBruijnShiftIndex g w i b 3) :=
    BitString.bitEquiv.symm.injective <| by
      rw [RingEquiv.symm_apply_apply, wrappedDeBruijnShiftIndex_three,
        show packed.length - 1 = l.length + k by simp [packed],
        ← coeff_wrappedDeBruijnPolynomial_payload g w i (Fin.last k),
        natDegree_polyOfBits_append_true, Fin.val_last,
        ← polyOfBits_wrappedDeBruijnVertexWord g hg w i, coeff_polyOfBits]
  simp only [wrappedDeBruijnCorrectionBits, List.ofFn_succ, List.ofFn_zero, Fin.isValue,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.reduceSucc, h0, h1, h3,
    wrappedDeBruijnShiftIndex_two, wrappedDeBruijnShiftIndex_three, map_add, Bool.add_eq_xor]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The correction bits can be read in polynomial time in the packed word and the unary
degree, order, and layer. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnCorrectionBits {I : Type} {enc : I ↪ List Bool}
    {degree order layer : I → ℕ} {packed : I → List Bool} {edge : I → Bool}
    (hdegree : ComputableInPolyTime degree enc encUnary)
    (horder : ComputableInPolyTime order enc encUnary)
    (hlayer : ComputableInPolyTime layer enc encUnary)
    (hpacked : ComputableInPolyTime packed enc encBits)
    (hedge : ComputableInPolyTime edge enc encBool) :
    ComputableInPolyTime (fun x => wrappedDeBruijnCorrectionBits
      (degree x) (order x) (layer x) (packed x) (edge x)) enc encBits := by
  polytime [wrappedDeBruijnCorrectionBits]

/-- A quotient wider than the packed polynomial preserves the injective representation. -/
theorem wrappedDeBruijnEmbedding_injective {p q : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) {k : ℕ} (hdeg : p.natDegree + k < q.natDegree) :
    Function.Injective (wrappedDeBruijnEmbedding q g (k := k)) := by
  have hq : q.Monic := Cslib.monic_of_ne_zero fun h => by simp [h] at hdeg
  have hself (u) : wrappedDeBruijnPolynomial g u %ₘ q = wrappedDeBruijnPolynomial g u :=
    (modByMonic_eq_self_iff hq).2 (degree_lt_degree
      ((wrappedDeBruijnPolynomial_natDegree_le g u).trans_lt hdeg))
  intro v v' hv
  refine wrappedDeBruijnPolynomial_injective g k ?_
  simpa only [wrappedDeBruijnEmbedding, AdjoinRoot.modByMonicHom_mk, hself] using
    congrArg (AdjoinRoot.modByMonicHom hq) hv

private theorem wrappedDeBruijnPolynomial_mem_degreeLT {p : (ZMod 2)[X]}
    [Fact (Irreducible p)] (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (v : WrappedDeBruijnVertex k (orderOf g)) :
    wrappedDeBruijnPolynomial g v ∈ degreeLT (ZMod 2) (p.natDegree + k + 1) :=
  mem_degreeLT.mpr (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
    ((wrappedDeBruijnPolynomial_natDegree_le g v).trans_lt (Nat.lt_succ_self _))))

private theorem wrappedDeBruijnPolynomial_surjective {p : (ZMod 2)[X]}
    [Fact (Irreducible p)] (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (horder : orderOf g + 1 = 2 ^ p.natDegree) :
    Function.Surjective (fun v : WrappedDeBruijnVertex k (orderOf g) =>
      (⟨wrappedDeBruijnPolynomial g v, wrappedDeBruijnPolynomial_mem_degreeLT g v⟩ :
        degreeLT (ZMod 2) (p.natDegree + k + 1))) := by
  let e := degreeLTEquiv (ZMod 2) (p.natDegree + k + 1)
  have : Finite (degreeLT (ZMod 2) (p.natDegree + k + 1)) := Finite.of_injective e e.injective
  refine ((Nat.bijective_iff_injective_and_card _).mpr ⟨fun _ _ h =>
    wrappedDeBruijnPolynomial_injective g k (congrArg Subtype.val h), ?_⟩).surjective
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp only [WrappedDeBruijnVertex.card, Fintype.card_fun, Fintype.card_fin, ZMod.card, horder,
    ← pow_add]
  exact congrArg (2 ^ ·) (by omega)

/-- With a full clock and a spare coefficient, the wrapped vertex image and its translate
by the first unused power of the root are disjoint. Together they form the image of the
submodule of polynomials with one additional coefficient. This supplies the evaluation
domain step in the proof of Theorem 3.7 of [BenSassonSudan2008], §5.2. -/
theorem wrappedDeBruijnEmbedding_evaluationDomain {p q : (ZMod 2)[X]}
    [Fact (Irreducible p)] (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (horder : orderOf g + 1 = 2 ^ p.natDegree)
    (hdeg : p.natDegree + k + 1 < q.natDegree) :
    let n := p.natDegree + k + 1
    let e := wrappedDeBruijnEmbedding q g (k := k)
    let I := Set.range e
    let J := Set.range (fun v => e v + AdjoinRoot.root q ^ n)
    Disjoint I J ∧ I ∪ J = ↑((degreeLT (ZMod 2) (n + 1)).map
      (AdjoinRoot.mkₐ q).toLinearMap) := by
  dsimp only
  set n := p.natDegree + k + 1
  set e := wrappedDeBruijnEmbedding q g (k := k)
  have hq : q.Monic := Cslib.monic_of_ne_zero fun h => by simp [h] at hdeg
  let hmem := wrappedDeBruijnPolynomial_mem_degreeLT (k := k) g
  have hmem' (v) : wrappedDeBruijnPolynomial (k := k) g v + X ^ n ∈ degreeLT (ZMod 2) (n + 1) :=
    add_mem (degreeLT_mono (Nat.le_succ n) (hmem v))
      (mem_degreeLT.mpr (degree_X_pow (R := ZMod 2) n ▸ Nat.cast_lt.mpr (Nat.lt_succ_self n)))
  have hlt_q {r} (hr : r ∈ degreeLT (ZMod 2) (n + 1)) : r.degree < q.degree :=
    (mem_degreeLT.mp hr).trans_le (degree_eq_natDegree hq.ne_zero ▸ Nat.cast_le.mpr hdeg)
  have htranslate (v) : e v + AdjoinRoot.root q ^ n =
      AdjoinRoot.mk q (wrappedDeBruijnPolynomial g v + X ^ n) := by
    simp only [e, wrappedDeBruijnEmbedding, map_add, map_pow, AdjoinRoot.mk_X]
  refine ⟨Set.disjoint_left.mpr ?_, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    have he := congrArg (AdjoinRoot.modByMonicHom hq) ((htranslate w).symm.trans hw)
    simp only [e, wrappedDeBruijnEmbedding, AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff hq).mpr (hlt_q (hmem' w)),
      (modByMonic_eq_self_iff hq).mpr (hlt_q (degreeLT_mono (Nat.le_succ n) (hmem v)))] at he
    have hc (u) := (degree_lt_iff_coeff_zero _ n).mp (mem_degreeLT.mp (hmem u)) n le_rfl
    simpa [hc] using congrArg (·.coeff n) he
  · rintro (⟨v, rfl⟩ | ⟨v, rfl⟩)
    · exact ⟨_, degreeLT_mono (Nat.le_succ n) (hmem v), rfl⟩
    · exact ⟨_, hmem' v, (htranslate v).symm⟩
  · rintro ⟨r, hr, rfl⟩
    have hr' : r.erase n ∈ degreeLT (ZMod 2) n := mem_degreeLT.mpr <|
      (degree_lt_iff_coeff_zero _ _).mpr fun j hj => by
        rw [coeff_erase]
        split_ifs with h
        · rfl
        · exact (degree_lt_iff_coeff_zero _ _).mp (mem_degreeLT.mp hr) j
            (Nat.lt_of_le_of_ne hj (Ne.symm h))
    obtain ⟨v, hv⟩ := wrappedDeBruijnPolynomial_surjective g horder ⟨_, hr'⟩
    have heq : C (r.coeff n) * X ^ n + wrappedDeBruijnPolynomial g v = r := by
      rw [show wrappedDeBruijnPolynomial g v = r.erase n from congrArg Subtype.val hv,
        C_mul_X_pow_eq_monomial, monomial_add_erase]
    rcases (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (r.coeff n) with ha | ha
    · exact .inl ⟨v, show AdjoinRoot.mk q (wrappedDeBruijnPolynomial g v) = AdjoinRoot.mk q r by
        simpa only [ha, map_zero, zero_mul, zero_add] using congrArg (AdjoinRoot.mk q) heq⟩
    · exact .inr ⟨v, show e v + AdjoinRoot.root q ^ n = AdjoinRoot.mk q r by
        simpa only [htranslate, ha, map_one, one_mul, add_comm] using
          congrArg (AdjoinRoot.mk q) heq⟩

/-- The fixed-width coefficient words enumerate the evaluation domain of the wrapped de Bruijn
coloring without duplicate residues. They can be supplied as the verifier's vanishing points
when the quotient modulus can hold the packed vertex and one additional coefficient. -/
theorem wrappedDeBruijnEmbedding_evaluationDomain_enumList {p q : (ZMod 2)[X]}
    [Fact (Irreducible p)] (g : (AdjoinRoot p)ˣ) {k : ℕ}
    (horder : orderOf g + 1 = 2 ^ p.natDegree)
    (hdeg : p.natDegree + k + 1 < q.natDegree) :
    let n := p.natDegree + k + 1
    let e := wrappedDeBruijnEmbedding q g (k := k)
    let roots := (BitString.enumList (n + 1)).map (AdjoinRoot.mk q ∘ polyOfBits)
    roots.Nodup ∧ {x | x ∈ roots} =
      Set.range e ∪ Set.range (fun v => e v + AdjoinRoot.root q ^ n) := by
  intro n e roots
  have hroots : roots = List.ofFn fun i : Fin (2 ^ (n + 1)) =>
      AdjoinRoot.mk q (polyOfCode i) := by
    simp only [roots, BitString.enumList_eq_ofFn, List.map_ofFn, Function.comp_def]
    congr 1
    funext i
    rw [← BitString.lowBits_eq_ofFn_equivFin_symm (n + 1) i, polyOfBits_lowBits i.isLt]
  have hq : q.Monic := Cslib.monic_of_ne_zero fun h => by simp [h] at hdeg
  have hrem (i : Fin (2 ^ (n + 1))) :
      AdjoinRoot.modByMonicHom hq (AdjoinRoot.mk q (polyOfCode i)) = polyOfCode i := by
    rw [AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff hq]
    exact (degree_polyOfCode_lt i.isLt).trans_le
      (degree_eq_natDegree hq.ne_zero ▸ Nat.cast_le.mpr hdeg)
  rw [hroots]
  constructor
  · exact List.nodup_ofFn_ofInjective fun _ _ hij => Fin.ext <| polyOfCode_injective <| by
      simpa only [hrem] using congrArg (AdjoinRoot.modByMonicHom hq) hij
  · rw [(wrappedDeBruijnEmbedding_evaluationDomain (q := q) g horder hdeg).2]
    ext x
    simp only [Set.mem_ofPred_eq, List.mem_ofFn, SetLike.mem_coe, Submodule.mem_map]
    refine ⟨fun ⟨i, hi⟩ => ⟨_, mem_degreeLT.mpr (degree_polyOfCode_lt i.isLt), hi⟩, ?_⟩
    rintro ⟨f, hf, rfl⟩
    obtain ⟨m, rfl⟩ := polyOfCode_surjective f
    refine ⟨⟨m, ?_⟩, rfl⟩
    rcases eq_or_ne m 0 with rfl | hm
    · positivity
    exact (Nat.log_lt_iff_lt_pow one_lt_two hm).mp <| natDegree_polyOfCode hm ▸
      (natDegree_lt_iff_degree_lt (polyOfCode_ne_zero_and_natDegree hm).1).mpr (mem_degreeLT.mp hf)

/-- Algebraic step toward the short PCP arithmetization tracked in #8457.
The successor uses one of sixteen shifts because the clock includes zero. This repairs
the count of distinct nonzero clock powers in [BenSassonSudan2008], Propositions 5.10–5.11.
The target quotient need not be a field, and callers supply a primitive clock root
when they need all elements of the smaller field as layer labels.
The left side embeds `wrappedDeBruijnSuccessor b ⟨w, i⟩`. Induction on the walk would give a
polynomial-side form of `wrappedDeBruijnWalk`: the embedded endpoint is the starting point
times a power of the root, plus a combination of the shifts along the way. It is not stated
here. -/
theorem wrappedDeBruijnEmbedding_step {p q : (ZMod 2)[X]} [Fact (Irreducible p)]
    (g : (AdjoinRoot p)ˣ) (hg : (g : AdjoinRoot p) = AdjoinRoot.root p)
    {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    wrappedDeBruijnEmbedding q g ⟨wrappedDeBruijnWordStep b w, i + 1⟩ =
      AdjoinRoot.root q * wrappedDeBruijnEmbedding q g ⟨w, i⟩ +
        wrappedDeBruijnShift p q k (wrappedDeBruijnShiftIndex g w i b) := by
  unfold wrappedDeBruijnEmbedding wrappedDeBruijnShift
  rw [← AdjoinRoot.mk_X (f := q), ← map_mul, ← map_add]
  congr 1
  simp only [wrappedDeBruijnPolynomial, payloadCode_step, layerPolynomial_step g hg i,
    layerDividend, wrappedDeBruijnShiftIndex, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Compute an affine neighbor by shifting the packed word by one coefficient, applying the
correction word, and keeping the original width. The leading one of the modulus is implicit. -/
@[expose]
def wrappedDeBruijnNeighborWord (modulusTail : List Bool) (order layer : ℕ) (packed : List Bool)
    (edge : Bool) : List Bool :=
  let k := packed.length - (modulusTail.length + 1)
  let correction := wrappedDeBruijnCorrectionBits modulusTail.length order layer packed edge
  ((false :: packed).zipWith xor (wrappedDeBruijnShiftWord modulusTail k correction)).take
    packed.length

/-- The affine step preserves the packed word width. -/
@[simp]
theorem length_wrappedDeBruijnNeighborWord (modulusTail : List Bool) (order layer : ℕ)
    (packed : List Bool) (edge : Bool) :
    (wrappedDeBruijnNeighborWord modulusTail order layer packed edge).length = packed.length := by
  simp only [wrappedDeBruijnNeighborWord, List.length_take, List.length_zipWith, List.length_cons,
    length_wrappedDeBruijnShiftWord]
  omega

/-- The affine step returns exactly the packed word for the wrapped de Bruijn successor. -/
theorem wrappedDeBruijnNeighborWord_eq {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))] (g : (AdjoinRoot (polyOfBits (l ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (l ++ [true]))) = AdjoinRoot.root (polyOfBits (l ++ [true])))
    {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) (b : ZMod 2) :
    wrappedDeBruijnNeighborWord l (orderOf g) i.val
      (wrappedDeBruijnVertexWord l i.val (List.ofFn fun j => BitString.bitEquiv (w j)))
      (BitString.bitEquiv b) =
    wrappedDeBruijnVertexWord l (i + 1).val
      (List.ofFn fun j => BitString.bitEquiv (wrappedDeBruijnWordStep b w j)) := by
  set packed := wrappedDeBruijnVertexWord l i.val (List.ofFn fun j => BitString.bitEquiv (w j))
  set next := wrappedDeBruijnVertexWord l (i + 1).val
    (List.ofFn fun j => BitString.bitEquiv (wrappedDeBruijnWordStep b w j))
  let shifted := wrappedDeBruijnShiftWord l k
    (wrappedDeBruijnCorrectionBits l.length (orderOf g) i.val packed (BitString.bitEquiv b))
  have hwidth : packed.length = l.length + (k + 1) := by simp [packed]
  have hequal : (false :: packed).length = shifted.length := by
    simp only [shifted, List.length_cons, length_wrappedDeBruijnShiftWord, hwidth]
    omega
  have hpoly : polyOfBits ((false :: packed).zipWith xor shifted) = polyOfBits next := by
    have hstep := wrappedDeBruijnEmbedding_step (q := 0) g hg w i b
    simp only [wrappedDeBruijnEmbedding, ← polyOfBits_wrappedDeBruijnVertexWord g hg,
      ← mk_polyOfBits_wrappedDeBruijnShiftWord l 0 k, ← wrappedDeBruijnCorrectionBits_eq g hg w i b,
      ← AdjoinRoot.mk_X, ← map_mul, ← map_add, AdjoinRoot.mk_eq_mk, zero_dvd_iff,
      sub_eq_zero] at hstep
    rw [polyOfBits_zipWith_xor hequal, polyOfBits_cons, BitString.bitEquiv_symm_false,
      map_zero, zero_add, ← hstep]
  refine List.ext_getElem (by simp [packed, next]) fun j hj hjnext => ?_
  have hjfull : j < ((false :: packed).zipWith xor shifted).length := by
    simp only [List.length_zipWith, ← hequal, min_self, List.length_cons,
      length_wrappedDeBruijnNeighborWord] at hj ⊢
    omega
  have hcoeff := congrArg (·.coeff j) hpoly
  rw [coeff_polyOfBits, coeff_polyOfBits, List.getD_eq_getElem _ _ hjfull,
    List.getD_eq_getElem _ _ hjnext] at hcoeff
  simpa only [wrappedDeBruijnNeighborWord, show packed.length - (l.length + 1) = k by omega,
    List.getElem_take] using BitString.bitEquiv.symm.injective hcoeff

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The affine successor is polynomial-time with raw words and unary order and layer. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnNeighborWord {I : Type} {enc : I ↪ List Bool}
    {modulusTail packed : I → List Bool} {order layer : I → ℕ} {edge : I → Bool}
    (hmod : ComputableInPolyTime modulusTail enc encBits)
    (horder : ComputableInPolyTime order enc encUnary)
    (hlayer : ComputableInPolyTime layer enc encUnary)
    (hpacked : ComputableInPolyTime packed enc encBits)
    (hedge : ComputableInPolyTime edge enc encBool) :
    ComputableInPolyTime
      (fun x => wrappedDeBruijnNeighborWord (modulusTail x) (order x) (layer x) (packed x) (edge x))
      enc encBits := by
  polytime [wrappedDeBruijnNeighborWord]

end Cslib.PCP
