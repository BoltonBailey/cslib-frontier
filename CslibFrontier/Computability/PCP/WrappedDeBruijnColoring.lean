/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.PCP.AffineConstraintComposition
public import CslibFrontier.Computability.PCP.AffineLabelReads
public import CslibFrontier.Computability.PCP.WrappedDeBruijn
public import CslibFrontier.Foundations.Data.BitString.ZModTwo.EquivFin
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.PCP.ColoringPolynomial
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.PolyTime
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FinCases

/-!
# Affine queries for wrapped de Bruijn coloring

A vertex constraint reads the vertex's own color and the colors of its two successors.
The translated copy of the vertex set checks membership in the color alphabet. The two
copies fill the evaluation subspace. Eighteen fixed affine maps suffice for all these
queries. The encoded list starts with the identity and translation back to the vertex image,
then gives the sixteen successor shifts in little-endian correction order.

The executable tabulation builds a layer-major table from a callback on raw vertices.
The constraint lookup reads that table using a packed vertex.

## Main results

* `Cslib.PCP.wrappedDeBruijnConstraint?_vertexWord`: the lookup selects the prescribed entry
  for each packed vertex, with payloads numbered least significant bit first.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnConstraint`: lookup runs in polynomial time.
* `Cslib.PCP.wrappedDeBruijnConstraint?_constraintTable`: looking up a tabulated constraint
  returns the callback's value on the original vertex.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnConstraintTable`: tabulation takes polynomial
  time with a polynomial-time callback, a unary layer count, and polynomially many payloads.
* `Cslib.PCP.mk_polyOfBits_wrappedDeBruijnAffineSlot_address`: the decoded query address
  uses the affine map at the same index as the semantic coloring proof.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnAffineSlots`: encoding the entire ordered
  list of slots is polynomial-time.
* `Cslib.PCP.wrappedDeBruijnLocalQueryIndices_vertexWord`: a packed vertex gives the query
  indices for itself and its two successors.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnLocalQueryIndices`: selecting these indices
  takes polynomial time.
* `Cslib.PCP.exists_wrappedDeBruijnColoringPolynomial`: vanishing on the evaluation
  subspace characterizes colorings satisfying the given local constraints.

## Main definitions

* `Cslib.PCP.WrappedDeBruijnColoringInstance`: a width, a layer count and a local predicate
  ([BenSassonSudan2008], Definition 5.7).
* `Cslib.PCP.WrappedDeBruijnColoringInstance.Satisfiable`: some coloring meets every local
  predicate.
* `Cslib.PCP.wrappedDeBruijnLocalQueryIndices`: the three answer slots of a local predicate.

## References

* [E. Ben-Sasson and M. Sudan, *Short PCPs with Polylog Query Complexity*][BenSassonSudan2008],
  §5.2, proof of Theorem 3.7, equation (5.5).
-/

public section

namespace Cslib.PCP

/-- A wrapped de Bruijn coloring instance ([BenSassonSudan2008], Definition 5.7): words of width
`width + 1`, `depth + 1` cyclic layers, and at each vertex a predicate on the vertex's color
followed by the colors of its zero and one successors. -/
structure WrappedDeBruijnColoringInstance (A : Type*) where
  /-- Words have `width + 1` bits. -/
  width : ℕ
  /-- There are `depth + 1` cyclic layers. -/
  depth : ℕ
  /-- The local predicate at a vertex. -/
  accepts : WrappedDeBruijnVertex width depth → (Fin 3 → A) → Prop

namespace WrappedDeBruijnColoringInstance

open Polynomial

variable {A : Type*} (I : WrappedDeBruijnColoringInstance A)

/-- The local predicate at `v` holds for `color`. -/
@[expose]
def Valid (color : WrappedDeBruijnVertex I.width I.depth → A)
    (v : WrappedDeBruijnVertex I.width I.depth) : Prop :=
  I.accepts v ![color v, color (wrappedDeBruijnSuccessor 0 v),
    color (wrappedDeBruijnSuccessor 1 v)]

/-- Some coloring satisfies the local predicate at every vertex. -/
@[expose]
def Satisfiable : Prop :=
  ∃ color : WrappedDeBruijnVertex I.width I.depth → A, ∀ v, I.Valid color v

/-- A field-function constraint that characterizes valid colorings has a polynomial labeling
of degree below the vertex count exactly when the instance is satisfiable. Lagrange
interpolation only needs the original vertex addresses to be distinct. -/
theorem exists_polynomial_iff_satisfiable {F : Type*} [Field F]
    (embed : WrappedDeBruijnVertex I.width I.depth → F) (he : Function.Injective embed)
    (symbol : A → F) (vanishes : (F → F) → Prop)
    (hvanishes : ∀ f, vanishes f ↔
      ∃ color : WrappedDeBruijnVertex I.width I.depth → A,
        ∀ v, f (embed v) = symbol (color v) ∧ I.Valid color v) :
    (∃ witness : F[X], witness.degree < Fintype.card (WrappedDeBruijnVertex I.width I.depth) ∧
      vanishes witness.eval) ↔ I.Satisfiable := by
  classical
  refine ⟨fun ⟨w, _, hw⟩ => ?_, fun ⟨color, hcolor⟩ => ?_⟩
  · obtain ⟨color, hc⟩ := (hvanishes w.eval).mp hw
    exact ⟨color, fun v => (hc v).2⟩
  · exact ⟨Lagrange.interpolate Finset.univ embed (symbol ∘ color),
      by simpa only [Finset.card_univ] using
        Lagrange.degree_interpolate_lt (symbol ∘ color) (s := Finset.univ) he.injOn,
      (hvanishes _).mpr ⟨color, fun v =>
        ⟨Lagrange.eval_interpolate_at_node _ he.injOn (Finset.mem_univ v), hcolor v⟩⟩⟩

end WrappedDeBruijnColoringInstance

open Polynomial MvPolynomial

/-- Look up the constraint for a packed vertex. Rows are in clock layer order and entries
within a row are in little-endian payload order. Return `none` for a missing layer or entry. -/
def wrappedDeBruijnConstraint? {A : Type} (table : List (List A)) (modulusTail : List Bool)
    (order : ℕ) (packed : List Bool) : Option A := do
  let layer ← wrappedDeBruijnLayerIndex? modulusTail order packed
  let row ← table[layer]?
  row[BitString.lsbValue (packed.drop modulusTail.length)]?

/-- A table tabulated in clock layer and payload order returns the constraint of the packed
vertex. The lookup uses the multiplicative order of the unit root as its search bound. -/
theorem wrappedDeBruijnConstraint?_vertexWord {A : Type} {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))] (g : (AdjoinRoot (polyOfBits (l ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (l ++ [true]))) = AdjoinRoot.root (polyOfBits (l ++ [true])))
    {k : ℕ} (constraint : Fin (orderOf g + 1) → BitString k → A)
    (i : Fin (orderOf g + 1)) (w : BitString k) :
    wrappedDeBruijnConstraint?
      (List.ofFn fun j => List.ofFn fun v => constraint j ((BitString.equivFin k).symm v))
      l (orderOf g) (wrappedDeBruijnVertexWord l i.val (List.ofFn w)) = some (constraint i w) := by
  simp only [wrappedDeBruijnConstraint?, wrappedDeBruijnLayerIndex?_vertexWord g hg,
    Option.bind_eq_bind, Option.bind_some, drop_wrappedDeBruijnVertexWord, BitString.lsbValue_ofFn,
    List.getElem?_ofFn, i.isLt, (BitString.equivFin k w).isLt, ↓reduceDIte, Fin.eta,
    Equiv.symm_apply_apply]

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Lookup is polynomial-time in the framed table, raw words, and unary order bound.
The payload index stays binary until it is clamped by the row length. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnConstraint {I A : Type}
    {enc : I ↪ List Bool} {encA : A ↪ List Bool} {table : I → List (List A)}
    {modulusTail packed : I → List Bool} {order : I → ℕ}
    (htable : ComputableInPolyTime table enc (encList (encList encA)))
    (hmod : ComputableInPolyTime modulusTail enc encBits)
    (horder : ComputableInPolyTime order enc encUnary)
    (hpacked : ComputableInPolyTime packed enc encBits) :
    ComputableInPolyTime
      (fun x => wrappedDeBruijnConstraint? (table x) (modulusTail x) (order x) (packed x))
      enc (encSilentOption encA) := by
  refine (by polytime : ComputableInPolyTime (fun x =>
      (wrappedDeBruijnLayerIndex? (modulusTail x) (order x) (packed x)).elim none fun layer =>
        (table x)[layer]?.elim none fun row =>
          row[BitString.lsbValue ((packed x).drop (modulusTail x).length)]?)
      enc (encSilentOption encA)).of_enc_eq fun x => ?_
  unfold wrappedDeBruijnConstraint?
  cases wrappedDeBruijnLayerIndex? (modulusTail x) (order x) (packed x) with
  | none => rfl
  | some i =>
    simp only [Option.bind_eq_bind, Option.bind_some, Option.elim_some]
    cases (table x)[i]? <;> rfl

/-- Tabulate a callback on layer indices and fixed-width payloads. Rows are in increasing
layer order and each row enumerates payloads in little-endian order. -/
def wrappedDeBruijnConstraintTable {A : Type} (layers width : ℕ)
    (constraint : ℕ → List Bool → A) : List (List A) :=
  (List.range layers).map fun layer => (BitString.enumList width).map (constraint layer)

/-- Lookup in the executable table agrees with the original callback on a packed vertex. -/
theorem wrappedDeBruijnConstraint?_constraintTable {A : Type} {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))] (g : (AdjoinRoot (polyOfBits (l ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (l ++ [true]))) = AdjoinRoot.root (polyOfBits (l ++ [true])))
    {k : ℕ} (constraint : ℕ → List Bool → A) (i : Fin (orderOf g + 1)) (w : BitString k) :
    wrappedDeBruijnConstraint? (wrappedDeBruijnConstraintTable (orderOf g + 1) k constraint)
      l (orderOf g) (wrappedDeBruijnVertexWord l i.val (List.ofFn w)) =
        some (constraint i.val (List.ofFn w)) := by
  simpa only [wrappedDeBruijnConstraintTable, List.map_range_eq_ofFn, BitString.enumList_eq_ofFn,
    List.map_ofFn, Function.comp_def] using
    wrappedDeBruijnConstraint?_vertexWord g hg (fun j v => constraint j.val (List.ofFn v)) i w

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Tabulation is polynomial-time under a unary layer count, a unary payload width with a
polynomially bounded number of words, and a uniform polynomial-time constraint callback. -/
theorem computableInPolyTime_wrappedDeBruijnConstraintTable {I A : Type}
    {enc : I ↪ List Bool} {encA : A ↪ List Bool} {layers width : I → ℕ}
    {constraint : I → ℕ → List Bool → A}
    (hlayers : ComputableInPolyTime layers enc encUnary)
    (hwidth : ComputableInPolyTime width enc encUnary)
    (hbudget : PolyBounded (fun x => (enc x).length) (fun x => 2 ^ width x))
    (hconstraint : ComputableInPolyTime
      (fun p : (I × ℕ) × List Bool => constraint p.1.1 p.1.2 p.2)
      (encProd (encProd enc encUnary) encBits) encA) :
    ComputableInPolyTime
      (fun x => wrappedDeBruijnConstraintTable (layers x) (width x) (constraint x))
      enc (encList (encList encA)) := by
  have := bitsEnumList_of_polyBounded hwidth hbudget
  polytime [wrappedDeBruijnConstraintTable]

/-- Number the identity and translation queries first, then the sixteen corrections in
little-endian bit order. -/
@[expose] def wrappedDeBruijnQueryIndex : (Unit ⊕ (Unit ⊕ (Fin 4 → ZMod 2))) ≃ Fin 18 :=
  (Equiv.sumCongr finOneEquiv.symm
    ((Equiv.sumCongr finOneEquiv.symm (BitString.zmodEquivFin 4)).trans finSumFinEquiv)).trans
    finSumFinEquiv

/-- Slot one translates the second copy of the vertices back to the original copy. -/
theorem wrappedDeBruijnQueryIndex_translate :
    wrappedDeBruijnQueryIndex (.inr (.inl ())) = 1 := by
  decide

/-- Index zero queries the vertex's own label. -/
theorem wrappedDeBruijnQueryIndex_self :
    wrappedDeBruijnQueryIndex (.inl ()) = 0 := by
  decide

/-- The correction's little-endian code is its query index after the two fixed queries. -/
theorem wrappedDeBruijnQueryIndex_correction (c : Fin 4 → ZMod 2) :
    (wrappedDeBruijnQueryIndex (.inr (.inr c))).val =
      2 + (BitString.zmodEquivFin 4 c).val :=
  (Nat.add_assoc 1 1 (BitString.zmodEquivFin 4 c).val).symm

open Turing.MultiTapeTM in
/-- Select the answer slots for a packed vertex with its layer index already known. The
three slots read the vertex itself, then the successors for edges zero and one. -/
def wrappedDeBruijnLocalQueryIndices (degree order layer : ℕ) (packed : List Bool) : Fin 3 → ℕ :=
  ![0, 2 + ofBits (wrappedDeBruijnCorrectionBits degree order layer packed false),
    2 + ofBits (wrappedDeBruijnCorrectionBits degree order layer packed true)]

open Turing.MultiTapeTM in
/-- The identity and both successor slots are distinct, even for a malformed packed word. -/
theorem wrappedDeBruijnLocalQueryIndices_injective (degree order layer : ℕ) (packed : List Bool) :
    Function.Injective (wrappedDeBruijnLocalQueryIndices degree order layer packed) := by
  have hdiff : ofBits (wrappedDeBruijnCorrectionBits degree order layer packed false) ≠
      ofBits (wrappedDeBruijnCorrectionBits degree order layer packed true) := fun heq =>
    wrappedDeBruijnCorrectionBits_false_ne_true degree order layer packed
      (ofBits_injective_of_length_eq (by simp) heq)
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp [wrappedDeBruijnLocalQueryIndices] at hij
  all_goals first | rfl | omega

open Turing.MultiTapeTM in
/-- Every selected slot belongs to the list of eighteen affine queries. -/
theorem wrappedDeBruijnLocalQueryIndices_lt (degree order layer : ℕ) (packed : List Bool)
    (i : Fin 3) : wrappedDeBruijnLocalQueryIndices degree order layer packed i < 18 := by
  have hshift (edge : Bool) :
      ofBits (wrappedDeBruijnCorrectionBits degree order layer packed edge) < 2 ^ 4 := by
    simpa only [length_wrappedDeBruijnCorrectionBits] using
      ofBits_lt_two_pow (wrappedDeBruijnCorrectionBits degree order layer packed edge)
  fin_cases i
  · exact Nat.zero_lt_succ 17
  · exact Nat.add_lt_add_left (hshift false) 2
  · exact Nat.add_lt_add_left (hshift true) 2

/-- On a packed vertex, the executable slot numbers are exactly the three indices of the
affine coloring queries for the vertex and its successors. -/
theorem wrappedDeBruijnLocalQueryIndices_vertexWord {l : List Bool}
    [Fact (Irreducible (polyOfBits (l ++ [true])))] (g : (AdjoinRoot (polyOfBits (l ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (l ++ [true]))) = AdjoinRoot.root (polyOfBits (l ++ [true])))
    {k : ℕ} (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) :
    let packed := wrappedDeBruijnVertexWord l i.val (List.ofFn fun j => BitString.bitEquiv (w j))
    wrappedDeBruijnLocalQueryIndices l.length (orderOf g) i.val packed =
      ![(wrappedDeBruijnQueryIndex (.inl ())).val,
        (wrappedDeBruijnQueryIndex (.inr (.inr (wrappedDeBruijnShiftIndex g w i 0)))).val,
        (wrappedDeBruijnQueryIndex (.inr (.inr (wrappedDeBruijnShiftIndex g w i 1)))).val] := by
  intro packed
  have hsucc (b : ZMod 2) :
      2 + Turing.MultiTapeTM.ofBits (wrappedDeBruijnCorrectionBits l.length (orderOf g) i.val
        packed (BitString.bitEquiv b)) =
      (wrappedDeBruijnQueryIndex (.inr (.inr (wrappedDeBruijnShiftIndex g w i b)))).val := by
    rw [wrappedDeBruijnCorrectionBits_eq g hg w i b, Turing.MultiTapeTM.ofBits_ofFn,
      wrappedDeBruijnQueryIndex_correction]
    rfl
  exact funext <| Fin.cases rfl <| Fin.cases (hsucc 0) <| Fin.cases (hsucc 1) fun j => j.elim0

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The three binary slot indices are computable in polynomial time in the packed word and
unary degree, order and layer. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnLocalQueryIndices {I : Type} {enc : I ↪ List Bool}
    {degree order layer : I → ℕ} {packed : I → List Bool}
    (hdegree : ComputableInPolyTime degree enc encUnary)
    (horder : ComputableInPolyTime order enc encUnary)
    (hlayer : ComputableInPolyTime layer enc encUnary)
    (hpacked : ComputableInPolyTime packed enc encBits) :
    ComputableInPolyTime (fun a =>
      wrappedDeBruijnLocalQueryIndices (degree a) (order a) (layer a) (packed a))
      enc (encPi encNat) := by
  apply pi
  intro i
  fin_cases i <;> polytime [wrappedDeBruijnLocalQueryIndices]

/-- The coefficient words for the eighteen affine coloring queries. The first two give the
identity and the translation from the second copy of the vertices to the first. The remaining
queries have scale `X` and use all four-bit correction words in little-endian order. -/
def wrappedDeBruijnAffineSlot (clockTail : List Bool) (k : ℕ) (i : Fin 18) : AffineLabelSlot :=
  match wrappedDeBruijnQueryIndex.symm i with
  | .inl () => ⟨[true], []⟩
  | .inr (.inl ()) => ⟨[true], List.replicate (clockTail.length + k + 1) false ++ [true]⟩
  | .inr (.inr c) =>
    ⟨[false, true],
      wrappedDeBruijnShiftWord clockTail k (List.ofFn fun j => BitString.bitEquiv (c j))⟩

/-- Every encoded query in the wrapped coloring has nonzero slope in a quotient of
degree at least two. Over an irreducible modulus, each affine query therefore permutes
the field. -/
theorem mk_polyOfBits_wrappedDeBruijnAffineSlot_scale_ne_zero
    (clockTail modulusTail : List Bool) (k : ℕ) (i : Fin 18) (hwidth : 1 < modulusTail.length) :
    AdjoinRoot.mk (polyOfBits (modulusTail ++ [true]))
      (polyOfBits (wrappedDeBruijnAffineSlot clockTail k i).scale) ≠ 0 := by
  have hmonic := monic_polyOfBits_append_true modulusTail
  have hdegree := natDegree_polyOfBits_append_true modulusTail
  have hone : AdjoinRoot.mk (polyOfBits (modulusTail ++ [true])) (polyOfBits [true]) ≠ 0 := by
    rw [show polyOfBits [true] = 1 by simp [BitString.bitEquiv_symm_true]]
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hmonic one_ne_zero
      (natDegree_one.trans_lt (hdegree.symm ▸ zero_lt_one.trans hwidth))
  unfold wrappedDeBruijnAffineSlot
  rcases wrappedDeBruijnQueryIndex.symm i with ⟨⟩ | ⟨⟩ | c
  · exact hone
  · exact hone
  · rw [show polyOfBits [false, true] = Polynomial.X by
      simp [BitString.bitEquiv_symm_true, BitString.bitEquiv_symm_false]]
    exact AdjoinRoot.mk_ne_zero_of_natDegree_lt hmonic X_ne_zero (by rwa [natDegree_X, hdegree])

/-- Decoding an encoded coloring query gives the affine map at that query's index, even
when the address word exceeds the verifier's modulus width. -/
theorem mk_polyOfBits_wrappedDeBruijnAffineSlot_address
    (clockTail modulusTail : List Bool) (k : ℕ) (i : Fin 18) (point : List Bool) :
    let p := polyOfBits (clockTail ++ [true])
    let q := polyOfBits (modulusTail ++ [true])
    let x := AdjoinRoot.mk q (polyOfBits point)
    AdjoinRoot.mk q
        (polyOfBits ((wrappedDeBruijnAffineSlot clockTail k i).address modulusTail point)) =
      match wrappedDeBruijnQueryIndex.symm i with
      | .inl () => x
      | .inr (.inl ()) => x + AdjoinRoot.root q ^ (clockTail.length + k + 1)
      | .inr (.inr c) => AdjoinRoot.root q * x + wrappedDeBruijnShift p q k c := by
  dsimp only
  rw [AffineLabelSlot.mk_polyOfBits_address]
  unfold wrappedDeBruijnAffineSlot
  rcases wrappedDeBruijnQueryIndex.symm i with ⟨⟩ | ⟨⟩ | c
  · simp [BitString.bitEquiv_symm_true]
  · simp [BitString.bitEquiv_symm_true, polyOfBits_replicate_append_true, AdjoinRoot.mk_X]
  · simpa [BitString.bitEquiv_symm_true, BitString.bitEquiv_symm_false, AdjoinRoot.mk_X] using
      mk_polyOfBits_wrappedDeBruijnShiftWord clockTail (polyOfBits (modulusTail ++ [true])) k c

open Turing.MultiTapeTM ComputableInPolyTime in
/-- Construct the ordered list of eighteen encoded queries in polynomial time in the clock
modulus word and unary payload parameter. -/
theorem computableInPolyTime_wrappedDeBruijnAffineSlots {I : Type}
    {enc : I ↪ List Bool} {clockTail : I → List Bool} {k : I → ℕ}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun x => List.ofFn (wrappedDeBruijnAffineSlot (clockTail x) (k x)))
      enc (encList AffineLabelSlot.enc) := by
  apply ofFn
  intro i
  unfold wrappedDeBruijnAffineSlot
  rcases wrappedDeBruijnQueryIndex.symm i with ⟨⟩ | ⟨⟩ | c
  · exact const _
  · exact AffineLabelSlot.enc_mk_polyTime (by polytime) (by polytime)
  · exact AffineLabelSlot.enc_mk_polyTime (by polytime) (by polytime)

/-- A semantic arithmetization step in [BenSassonSudan2008], §5.2. The first entry of each
local predicate is the vertex's color, followed by its zero and one successors. The
polynomial uses the eighteen queried values and the address. Its last-variable degree
is at most the size of the evaluation subspace minus one. Its query degrees depend
only on the alphabet size. The affine query maps have nonzero slopes, so each is
a permutation of the field. An accepted coloring exists exactly when there is a univariate
labeling polynomial of degree below the vertex count satisfying the constraints.
The predicates form the coloring instance `I` with `orderOf g + 1` layers.
An encoded construction and a proximity bound remain part of #8457. -/
theorem exists_wrappedDeBruijnColoringPolynomial {p q : (ZMod 2)[X]}
    [Fact (Irreducible p)] [Fact (Irreducible q)] {A : Type*} [Fintype A]
    (alphabet : A ↪ AdjoinRoot q) (g : (AdjoinRoot p)ˣ)
    (hg : (g : AdjoinRoot p) = AdjoinRoot.root p) {k : ℕ}
    (horder : orderOf g + 1 = 2 ^ p.natDegree)
    (hdeg : p.natDegree + k + 1 < q.natDegree)
    (accepts : WrappedDeBruijnVertex k (orderOf g) → (Fin 3 → A) → Prop) :
    let V := WrappedDeBruijnVertex k (orderOf g)
    let I : WrappedDeBruijnColoringInstance A := ⟨k, orderOf g, accepts⟩
    let embed := wrappedDeBruijnEmbedding q g (k := k)
    let H : Set (AdjoinRoot q) :=
      ↑((degreeLT (ZMod 2) (p.natDegree + k + 2)).map (AdjoinRoot.mkₐ q).toLinearMap)
    ∃ scale offset : Fin 18 → AdjoinRoot q, ∃ constraint : MvPolynomial (Fin 19) (AdjoinRoot q),
      (∀ i, scale i ≠ 0) ∧
      constraint.degreeOf (Fin.last 18) ≤ Fintype.card (V ⊕ V) - 1 ∧
      (∀ i : Fin 18, constraint.degreeOf i.castSucc ≤ max (3 * (Fintype.card A - 1))
        (Fintype.card A)) ∧
      let vanishes (f : AdjoinRoot q → AdjoinRoot q) :=
        ∀ x ∈ H, affineConstraintEval constraint scale offset f x = 0
      (∀ f, vanishes f ↔ ∃ color : V → A, ∀ v,
        f (embed v) = alphabet (color v) ∧ I.Valid color v) ∧
      ((∃ witness : (AdjoinRoot q)[X],
        witness.degree < Fintype.card V ∧ vanishes witness.eval) ↔ I.Satisfiable) := by
  classical
  let V := WrappedDeBruijnVertex k (orderOf g)
  let e := wrappedDeBruijnEmbedding q g (k := k)
  let shift := AdjoinRoot.root q ^ (p.natDegree + k + 1)
  obtain ⟨hdisjoint, hdomain⟩ := wrappedDeBruijnEmbedding_evaluationDomain g horder hdeg
  have he := wrappedDeBruijnEmbedding_injective g (k := k) (q := q) (by omega)
  let copies := Equiv.sumCongr (Equiv.ofInjective e he)
    (Equiv.ofInjective (fun v => e v + shift) fun _ _ huv => he (add_right_cancel huv))
  let address : V ⊕ V ↪ AdjoinRoot q :=
    copies.toEmbedding.trans (Function.Embedding.sumSet hdisjoint)
  let idx := wrappedDeBruijnQueryIndex
  let scale : Fin 18 → AdjoinRoot q := fun i =>
    Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (fun _ => AdjoinRoot.root q)) (idx.symm i)
  let offset : Fin 18 → AdjoinRoot q := fun i =>
    Sum.elim (fun _ => 0) (Sum.elim (fun _ => -shift) (wrappedDeBruijnShift p q k)) (idx.symm i)
  have hroot : AdjoinRoot.root q ≠ 0 :=
    AdjoinRoot.mk_X (f := q) ▸ AdjoinRoot.mk_ne_zero_of_natDegree_lt
      (monic_of_ne_zero (Fact.out : Irreducible q).ne_zero) X_ne_zero
      ((natDegree_X (R := ZMod 2)).trans_lt (by omega))
  have hscale (i : Fin 18) : scale i ≠ 0 := by
    rcases h : idx.symm i with _ | _ | _ <;> simp [scale, h, hroot]
  let neighbor (v : V) : Fin 3 → V :=
    ![v, wrappedDeBruijnSuccessor 0 v, wrappedDeBruijnSuccessor 1 v]
  let select (v : V) : Fin 3 → Fin 18 :=
    ![idx (.inl ()), idx (.inr (.inr (wrappedDeBruijnShiftIndex g v.word v.layer 0))),
      idx (.inr (.inr (wrappedDeBruijnShiftIndex g v.word v.layer 1)))]
  have hinl (v : V) : address (.inl v) = e v := rfl
  have hinr (v : V) : address (.inr v) = e v + shift := rfl
  have hread (v : V) (i : Fin 3) : scale (select v i) * address (.inl v) + offset (select v i) =
      address (.inl (neighbor v i)) := by
    fin_cases i
    · simp [select, neighbor, scale, offset]
    · simpa [hinl, select, neighbor, wrappedDeBruijnSuccessor, scale, offset] using
        (wrappedDeBruijnEmbedding_step (q := q) g hg v.word v.layer 0).symm
    · simpa [hinl, select, neighbor, wrappedDeBruijnSuccessor, scale, offset] using
        (wrappedDeBruijnEmbedding_step (q := q) g hg v.word v.layer 1).symm
  obtain ⟨constraint, hlast, hquery, hvanish⟩ :=
    exists_coloringConstraintPolynomial_of_queryAddresses alphabet address
      (fun x i => scale i * x + offset i) neighbor select (idx (.inr (.inl ()))) accepts hread
      (fun v => by simp [hinl, hinr, scale, offset])
  have hrange : Set.range address =
      ↑((degreeLT (ZMod 2) (p.natDegree + k + 2)).map (AdjoinRoot.mkₐ q).toLinearMap) := by
    rw [show (address : V ⊕ V → _) = Function.Embedding.sumSet hdisjoint ∘ copies from rfl,
      EquivLike.range_comp, Function.Embedding.sumSet_range, hdomain]
  have htuple (color : V → A) (v : V) :
      color ∘ neighbor v = ![color v, color (wrappedDeBruijnSuccessor 0 v),
        color (wrappedDeBruijnSuccessor 1 v)] :=
    funext <| Fin.cases rfl <| Fin.cases rfl <| Fin.cases rfl fun i => i.elim0
  let I : WrappedDeBruijnColoringInstance A := ⟨k, orderOf g, accepts⟩
  have hcolor (f : AdjoinRoot q → AdjoinRoot q) :
      (∀ x ∈ Set.range address, affineConstraintEval constraint scale offset f x = 0) ↔
      ∃ color : V → A, ∀ v, f (e v) = alphabet (color v) ∧ I.Valid color v := by
    simpa only [Set.forall_mem_range, affineConstraintEval, hinl, htuple, Function.comp_def,
      e, I, WrappedDeBruijnColoringInstance.Valid, wrappedDeBruijnSuccessor] using hvanish f
  refine ⟨scale, offset, constraint, hscale, hlast, hquery, ?_⟩
  rw [← hrange]
  exact ⟨hcolor, I.exists_polynomial_iff_satisfiable e he alphabet _ hcolor⟩

end Cslib.PCP
