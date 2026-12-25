/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.TernaryPredicateTable
public import CslibFrontier.Computability.PCP.WrappedDeBruijnColoring
import CslibFrontier.Tactic.PolyTime

/-!
# Local predicate terms for wrapped de Bruijn vertices

Read the clock layer and payload from a packed original vertex, then compile its Boolean
predicate in the slots for the vertex and its two successors. This implements the original
vertex slice of the constraint in [BenSassonSudan2008], §5.2, pp. 582–583, equation (5.5),
for an explicit decoded alphabet and a supplied Boolean predicate on its indices.
The translated alphabet slice and interpolation across addresses remain under #8457.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnVertexTerms` compiles the local predicate at a packed vertex.

## Main results

* `Cslib.PCP.eval_wrappedDeBruijnVertexTerms` identifies the rejection bit at the three
  affine query answers.
* `Cslib.PCP.degreeOf_wrappedDeBruijnVertexTerms_le` bounds the local degree in each
  answer variable and gives degree zero beyond the answer slots.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnVertexTerms` certifies compilation given
  a polynomial-time predicate callback.
-/

public section

namespace Cslib.PCP

open BinaryField Polynomial Turing.MultiTapeTM ComputableInPolyTime

/-- Compile a predicate on alphabet indices at a packed original vertex. The callback receives
the recovered layer, the raw payload, and the vertex and successor colors in that order.
A missing layer produces the empty term list. -/
@[expose] def wrappedDeBruijnVertexTerms (clockTail modulusTail : List Bool) (order : ℕ)
    (alphabet : List (List Bool)) (packed : List Bool)
    (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool) : List PolynomialTerm :=
  (wrappedDeBruijnLayerIndex? clockTail order packed).elim [] fun layer =>
    ternaryPredicateTerms modulusTail alphabet
      (wrappedDeBruijnLocalQueryIndices clockTail.length order layer packed)
      (rejectingTernaryTuples alphabet.length (accepts layer (packed.drop clockTail.length)))

/-- Every factor is an answer slot. The sum of the three indicator degrees bounds the
number of factors in each emitted term. -/
theorem factors_of_mem_wrappedDeBruijnVertexTerms {clockTail modulusTail packed : List Bool}
    {order : ℕ} {alphabet : List (List Bool)} {accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    {term : PolynomialTerm}
    (hterm : term ∈ wrappedDeBruijnVertexTerms clockTail modulusTail order alphabet packed
      accepts) :
    term.factors.length ≤ 3 * (alphabet.length - 1) ∧ ∀ j ∈ term.factors, j < 18 := by
  unfold wrappedDeBruijnVertexTerms at hterm
  cases hlayer : wrappedDeBruijnLayerIndex? clockTail order packed with
  | none => simp [hlayer] at hterm
  | some layer =>
    simp only [hlayer, Option.elim_some] at hterm
    obtain ⟨hlen, hslots⟩ := factors_of_mem_ternaryPredicateTerms hterm
    refine ⟨hlen, fun j hj => ?_⟩
    obtain ⟨slot, rfl⟩ := hslots j hj
    exact wrappedDeBruijnLocalQueryIndices_lt _ _ _ _ slot

/-- On a packed vertex, the compiled polynomial is zero on an accepted triple of decoded
alphabet symbols and one on a rejected triple. The answers are taken from the identity
and the two affine successor slots. -/
theorem eval_wrappedDeBruijnVertexTerms {clockTail : List Bool}
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))]
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true])))
    (modulusTail : List Bool) [Fact (Irreducible (polyOfBits (modulusTail ++ [true])))]
    (alphabet : List (List Bool)) {k : ℕ} (w : Fin (k + 1) → ZMod 2)
    (layer : Fin (orderOf g + 1)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (sample : Fin 3 → Fin alphabet.length)
    (x : ℕ → AdjoinRoot (polyOfBits (modulusTail ++ [true])))
    (hdistinct : Function.Injective fun i : Fin alphabet.length =>
      fieldOfBits (modulusBasis modulusTail) (alphabet.getD i [])) :
    let payload := List.ofFn fun j => BitString.bitEquiv (w j)
    let packed := wrappedDeBruijnVertexWord clockTail layer.val payload
    let slots := ![(wrappedDeBruijnQueryIndex (.inl ())).val,
      (wrappedDeBruijnQueryIndex (.inr (.inr (wrappedDeBruijnShiftIndex g w layer 0)))).val,
      (wrappedDeBruijnQueryIndex (.inr (.inr (wrappedDeBruijnShiftIndex g w layer 1)))).val]
    (∀ i, x (slots i) = fieldOfBits (modulusBasis modulusTail) (alphabet.getD (sample i) [])) →
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis modulusTail)
      (wrappedDeBruijnVertexTerms clockTail modulusTail (orderOf g) alphabet packed accepts)) =
      if accepts layer.val payload (fun i => (sample i).val) then 0 else 1 := by
  intro payload packed slots hx
  have hlayer : wrappedDeBruijnLayerIndex? clockTail (orderOf g) packed = some layer.val :=
    wrappedDeBruijnLayerIndex?_vertexWord g hg layer payload
  have hslots : wrappedDeBruijnLocalQueryIndices clockTail.length (orderOf g) layer.val packed =
      slots := wrappedDeBruijnLocalQueryIndices_vertexWord g hg w layer
  simp only [wrappedDeBruijnVertexTerms, hlayer, Option.elim_some, hslots,
    show packed.drop clockTail.length = payload from drop_wrappedDeBruijnVertexWord _ _ _]
  exact eval_ternaryPredicateTerms_rejectingTernaryTuples modulusTail alphabet slots _ sample x
    hdistinct hx

/-- Each of the eighteen answer variables has degree at most the alphabet size minus one.
There is no dependence on higher variables, including the address variable at index eighteen. -/
theorem degreeOf_wrappedDeBruijnVertexTerms_le (clockTail modulusTail : List Bool)
    [Fact (Irreducible (polyOfBits (modulusTail ++ [true])))]
    (order : ℕ) (alphabet : List (List Bool)) (packed : List Bool)
    (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool) (j : ℕ) :
    (polynomialOfTerms (modulusBasis modulusTail)
      (wrappedDeBruijnVertexTerms clockTail modulusTail order alphabet packed accepts)).degreeOf j
      ≤ if j < 18 then alphabet.length - 1 else 0 := by
  unfold wrappedDeBruijnVertexTerms
  cases wrappedDeBruijnLayerIndex? clockTail order packed with
  | none =>
    simp [polynomialOfTerms_eq_sum]
  | some layer =>
    simp only [Option.elim_some]
    let slots := wrappedDeBruijnLocalQueryIndices clockTail.length order layer packed
    let rejecting := rejectingTernaryTuples alphabet.length
      (accepts layer (packed.drop clockTail.length))
    change (polynomialOfTerms (modulusBasis modulusTail)
      (ternaryPredicateTerms modulusTail alphabet slots rejecting)).degreeOf j ≤ _
    split_ifs with hj
    · exact degreeOf_ternaryPredicateTerms_le_of_injective modulusTail alphabet slots
        (wrappedDeBruijnLocalQueryIndices_injective _ _ _ _) rejecting j
    · have h := degreeOf_ternaryPredicateTerms_le modulusTail alphabet slots rejecting j
      have hempty : Finset.univ.filter (fun i => j = slots i) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro i _ heq
        exact hj (heq ▸ wrappedDeBruijnLocalQueryIndices_lt _ _ _ _ i)
      simpa only [hempty, Finset.card_empty, zero_mul] using h

/-- Local compilation is polynomial-time in the raw bit words, the framed alphabet and the
unary clock order, with a polynomial-time predicate on unary layer and color indices and
the raw payload. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnVertexTerms {I : Type}
    {enc : I ↪ List Bool} {clockTail modulusTail packed : I → List Bool}
    {order : I → ℕ} {alphabet : I → List (List Bool)}
    {accepts : I → ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hmodulus : ComputableInPolyTime modulusTail enc encBits)
    (hpacked : ComputableInPolyTime packed enc encBits)
    (horder : ComputableInPolyTime order enc encUnary)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (haccepts : ComputableInPolyTime
      (fun (((a, layer), payload), colors) => accepts a layer payload colors)
      (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)) encBool) :
    ComputableInPolyTime (fun a => wrappedDeBruijnVertexTerms (clockTail a) (modulusTail a)
      (order a) (alphabet a) (packed a) (accepts a)) enc (encList PolynomialTerm.enc) := by
  unfold wrappedDeBruijnVertexTerms
  refine (computableInPolyTime_wrappedDeBruijnLayerIndex hclock horder hpacked).optionElimWithInput
    (const []) ?_
  have hvertex : ComputableInPolyTime
      (fun p : I × ℕ => (p, (packed p.1).drop (clockTail p.1).length))
      (encProd enc encUnary) (encProd (encProd enc encUnary) encBits) := by polytime
  have hpredicate := haccepts.comp ((hvertex.comp (fst _ _)).prod (snd _ _))
  exact computableInPolyTime_ternaryPredicateTerms (by polytime) (by polytime)
    (by polytime) (computableInPolyTime_rejectingTernaryTuples (by polytime) hpredicate)

end Cslib.PCP
