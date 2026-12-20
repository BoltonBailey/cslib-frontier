/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate


public import CslibFrontier.Computability.PCP.WrappedDeBruijnAffineInput.Basic
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Data.List.GetD

/-!
# Affine verifier inputs for wrapped coloring

The wrapped coloring domain and its eighteen queries determine the modulus selection and the
field-point prefix in the encoded affine verifier input. The low-level construction takes the terms
and two subcheck tape widths as inputs. The compiler uses the prepared field and roots to derive
the terms from the supplied alphabet and local predicate.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnAffineInput` assembles the encoded verifier input.
* `Cslib.PCP.wrappedDeBruijnCompiledAffineInput` fills in the terms for the local predicates.
* `Cslib.PCP.WrappedDeBruijnEncodedClause` is one successor triple as anchor bits, a unary layer,
  and a polarity indexed by `Fin 3`.
* `Cslib.PCP.wrappedDeBruijnEncodedClauseOf` reads a typed clause into that record. The anchor
  word has length `k + 1`.
* `Cslib.PCP.wrappedDeBruijnEncodedCNFAccepts` is the encoded callback. A clause whose anchor
  word has length other than `width + 1` is skipped.

## Main results

* `Cslib.PCP.wrappedDeBruijnAffineInput_domain` identifies the field and the decoded points.
* `Cslib.PCP.wrappedDeBruijnAffineInput_rootWord` shows that the two root decoders agree.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnAffineInput` gives the preparation time bound
  when the explicit domain has polynomial size.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCompiledAffineInput` extends that bound to
  preparation with a polynomial-time local predicate.
* `Cslib.PCP.eval_wrappedDeBruijnCompiledAffineInput_vertex` identifies the two compiled
  equations at each vertex: the local rejection bit and the alphabet membership check.
* `Cslib.PCP.eval_wrappedDeBruijnCompiledAffineInput_roots_eq_zero_iff` characterizes
  simultaneous vanishing by a valid coloring agreeing with the supplied labeling.
* `Cslib.PCP.wrappedDeBruijnAffineInput_verifierField` certifies the canonical modulus
  and its consistency and Reed–Solomon bounds.
* `Cslib.PCP.exists_wrappedDeBruijnCompiledAffineInput_polynomial_iff` characterizes
  satisfiability by a labeling polynomial below the vertex-count degree bound.
* `Cslib.PCP.exists_wrappedDeBruijnCNFCompiledAffineInput_polynomial_iff` specializes that
  characterization to local CNF clauses, with alphabet symbol `0` read as `false` and symbol
  `1` read as `true`.
* `Cslib.PCP.exists_wrappedDeBruijnCompiledAffineInput_constraint` puts the compiled
  polynomial on the verifier's finite slot type and certifies its individual degrees.
* `Cslib.PCP.wrappedDeBruijnEncodedCNFAccepts_ofClause` shows the encoded callback agrees with
  the typed one on clauses from `wrappedDeBruijnEncodedClauseOf`.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnEncodedCNFAccepts` accepts an encoded clause
  list in polynomial time for an instance-varying width and order.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCNFCompiledAffineInput` prepares the compiled
  verifier from that callback.
-/

public section

namespace Cslib.PCP

open BinaryField Polynomial Turing.MultiTapeTM ComputableInPolyTime


private theorem mk_polyOfBits_taggedVertex {clockTail : List Bool}
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))]
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true]))) {q : (ZMod 2)[X]} {k : ℕ}
    (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) (tag : Bool) :
    let payload := List.ofFn fun j => BitString.bitEquiv (w j)
    let packed := wrappedDeBruijnVertexWord clockTail i.val payload
    AdjoinRoot.mk q (polyOfBits (packed ++ [tag])) =
      wrappedDeBruijnEmbedding q g ⟨w, i⟩ +
        if tag then AdjoinRoot.root q ^ (clockTail.length + k + 1) else 0 := by
  intro payload packed
  have hlen : packed.length = clockTail.length + k + 1 := by
    simp [packed, payload, length_wrappedDeBruijnVertexWord, Nat.add_assoc]
  simp only [polyOfBits_append, hlen, map_add, map_mul, map_pow, AdjoinRoot.mk_X,
    wrappedDeBruijnEmbedding, show polyOfBits packed = wrappedDeBruijnPolynomial g ⟨w, i⟩ from
      polyOfBits_wrappedDeBruijnVertexWord g hg w i]
  cases tag <;> simp [polyOfBits_cons, polyOfBits_nil, BitString.bitEquiv_symm_false,
    BitString.bitEquiv_symm_true]

private theorem enumList_decoded_injOn {modulusTail : List Bool} {n : ℕ}
    (hle : n ≤ modulusTail.length) :
    Set.InjOn (fieldOfBits (modulusBasis modulusTail)) {word | word ∈ BitString.enumList n} := by
  intro u hu v hv heq
  let B := modulusBasis modulusTail
  have hlu := BitString.length_of_mem_enumList hu
  have hlv := BitString.length_of_mem_enumList hv
  apply List.ext_getElem (hlu.trans hlv.symm)
  intro b hbu hbv
  have hbit := congrArg (fun x => B.repr x ⟨b, hbu.trans_le (hlu ▸ hle)⟩) heq
  exact BitString.bitEquiv.symm.injective (by
    simpa only [B, repr_fieldOfBits, Fin.val_mk, List.getD_eq_getElem _ _ hbu,
      List.getD_eq_getElem _ _ hbv] using hbit)

private theorem enumList_decoded_injective {modulusTail : List Bool} {n : ℕ}
    (hle : n ≤ modulusTail.length) :
    Function.Injective fun j : Fin (BitString.enumList n).length =>
      fieldOfBits (modulusBasis modulusTail) ((BitString.enumList n).getD j []) := by
  intro i j heq
  have hword := enumList_decoded_injOn hle (List.getD_mem [] i.isLt) (List.getD_mem [] j.isLt) heq
  apply List.nodup_iff_injective_getElem.mp (BitString.nodup_enumList n)
  simpa only [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] using hword

private theorem compiled_fields (clockTail : List Bool) (k order : ℕ)
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k order alphabet accepts
      labelingWidth quotientWidth
    clockTail.length + k + 2 < input.modulusTail.length ∧
      input.roots = BitString.enumList (clockTail.length + k + 2) ∧
      input.slots = List.ofFn (wrappedDeBruijnAffineSlot clockTail k) ∧
      input.terms = wrappedDeBruijnConstraintTerms clockTail input.modulusTail order alphabet
        input.roots accepts := by
  dsimp only [wrappedDeBruijnCompiledAffineInput]
  refine ⟨(wrappedDeBruijnAffineInput_verifierField clockTail k alphabet.length [] labelingWidth
    quotientWidth).1, ?_, ?_, rfl⟩ <;> dsimp only [wrappedDeBruijnAffineInput]

private theorem taggedVertex_mem_enumList (clockTail : List Bool) {k : ℕ} (i : ℕ)
    (w : Fin (k + 1) → ZMod 2) (tag : Bool) :
    wrappedDeBruijnVertexWord clockTail i (List.ofFn fun j => BitString.bitEquiv (w j)) ++ [tag] ∈
      BitString.enumList (clockTail.length + k + 2) := by
  rw [BitString.mem_enumList]
  simp [length_wrappedDeBruijnVertexWord, Nat.add_assoc]

local macro "compiledAffineArgs" input:term:arg q:term:arg f:term:arg word:term:arg : term =>
  `(fun j =>
    let point := AdjoinRoot.mk $q (polyOfBits $word)
    let labels := (BinaryAffineVerifierInput.slots $input).map fun slot =>
      $f (AdjoinRoot.mk $q (polyOfBits
        (AffineLabelSlot.address slot (BinaryAffineVerifierInput.modulusTail $input) $word)))
    (labels ++ [point]).getD j 0)

local macro "compiledAffineEval"
    input:term:arg q:term:arg B:term:arg f:term:arg word:term:arg : term =>
  `(MvPolynomial.eval (compiledAffineArgs $input $q $f $word)
    (polynomialOfTerms $B (BinaryAffineVerifierInput.terms $input)))

/-- With a labeling interpreted as a field function, the compiler's equation at a packed
original vertex is its local rejection bit, provided the three colors are in the decoded
alphabet. The equation at the translated vertex vanishes exactly for an alphabet symbol.
The evaluation uses the verifier's slot order and appends the decoded point after the labels. -/
theorem eval_wrappedDeBruijnCompiledAffineInput_vertex {clockTail : List Bool}
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))]
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true]))) {k : ℕ}
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) (w : Fin (k + 1) → ZMod 2) (i : Fin (orderOf g + 1)) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k (orderOf g) alphabet accepts
      labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail k (orderOf g) alphabet accepts labelingWidth quotientWidth⟩
    let B := modulusBasis input.modulusTail
    let payload := List.ofFn fun j => BitString.bitEquiv (w j)
    let packed := wrappedDeBruijnVertexWord clockTail i.val payload
    let vertex : WrappedDeBruijnVertex k (orderOf g) := ⟨w, i⟩
    let embed := wrappedDeBruijnEmbedding q g (k := k)
    let neighbors := ![vertex, wrappedDeBruijnSuccessor 0 vertex, wrappedDeBruijnSuccessor 1 vertex]
    ∀ f : AdjoinRoot q → AdjoinRoot q,
      let args (tag : Bool) := compiledAffineArgs input q f (packed ++ [tag])
      let evaluate (tag : Bool) := MvPolynomial.eval (args tag) (polynomialOfTerms B input.terms)
      ((evaluate true = 0 ↔ f (embed vertex) ∈ alphabet.map (fieldOfBits B))) ∧
      ((Function.Injective fun j : Fin alphabet.length => fieldOfBits B (alphabet.getD j [])) →
        ∀ colors : Fin 3 → Fin alphabet.length,
          (∀ j, f (embed (neighbors j)) = fieldOfBits B (alphabet.getD (colors j) [])) →
          evaluate false = if accepts i.val payload (fun j => (colors j).val) then 0 else 1) := by
  intro input q hq B payload packed vertex embed neighbors f args evaluate
  obtain ⟨hwidth, hroots, hslotsEq, hterms⟩ :=
    compiled_fields clockTail k (orderOf g) alphabet accepts labelingWidth quotientWidth
  have hslots : input.slots.length = 18 := hslotsEq ▸ List.length_ofFn
  have hmem (tag : Bool) : packed ++ [tag] ∈ input.roots :=
    hroots ▸ taggedVertex_mem_enumList clockTail i.val w tag
  have hpoint (tag : Bool) : args tag 18 = fieldOfBits B (packed ++ [tag]) := by
    simp only [args, List.getD_append_singleton, List.length_map, hslots,
      lt_irrefl, ite_false, ite_true]
    exact (fieldOfBits_modulusBasis_of_length_le input.modulusTail _
      ((BitString.length_of_mem_enumList (hroots ▸ hmem tag)).le.trans hwidth.le)).symm
  have hslice (tag : Bool) :
      evaluate tag = MvPolynomial.eval (args tag) (polynomialOfTerms B
        (if tag then alphabetMembershipTerms input.modulusTail alphabet 1
        else wrappedDeBruijnVertexTerms clockTail input.modulusTail (orderOf g)
          alphabet packed accepts)) := by
    dsimp only [evaluate]
    rw [hterms]
    exact eval_wrappedDeBruijnConstraintTerms clockTail input.modulusTail (orderOf g) alphabet
      input.roots accepts packed tag (hmem tag) (args tag)
      (hroots ▸ enumList_decoded_injective hwidth.le) (hpoint tag)
  have hquery (tag : Bool) (j : Fin 18) :
      let point := AdjoinRoot.mk q (polyOfBits (packed ++ [tag]))
      args tag j.val = f (match wrappedDeBruijnQueryIndex.symm j with
        | .inl () => point
        | .inr (.inl ()) => point + AdjoinRoot.root q ^ (clockTail.length + k + 1)
        | .inr (.inr c) => AdjoinRoot.root q * point +
          wrappedDeBruijnShift (polyOfBits (clockTail ++ [true])) q k c) := by
    dsimp only [args]
    rw [hslotsEq, List.map_ofFn,
      List.getD_append _ _ _ _ (by simpa only [List.length_ofFn] using j.isLt),
      List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),
      List.getElem_ofFn, Function.comp_apply]
    exact congrArg f
      (mk_polyOfBits_wrappedDeBruijnAffineSlot_address clockTail input.modulusTail k j _)
  have htranslate : args true 1 = f (embed vertex) := by
    have h := hquery true (wrappedDeBruijnQueryIndex (.inr (.inl ())))
    dsimp only at h
    rw [Equiv.symm_apply_apply, mk_polyOfBits_taggedVertex g hg w i true] at h
    let _ : CharP (AdjoinRoot q) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot q)).injective 2
    simpa [wrappedDeBruijnQueryIndex_translate, embed, vertex, add_assoc,
      CharTwo.add_self_eq_zero] using h
  refine ⟨?_, ?_⟩
  · rw [hslice]
    simp only [ite_true]
    exact (eval_polynomialOfTerms_alphabetMembershipTerms input.modulusTail alphabet 1
      (args true)).trans (by rw [htranslate])
  · intro hdistinct colors hcolors
    rw [hslice]
    simp only [Bool.false_eq_true, ite_false]
    refine eval_wrappedDeBruijnVertexTerms g hg input.modulusTail alphabet w i accepts colors
      (args false) hdistinct ?_
    intro j
    refine Eq.trans ?_ (hcolors j)
    have hvertex : AdjoinRoot.mk q (polyOfBits (packed ++ [false])) = embed vertex := by
      simpa only [Bool.false_eq_true, ite_false, add_zero] using
        mk_polyOfBits_taggedVertex g hg (q := q) w i false
    have hself := hquery false (wrappedDeBruijnQueryIndex (.inl ()))
    dsimp only at hself
    rw [Equiv.symm_apply_apply, hvertex] at hself
    have hsuccessor (edge : ZMod 2) :
        args false (wrappedDeBruijnQueryIndex (.inr (.inr
          (wrappedDeBruijnShiftIndex g w i edge)))).val =
          f (embed (wrappedDeBruijnSuccessor edge vertex)) := by
      have h := hquery false (wrappedDeBruijnQueryIndex (.inr (.inr
        (wrappedDeBruijnShiftIndex g w i edge))))
      dsimp only at h
      rw [Equiv.symm_apply_apply, hvertex] at h
      exact h.trans (congrArg f (wrappedDeBruijnEmbedding_step g hg w i edge).symm)
    exact Fin.cases hself
      (Fin.cases (hsuccessor 0) (Fin.cases (hsuccessor 1) fun i => i.elim0)) j

/-- For a full-order clock and distinct decoded alphabet symbols, the compiled constraint
vanishes on every root word exactly when the labeling agrees on the original vertices with
a valid coloring. This is the equation-checking step of [BenSassonSudan2008], §5.2,
pp. 582–583, following (5.5), with an explicit alphabet and the verifier's eighteen slots.
The labeling is an arbitrary field function. -/
theorem eval_wrappedDeBruijnCompiledAffineInput_roots_eq_zero_iff {clockTail : List Bool}
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))]
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true])))
    (horder : orderOf g + 1 = 2 ^ clockTail.length) {k : ℕ}
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k (orderOf g) alphabet accepts
      labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail k (orderOf g) alphabet accepts labelingWidth quotientWidth⟩
    let B := modulusBasis input.modulusTail
    let symbol := fun j : Fin alphabet.length => fieldOfBits B (alphabet.getD j [])
    let V := WrappedDeBruijnVertex k (orderOf g)
    let payload := fun v : V => List.ofFn fun j => BitString.bitEquiv (v.word j)
    let I : WrappedDeBruijnColoringInstance (Fin alphabet.length) :=
      ⟨k, orderOf g, fun v colors =>
        accepts v.layer.val (payload v) (fun j => (colors j).val) = true⟩
    let embed := wrappedDeBruijnEmbedding q g (k := k)
    Function.Injective symbol →
      ∀ f : AdjoinRoot q → AdjoinRoot q,
        let evaluate (word : List Bool) := compiledAffineEval input q B f word
        (∀ word ∈ input.roots, evaluate word = 0) ↔
          ∃ color : V → Fin alphabet.length,
            ∀ v, f (embed v) = symbol (color v) ∧ I.Valid color v := by
  classical
  intro input q hq B symbol V payload I embed hdistinct f evaluate
  obtain ⟨hwidth, hroots, _, _⟩ :=
    compiled_fields clockTail k (orderOf g) alphabet accepts labelingWidth quotientWidth
  let tagged := fun (v : V) (tag : Bool) =>
    wrappedDeBruijnVertexWord clockTail v.layer.val (payload v) ++ [tag]
  have hmem (v : V) (tag : Bool) : tagged v tag ∈ input.roots :=
    hroots ▸ taggedVertex_mem_enumList clockTail v.layer.val v.word tag
  have hvertex (v : V) :=
    eval_wrappedDeBruijnCompiledAffineInput_vertex g hg alphabet accepts labelingWidth
      quotientWidth v.word v.layer f
  have hlocal (color : V → Fin alphabet.length) (hcolor : ∀ v, f (embed v) = symbol (color v))
      (v : V) : evaluate (tagged v false) = 0 ↔ I.Valid color v := by
    let colors := ![color v, color (wrappedDeBruijnSuccessor 0 v),
      color (wrappedDeBruijnSuccessor 1 v)]
    have hlabels : ∀ j : Fin 3,
        f (embed (![v, wrappedDeBruijnSuccessor 0 v, wrappedDeBruijnSuccessor 1 v] j)) =
          symbol (colors j) :=
      Fin.cases (hcolor v) (Fin.cases (hcolor (wrappedDeBruijnSuccessor 0 v))
        (Fin.cases (hcolor (wrappedDeBruijnSuccessor 1 v)) fun i => i.elim0))
    have h : evaluate (tagged v false) =
        if accepts v.layer.val (payload v) (fun j => (colors j).val) then 0 else 1 :=
      (hvertex v).2 hdistinct colors hlabels
    change _ ↔ accepts v.layer.val (payload v) (fun j => (colors j).val) = true
    rw [h]
    cases accepts v.layer.val (payload v) (fun j => (colors j).val) <;> simp
  constructor
  · intro hzero
    have hsymbols (v : V) : ∃ j : Fin alphabet.length, f (embed v) = symbol j := by
      have hm := (hvertex v).1.mp (hzero _ (hmem v true))
      obtain ⟨word, hm, heq⟩ := List.mem_map.mp hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
      exact ⟨⟨j, hj⟩, by
        simpa only [symbol, Fin.val_mk, List.getD_eq_getElem _ _ hj] using heq.symm⟩
    choose color hcolor using hsymbols
    exact ⟨color, fun v => ⟨hcolor v,
      (hlocal color hcolor v).mp (hzero _ (hmem v false))⟩⟩
  · rintro ⟨color, hcolor⟩ word hword
    have hdecode (w : List Bool) (hw : w ∈ input.roots) :
        fieldOfBits B w = AdjoinRoot.mk q (polyOfBits w) :=
      fieldOfBits_modulusBasis_of_length_le input.modulusTail w
        ((BitString.length_of_mem_enumList (hroots ▸ hw)).le.trans hwidth.le)
    have hd : {x | x ∈ input.roots.map (AdjoinRoot.mk q ∘ polyOfBits)} =
        Set.range embed ∪
          Set.range (fun v => embed v + AdjoinRoot.root q ^ (clockTail.length + k + 1)) := by
      rw [hroots]
      simpa only [embed, natDegree_polyOfBits_append_true] using
        (wrappedDeBruijnEmbedding_evaluationDomain_enumList (q := q) (k := k) g
          (by simpa only [natDegree_polyOfBits_append_true] using horder)
          (by simpa only [q, natDegree_polyOfBits_append_true] using
            (Nat.lt_succ_self _).trans hwidth)).2
    have heq (v : V) (tag : Bool) (h : AdjoinRoot.mk q (polyOfBits (tagged v tag)) =
        AdjoinRoot.mk q (polyOfBits word)) : tagged v tag = word :=
      enumList_decoded_injOn hwidth.le (hroots ▸ hmem v tag) (hroots ▸ hword)
        ((hdecode _ (hmem v tag)).trans (h.trans (hdecode word hword).symm))
    rcases hd.subset (List.mem_map.mpr ⟨word, hword, rfl⟩) with ⟨v, hv⟩ | ⟨v, hv⟩
    · rw [← heq v false (Eq.trans (by
        simpa only [tagged, payload, embed, Bool.false_eq_true, ite_false, add_zero] using
          mk_polyOfBits_taggedVertex g hg (q := q) v.word v.layer false) hv)]
      exact (hlocal color (fun u => (hcolor u).1) v).mpr (hcolor v).2
    · rw [← heq v true (Eq.trans (by
        simpa only [tagged, payload, embed, ite_true] using
          mk_polyOfBits_taggedVertex g hg (q := q) v.word v.layer true) hv)]
      rw [(hvertex v).1, (hcolor v).1]
      exact List.mem_map.mpr ⟨alphabet.getD (color v) [], List.getD_mem [] (color v).isLt, rfl⟩

/-- The compiled affine constraint from [BenSassonSudan2008], §5.2, p. 583, has a labeling
polynomial of degree below the number of original vertices that makes every root equation
vanish exactly when the wrapped coloring instance is satisfiable. The clock has full order
and the decoded alphabet symbols are distinct. -/
theorem exists_wrappedDeBruijnCompiledAffineInput_polynomial_iff {clockTail : List Bool}
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))]
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true])))
    (horder : orderOf g + 1 = 2 ^ clockTail.length) {k : ℕ}
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k (orderOf g) alphabet accepts
      labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail k (orderOf g) alphabet accepts labelingWidth quotientWidth⟩
    let B := modulusBasis input.modulusTail
    let symbol := fun j : Fin alphabet.length => fieldOfBits B (alphabet.getD j [])
    let V := WrappedDeBruijnVertex k (orderOf g)
    let I : WrappedDeBruijnColoringInstance (Fin alphabet.length) :=
      ⟨k, orderOf g, fun v colors =>
        accepts v.layer.val (List.ofFn fun j => BitString.bitEquiv (v.word j))
          (fun j => (colors j).val) = true⟩
    let vanishes (f : AdjoinRoot q → AdjoinRoot q) :=
      ∀ word ∈ input.roots, compiledAffineEval input q B f word = 0
    Function.Injective symbol →
      ((∃ witness : (AdjoinRoot q)[X], witness.degree < Fintype.card V ∧ vanishes witness.eval) ↔
        I.Satisfiable) := by
  intro input q hq B symbol V I vanishes hdistinct
  have hdeg : (polyOfBits (clockTail ++ [true])).natDegree + k < q.natDegree := by
    simpa only [q, natDegree_polyOfBits_append_true, input,
      wrappedDeBruijnCompiledAffineInput] using
      (Nat.le_add_right (clockTail.length + k) 2).trans_lt
        (wrappedDeBruijnAffineInput_verifierField clockTail k alphabet.length [] labelingWidth
          quotientWidth).1
  exact I.exists_polynomial_iff_satisfiable (wrappedDeBruijnEmbedding q g)
    (wrappedDeBruijnEmbedding_injective g hdeg) symbol vanishes
    (eval_wrappedDeBruijnCompiledAffineInput_roots_eq_zero_iff g hg horder alphabet accepts
      labelingWidth quotientWidth hdistinct)

/-- The compiled terms represent a typed constraint whose variables are the affine answer
slots followed by the address. The address degree is below the root count and each answer
degree is bounded by the alphabet length. -/
theorem exists_wrappedDeBruijnCompiledAffineInput_constraint (clockTail : List Bool)
    (k order : ℕ) (alphabet : List (List Bool))
    (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool) (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k order alphabet accepts
      labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail k order alphabet accepts labelingWidth quotientWidth⟩
    let B := modulusBasis input.modulusTail
    ∃ constraint : MvPolynomial (Fin (input.slots.length + 1)) (AdjoinRoot q),
      polynomialOfTerms B input.terms = MvPolynomial.rename Fin.val constraint ∧
      constraint.degreeOf (Fin.last input.slots.length) ≤ input.roots.length - 1 ∧
      ∀ i : Fin input.slots.length, constraint.degreeOf i.castSucc ≤ alphabet.length := by
  intro input q hq B
  obtain ⟨_, _, hslotsEq, hterms⟩ :=
    compiled_fields clockTail k order alphabet accepts labelingWidth quotientWidth
  let p := polynomialOfTerms B input.terms
  have hslots : input.slots.length = 18 := hslotsEq ▸ List.length_ofFn
  have hdegree (j : ℕ) :
      p.degreeOf j ≤ if j = 18 then input.roots.length - 1
        else if j < 18 then alphabet.length else 0 := by
    dsimp only [p]
    rw [hterms]
    exact degreeOf_wrappedDeBruijnConstraintTerms_le clockTail input.modulusTail order alphabet
      input.roots accepts j
  have hvars : ↑p.vars ⊆ Set.range (Fin.val : Fin (input.slots.length + 1) → ℕ) := by
    intro j hj
    have hjlt : j < input.slots.length + 1 := by
      by_contra! h
      exact MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hj (Nat.eq_zero_of_le_zero (by
        simpa only [show j ≠ 18 by omega, show ¬ j < 18 by omega, ite_false] using hdegree j))
    exact ⟨⟨j, hjlt⟩, rfl⟩
  obtain ⟨constraint, heq⟩ := p.exists_rename_eq_of_vars_subset_range _ Fin.val_injective hvars
  have htyped (i : Fin (input.slots.length + 1)) : p.degreeOf i.val = constraint.degreeOf i := by
    rw [← heq, MvPolynomial.degreeOf_rename_of_injective Fin.val_injective]
  refine ⟨constraint, heq.symm, ?_, ?_⟩
  · rw [← htyped]
    simpa only [Fin.val_last, hslots, ite_true] using hdegree 18
  · intro i
    have hi : i.val < 18 := hslots ▸ i.isLt
    rw [← htyped, Fin.val_castSucc]
    simpa only [hi.ne, hi, ite_false, ite_true] using hdegree i.val

/-- The two alphabet words `false` and `true` decode to `0` and `1` in the compiled field, so
they name distinct symbols whenever that field is a field. -/
theorem injective_wrappedDeBruijnCNFAlphabet {modulusTail : List Bool}
    [Fact (Irreducible (polyOfBits (modulusTail ++ [true])))] :
    Function.Injective fun j : Fin 2 =>
      fieldOfBits (modulusBasis modulusTail) (([[false], [true]]).getD j []) := by
  have hfalse : fieldOfBits (modulusBasis modulusTail) [false] = 0 := by
    rw [fieldOfBits_modulusBasis]
    cases modulusTail with
    | nil => simp [polyOfBits_nil]
    | cons _ _ => simp [polyOfBits_cons, polyOfBits_nil, BitString.bitEquiv_symm_false]
  intro a b hab
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨b, rfl⟩
  · rfl
  · exact absurd (hfalse.symm.trans ((Fin.eq_zero b ▸ hab).trans (fieldOfBits_modulusBasis_one _)))
      zero_ne_one
  · exact absurd ((fieldOfBits_modulusBasis_one _).symm.trans ((Fin.eq_zero a ▸ hab).trans hfalse))
      one_ne_zero
  · rw [Fin.eq_zero a, Fin.eq_zero b]

/-- Local clauses on the wrapped graph, read with alphabet symbol `0` as `false` and symbol `1`
as `true`, have a labeling polynomial of degree below the vertex count that makes every compiled
root equation vanish exactly when their CNF is satisfiable. The clock has full order. This is
the successor-supported case of [BenSassonSudan2008], Definition 5.7. It is not Theorem 5.8, and
routing an arbitrary CNF onto these clauses remains open (#8457). Polynomial-time preparation is
certified for the encoded callback `wrappedDeBruijnEncodedCNFAccepts`, which agrees with this
typed callback by `wrappedDeBruijnEncodedCNFAccepts_ofClause`, rather than directly for the
dependent `wrappedDeBruijnCNFAccepts`. -/
theorem exists_wrappedDeBruijnCNFCompiledAffineInput_polynomial_iff {clockTail : List Bool}
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))]
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true])))
    (horder : orderOf g + 1 = 2 ^ clockTail.length) {k : ℕ}
    (cls : List (WrappedDeBruijnClause k (orderOf g)))
    (labelingWidth quotientWidth : ℕ) :
    let alphabet : List (List Bool) := [[false], [true]]
    let accepts := wrappedDeBruijnCNFAccepts cls
    let input := wrappedDeBruijnCompiledAffineInput clockTail k (orderOf g) alphabet accepts
      labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
      clockTail k (orderOf g) alphabet accepts labelingWidth quotientWidth⟩
    let B := modulusBasis input.modulusTail
    let V := WrappedDeBruijnVertex k (orderOf g)
    let vanishes (f : AdjoinRoot q → AdjoinRoot q) :=
      ∀ word ∈ input.roots, compiledAffineEval input q B f word = 0
    (∃ witness : (AdjoinRoot q)[X], witness.degree < Fintype.card V ∧ vanishes witness.eval) ↔
      (wrappedDeBruijnCNFOfClauses cls).Satisfiable := by
  intro alphabet accepts input q hq B V vanishes
  exact (exists_wrappedDeBruijnCompiledAffineInput_polynomial_iff g hg horder alphabet accepts
      labelingWidth quotientWidth
      (injective_wrappedDeBruijnCNFAlphabet (modulusTail := input.modulusTail))).trans
    (satisfiable_wrappedDeBruijnCNFAccepts_iff cls)

end Cslib.PCP
