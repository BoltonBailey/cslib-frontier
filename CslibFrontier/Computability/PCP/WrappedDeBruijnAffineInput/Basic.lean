/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BinaryAffineVerifier
public import CslibFrontier.Computability.PCP.WrappedDeBruijnEncodedClause
public import CslibFrontier.Computability.PCP.WrappedDeBruijnConstraintTerms
import CslibFrontier.Tactic.PolyTime

/-!
# Affine verifier inputs and encoded clauses for wrapped coloring

Constructs the encoded affine verifier input `Cslib.PCP.wrappedDeBruijnAffineInput` and the
compiled verifier input `Cslib.PCP.wrappedDeBruijnCompiledAffineInput`, certifies the selected field
and decoded root domain, defines the encoded callback
`Cslib.PCP.wrappedDeBruijnEncodedCNFAccepts`, and proves polynomial-time preparation bounds.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnAffineInput` assembles the encoded verifier input.
* `Cslib.PCP.wrappedDeBruijnCompiledAffineInput` fills in the terms for the local predicates.
* `Cslib.PCP.wrappedDeBruijnEncodedCNFAccepts` is the encoded callback.

## Main results

* `Cslib.PCP.wrappedDeBruijnAffineInput_verifierField` certifies the canonical modulus and its
  consistency and Reed–Solomon bounds.
* `Cslib.PCP.wrappedDeBruijnAffineInput_rootWord` shows that the two root decoders agree.
* `Cslib.PCP.wrappedDeBruijnAffineInput_domain` identifies the field and the decoded points.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnAffineInput` and
  `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCompiledAffineInput` give polynomial-time
  preparation bounds.
* `Cslib.PCP.wrappedDeBruijnEncodedCNFAccepts_ofClause` relates the encoded and typed callbacks.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnEncodedCNFAccepts` and
  `Cslib.PCP.computableInPolyTime_wrappedDeBruijnCNFCompiledAffineInput` prepare the compiled
  verifier in polynomial time for encoded successor-triple clauses.
-/

public section

namespace Cslib.PCP

open BinaryField Polynomial Turing.MultiTapeTM ComputableInPolyTime

/-- Assemble the explicit wrapped coloring domain and affine slots with a supplied term list
and the labeling and quotient check tape widths. The supplied answer degree is the individual
degree bound used for field selection. The field evaluation prefix spans the whole power basis. -/
@[expose]
def wrappedDeBruijnAffineInput (clockTail : List Bool) (k answerDegree : ℕ)
    (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) : BinaryAffineVerifierInput :=
  let roots := BitString.enumList (clockTail.length + k + 2)
  let slots := List.ofFn (wrappedDeBruijnAffineSlot clockTail k)
  let tail := wrappedDeBruijnVerifierModulusTail slots.length answerDegree roots.length
  ⟨tail, roots, slots, terms, labelingWidth, quotientWidth, tail.length⟩

private theorem wrappedDeBruijnAffineInput_field (clockTail : List Bool) (k answerDegree : ℕ)
    (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) :
    let input :=
      wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth quotientWidth
    Irreducible (polyOfBits (input.modulusTail ++ [true])) ∧
      clockTail.length + k + 2 < input.modulusTail.length := by
  dsimp only [wrappedDeBruijnAffineInput]
  rw [List.length_ofFn, BitString.length_enumList]
  have hpoints : 1 < 2 ^ (clockTail.length + k + 2) := Nat.one_lt_two_pow (by omega)
  obtain ⟨hmodulus, hcapacity⟩ :=
    wrappedDeBruijnVerifierModulusTail_spec (queries := 18) (degree := answerDegree) hpoints
  rw [hmodulus]
  exact ⟨(wrappedDeBruijnVerifierFieldCode_spec (queries := 18) (degree := answerDegree) hpoints).1,
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hcapacity⟩

/-- The wrapped verifier preparation selects the canonical modulus with room for
the packed roots. The field meets the consistency bound and both Reed–Solomon degree
cutoffs. The labeling cutoff is the root count. The quotient cutoff multiplies one less
than the root count by the slot count and answer degree. -/
theorem wrappedDeBruijnAffineInput_verifierField (clockTail : List Bool)
    (k answerDegree : ℕ) (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth
      quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let points := input.roots.length
    let d := input.slots.length * answerDegree
    clockTail.length + k + 2 < input.modulusTail.length ∧
      input.modulusTail ++ [true] = BinaryField.modulusBits input.modulusTail.length ∧
      100 * ((d + 1) * (points - 1)) < Nat.card (AdjoinRoot q) ∧
      points ≤ Nat.card (AdjoinRoot q) / 8 ∧ d * (points - 1) ≤ Nat.card (AdjoinRoot q) / 8 := by
  dsimp only [wrappedDeBruijnAffineInput]
  rw [List.length_ofFn, BitString.length_enumList]
  set points := 2 ^ (clockTail.length + k + 2)
  have hpoints : 1 < points := Nat.one_lt_two_pow (by omega)
  obtain ⟨hmodulus, hcapacity⟩ :=
    wrappedDeBruijnVerifierModulusTail_spec (queries := 18) (degree := answerDegree) hpoints
  have hsize := (wrappedDeBruijnVerifierFieldCode_spec (queries := 18)
    (degree := answerDegree) hpoints).2.2.2.1
  rw [← hmodulus, Nat.mul_assoc] at hsize
  have hprod : points - 1 ≤ (18 * answerDegree + 1) * (points - 1) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hquotient : 18 * answerDegree * (points - 1) ≤ (18 * answerDegree + 1) * (points - 1) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  exact ⟨(Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hcapacity,
    wrappedDeBruijnVerifierModulusTail_canonical hpoints, hsize,
    (Nat.le_div_iff_mul_le (by decide)).mpr (by omega),
    (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)⟩

/-- Every prepared root word fits the modulus width. On these words the interpolation decoder
agrees with the full polynomial residue used for the vanishing test. -/
theorem wrappedDeBruijnAffineInput_rootWord (clockTail : List Bool) (k answerDegree : ℕ)
    (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ) (word : List Bool) :
    let input :=
      wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth quotientWidth
    word ∈ input.roots → word.length ≤ input.modulusTail.length ∧
      fieldOfBits (modulusBasis input.modulusTail) word =
        AdjoinRoot.mk (polyOfBits (input.modulusTail ++ [true])) (polyOfBits word) := by
  intro input hword
  have hwidth :=
    (wrappedDeBruijnAffineInput_field clockTail k answerDegree terms labelingWidth quotientWidth).2
  have hle : word.length ≤ input.modulusTail.length :=
    (BitString.length_of_mem_enumList hword).le.trans hwidth.le
  exact ⟨hle, fieldOfBits_modulusBasis_of_length_le _ _ hle⟩

/-- The point prefix has the width of the selected field. With a full clock, the decoded
vanishing list enumerates the vertices and their translate once each. -/
theorem wrappedDeBruijnAffineInput_domain (clockTail : List Bool)
    [Fact (Irreducible (polyOfBits (clockTail ++ [true])))] {k : ℕ} (answerDegree : ℕ)
    (terms : List PolynomialTerm) (labelingWidth quotientWidth : ℕ)
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (horder : orderOf g + 1 = 2 ^ clockTail.length) :
    let input :=
      wrappedDeBruijnAffineInput clockTail k answerDegree terms labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let e := wrappedDeBruijnEmbedding q g (k := k)
    let roots := input.roots.map (AdjoinRoot.mk q ∘ polyOfBits)
    Irreducible q ∧ input.pointWidth = q.natDegree ∧ roots.Nodup ∧
      {x | x ∈ roots} = Set.range e ∪
        Set.range (fun v => e v + AdjoinRoot.root q ^ (clockTail.length + k + 1)) := by
  obtain ⟨hirr, hcapacity⟩ :=
    wrappedDeBruijnAffineInput_field clockTail k answerDegree terms labelingWidth quotientWidth
  dsimp only [wrappedDeBruijnAffineInput] at hirr hcapacity ⊢
  generalize wrappedDeBruijnVerifierModulusTail _ _ _ = tail at hirr hcapacity ⊢
  have hwidth : (polyOfBits (tail ++ [true])).natDegree = tail.length :=
    natDegree_polyOfBits_append_true tail
  refine ⟨hirr, hwidth.symm, ?_⟩
  simpa only [natDegree_polyOfBits_append_true] using
    wrappedDeBruijnEmbedding_evaluationDomain_enumList (q := polyOfBits (tail ++ [true])) (k := k) g
      (by simpa only [natDegree_polyOfBits_append_true] using horder)
      (by rw [natDegree_polyOfBits_append_true, hwidth]; exact (Nat.lt_succ_self _).trans hcapacity)

/-- The input preparation is polynomial-time in the certified parameters and supplied terms
when the number of wrapped vanishing points is polynomially bounded. The width parameters are
in unary. -/
theorem computableInPolyTime_wrappedDeBruijnAffineInput {I : Type} {enc : I ↪ List Bool}
    {clockTail : I → List Bool} {k answerDegree labelingWidth quotientWidth : I → ℕ}
    {terms : I → List PolynomialTerm}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (hdegree : ComputableInPolyTime answerDegree enc encUnary)
    (hterms : ComputableInPolyTime terms enc (encList PolynomialTerm.enc))
    (hlabeling : ComputableInPolyTime labelingWidth enc encUnary)
    (hquotient : ComputableInPolyTime quotientWidth enc encUnary)
    (hbudget : PolyBounded (fun x => (enc x).length)
      fun x => 2 ^ ((clockTail x).length + k x + 2)) :
    ComputableInPolyTime (fun x => wrappedDeBruijnAffineInput (clockTail x) (k x) (answerDegree x)
      (terms x) (labelingWidth x) (quotientWidth x)) enc BinaryAffineVerifierInput.enc := by
  have hroots := bitsEnumList_of_polyBounded (by polytime) hbudget
  have hslots := computableInPolyTime_wrappedDeBruijnAffineSlots hclock hk
  have htail := computableInPolyTime_wrappedDeBruijnVerifierModulusTail
    hslots.length_list' hdegree hroots.length_list'
  exact BinaryAffineVerifierInput.enc_mk_polyTime htail hroots hslots hterms hlabeling hquotient
    (by polytime)

/-- Prepare the wrapped coloring verifier input from an explicit alphabet, a unary-bound
clock order, and a Boolean local predicate. The field is sized using the alphabet cardinality
as the individual degree bound, and the supplied subcheck tape widths are carried through. -/
@[expose] def wrappedDeBruijnCompiledAffineInput (clockTail : List Bool) (k order : ℕ)
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) : BinaryAffineVerifierInput :=
  let input :=
    wrappedDeBruijnAffineInput clockTail k alphabet.length [] labelingWidth quotientWidth
  let terms :=
    wrappedDeBruijnConstraintTerms clockTail input.modulusTail order alphabet input.roots accepts
  { input with terms := terms }

/-- Use the domain and field laws of the low-level constructor with the compiled terms. -/
theorem wrappedDeBruijnCompiledAffineInput_eq_affineInput (clockTail : List Bool) (k order : ℕ)
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) :
    let input :=
      wrappedDeBruijnAffineInput clockTail k alphabet.length [] labelingWidth quotientWidth
    let terms :=
      wrappedDeBruijnConstraintTerms clockTail input.modulusTail order alphabet input.roots accepts
    wrappedDeBruijnCompiledAffineInput clockTail k order alphabet accepts labelingWidth
      quotientWidth =
      wrappedDeBruijnAffineInput clockTail k alphabet.length terms labelingWidth quotientWidth := by
  simp only [wrappedDeBruijnCompiledAffineInput, wrappedDeBruijnAffineInput]

/-- Full term and input preparation is polynomial-time when the wrapped domain has polynomial
size and the predicate is polynomial-time on unary layer and color indices and the raw payload.
The layer order, payload parameter and subcheck tape widths are unary. -/
theorem computableInPolyTime_wrappedDeBruijnCompiledAffineInput {I : Type}
    {enc : I ↪ List Bool} {clockTail : I → List Bool} {k order labelingWidth quotientWidth : I → ℕ}
    {alphabet : I → List (List Bool)} {accepts : I → ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (horder : ComputableInPolyTime order enc encUnary)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hlabeling : ComputableInPolyTime labelingWidth enc encUnary)
    (hquotient : ComputableInPolyTime quotientWidth enc encUnary)
    (hbudget : PolyBounded (fun x => (enc x).length)
      fun x => 2 ^ ((clockTail x).length + k x + 2))
    (haccepts : ComputableInPolyTime
      (fun (((a, layer), payload), colors) => accepts a layer payload colors)
      (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)) encBool) :
    ComputableInPolyTime (fun x => wrappedDeBruijnCompiledAffineInput (clockTail x) (k x)
      (order x) (alphabet x) (accepts x) (labelingWidth x) (quotientWidth x))
      enc BinaryAffineVerifierInput.enc := by
  let prepare := fun x => wrappedDeBruijnAffineInput (clockTail x) (k x) (alphabet x).length
    [] (labelingWidth x) (quotientWidth x)
  have hprepare : ComputableInPolyTime prepare enc BinaryAffineVerifierInput.enc :=
    computableInPolyTime_wrappedDeBruijnAffineInput hclock hk halphabet.length_list'
      (const []) hlabeling hquotient hbudget
  have htail := BinaryAffineVerifierInput.enc_modulusTail_polyTime hprepare
  have hroots := BinaryAffineVerifierInput.enc_roots_polyTime hprepare
  have hterms := computableInPolyTime_wrappedDeBruijnConstraintTerms hclock htail horder halphabet
    hroots haccepts
  exact BinaryAffineVerifierInput.enc_mk_polyTime htail hroots
    (BinaryAffineVerifierInput.enc_slots_polyTime hprepare) hterms hlabeling hquotient
    (BinaryAffineVerifierInput.enc_pointWidth_polyTime hprepare)

/-- The field selector supplies an irreducible modulus for every compiled verifier input. -/
theorem irreducible_wrappedDeBruijnCompiledAffineInput (clockTail : List Bool) (k order : ℕ)
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k order alphabet accepts
      labelingWidth quotientWidth
    Irreducible (polyOfBits (input.modulusTail ++ [true])) := by
  dsimp only [wrappedDeBruijnCompiledAffineInput]
  exact (wrappedDeBruijnAffineInput_field clockTail k alphabet.length []
    labelingWidth quotientWidth).1

/-- The same bit check as `wrappedDeBruijnCNFAccepts`, on encoded clauses. `width` is the
parameter `k` and `depth` is the parameter `order`: a layer outside `0, …, depth` accepts, and a
clause whose anchor word has length other than `width + 1` is skipped. -/
@[expose]
def wrappedDeBruijnEncodedCNFAccepts (cls : List WrappedDeBruijnEncodedClause)
    (width depth layer : ℕ) (payload : List Bool) (colors : Fin 3 → ℕ) : Bool :=
  if layer < depth + 1 then
    cls.all fun cl =>
      decide (cl.anchorWord.length ≠ width + 1) ||
        wrappedDeBruijnBitClause layer payload colors cl.anchorWord cl.anchorLayer cl.polarity
  else
    true

/-- The encoded callback agrees with `wrappedDeBruijnCNFAccepts` on clauses produced by
`wrappedDeBruijnEncodedClauseOf`. `k` is the word width and `m` is the layer bound. -/
theorem wrappedDeBruijnEncodedCNFAccepts_ofClause {k m : ℕ}
    (cls : List (WrappedDeBruijnClause k m)) (layer : ℕ) (payload : List Bool)
    (colors : Fin 3 → ℕ) :
    wrappedDeBruijnEncodedCNFAccepts (cls.map wrappedDeBruijnEncodedClauseOf) k m layer payload
        colors =
      wrappedDeBruijnCNFAccepts cls layer payload colors := by
  unfold wrappedDeBruijnEncodedCNFAccepts wrappedDeBruijnCNFAccepts
  split_ifs with h
  · rw [List.all_map]
    apply congrArg (List.all cls)
    funext cl
    rw [Function.comp_apply, length_wrappedDeBruijnEncodedClauseOf,
      wrappedDeBruijnEncodedClauseOf]
    simp
  · rfl

attribute [local fun_prop]
  WrappedDeBruijnEncodedClause.enc_anchorWord_polyTime
  WrappedDeBruijnEncodedClause.enc_anchorLayer_polyTime
  WrappedDeBruijnEncodedClause.enc_polarity_polyTime
  ComputableInPolyTime.bool_or'

/-- The encoded callback is polynomial time in the clause list, the unary width, the unary
order, the unary layer, the payload, and the three unary color indices. The order is the layer
bound of the same callback. -/
theorem computableInPolyTime_wrappedDeBruijnEncodedCNFAccepts {I : Type} {enc : I ↪ List Bool}
    {cls : I → List WrappedDeBruijnEncodedClause} {width depth : I → ℕ}
    (hcls : ComputableInPolyTime cls enc (encList WrappedDeBruijnEncodedClause.enc))
    (hwidth : ComputableInPolyTime width enc encUnary)
    (hdepth : ComputableInPolyTime depth enc encUnary) :
    ComputableInPolyTime
      (fun (((a, layer), payload), colors) =>
        wrappedDeBruijnEncodedCNFAccepts (cls a) (width a) (depth a) layer payload colors)
      (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)) encBool := by
  unfold wrappedDeBruijnEncodedCNFAccepts wrappedDeBruijnBitClause
  dsimp only
  polytime

/-- Preparing the compiled verifier for encoded successor-triple clauses on alphabet
`[[false], [true]]` is polynomial time. `k x` is the word width and `order x` is the layer bound
used by the callback. -/
theorem computableInPolyTime_wrappedDeBruijnCNFCompiledAffineInput {I : Type} {enc : I ↪ List Bool}
    {clockTail : I → List Bool} {k order labelingWidth quotientWidth : I → ℕ}
    {cls : I → List WrappedDeBruijnEncodedClause}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (horder : ComputableInPolyTime order enc encUnary)
    (hlabeling : ComputableInPolyTime labelingWidth enc encUnary)
    (hquotient : ComputableInPolyTime quotientWidth enc encUnary)
    (hcls : ComputableInPolyTime cls enc (encList WrappedDeBruijnEncodedClause.enc))
    (hbudget : PolyBounded (fun x => (enc x).length)
      fun x => 2 ^ ((clockTail x).length + k x + 2)) :
    ComputableInPolyTime (fun x => wrappedDeBruijnCompiledAffineInput (clockTail x) (k x)
      (order x) [[false], [true]]
      (fun layer payload colors =>
        wrappedDeBruijnEncodedCNFAccepts (cls x) (k x) (order x) layer payload colors)
      (labelingWidth x) (quotientWidth x)) enc BinaryAffineVerifierInput.enc :=
  computableInPolyTime_wrappedDeBruijnCompiledAffineInput hclock hk horder
    (ComputableInPolyTime.const (encOut := encList encBits) [[false], [true]])
    hlabeling hquotient hbudget
    (computableInPolyTime_wrappedDeBruijnEncodedCNFAccepts hcls hk horder)

end Cslib.PCP
