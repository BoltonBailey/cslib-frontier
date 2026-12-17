/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BinaryAffineReedSolomon
public import CslibFrontier.Computability.PCP.WrappedDeBruijnAffineInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PCP.ReedSolomonEncodedVerifier
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Foundations.FieldTheory.Finite.PrimitivePolynomial

/-!
# The paired affine verifier for wrapped coloring

The compiled affine input fixes the root domain, ordered affine slots, and encoded
constraint. The verifier checks the labeling and the nodal quotient through paired
Reed–Solomon checks on a shared random tape.

## Main results

* `Cslib.PCP.wrappedDeBruijnCompiledAffineVerifier_correct` gives perfect completeness and
  a quantitative rejection bound for the compiled wrapped coloring instance.
* `Cslib.PCP.wrappedDeBruijnCompiledAffineVerifier_selectedClock_correct` specializes completeness
  and inverse-polylogarithmic rejection to a requested layer count.
* `Cslib.PCP.wrappedDeBruijnCNFVerifier_correct` gives both probability bounds for CNFs whose
  clauses are supported on successor triples.
* `Cslib.PCP.isOraclePPTOn_wrappedDeBruijnCompiledAffineVerifier_selectedClock` certifies strict
  oracle time from a unary layer request and a polynomial bound on the requested vertex count.
* `Cslib.PCP.isCostBounded_wrappedDeBruijnCompiledAffineVerifier` bounds the shared tape and
  the external word queries.
* `Cslib.PCP.isCostBounded_wrappedDeBruijnCompiledAffineVerifier_selectedClock` bounds the tape
  logarithmically in the requested vertex count and alphabet size.
* `Cslib.PCP.length_wrappedDeBruijnCompiledAffineInput_modulusTail_le_selectedClock` bounds
  the field rank using the logarithm of the padded consistency threshold.
-/

public section

namespace Cslib.PCP

open BinaryField Polynomial Probability
open scoped ENNReal

/-- The wrapped coloring verifier uses one Reed–Solomon tape at the selected modulus width
and at most 277 external word queries, including all four subchecks and the comparisons.
The query bound holds for arbitrary replies. -/
theorem isCostBounded_wrappedDeBruijnCompiledAffineVerifier {A : Type}
    (clockTail : A → List Bool) (k order : A → ℕ) (alphabet : A → List (List Bool))
    (accepts : A → ℕ → List Bool → (Fin 3 → ℕ) → Bool) (a : A)
    (labelingWidth quotientWidth : ℕ) (coinCost : ℕ → ℕ) (queryCost : ℕ) :
    let prepare x := wrappedDeBruijnCompiledAffineInput (clockTail x) (k x) (order x)
      (alphabet x) (accepts x) labelingWidth quotientWidth
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (binaryAffineCanonicalPairedReedSolomonRandomCheck prepare (fun x => (alphabet x).length) a)
      (reedSolomonTapeBudget (prepare a).modulusTail.length * coinCost 1 + 277 * queryCost) := by
  intro prepare
  have hslots : (prepare a).slots.length = 18 := by
    dsimp only [prepare]
    rw [wrappedDeBruijnCompiledAffineInput_eq_affineInput, wrappedDeBruijnAffineInput,
      List.length_ofFn]
  simpa only [hslots, Nat.reduceAdd] using
    isCostBounded_binaryAffineCanonicalPairedReedSolomonRandomCheck
      prepare (fun x => (alphabet x).length) a coinCost queryCost

private theorem packedSize_selectedClock_le (layers k : ℕ) :
    2 ^ ((wrappedDeBruijnClockTail layers).length + k + 2) ≤
      (2 ^ (k + 1) * max layers 2) * 4 := by
  let width := (wrappedDeBruijnClockTail layers).length
  obtain ⟨_, _, g, _, hfull, _, _, hlt, _⟩ := wrappedDeBruijnClockTail_spec layers
  have hpad : 2 ^ width ≤ 2 * max layers 2 := by
    rw [show 2 ^ width = orderOf g + 1 from hfull.symm]
    exact hlt.le
  calc
    _ = 2 ^ width * (2 ^ (k + 1) * 2) := by
      rw [← pow_succ, ← pow_add]
      congr 1
    _ ≤ (2 * max layers 2) * (2 ^ (k + 1) * 2) := Nat.mul_le_mul_right _ hpad
    _ = _ := by ring

/-- Bound the selected verifier field's rank by the binary logarithm of the padded consistency
threshold plus one. The factor four covers clock padding and the two tagged vertex copies. -/
theorem length_wrappedDeBruijnCompiledAffineInput_modulusTail_le_selectedClock
    (layers k : ℕ) (alphabet : List (List Bool))
    (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool) (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnCompiledAffineInput (wrappedDeBruijnClockTail layers) k
      (wrappedDeBruijnClockOrder layers) alphabet accepts labelingWidth quotientWidth
    let vertices := 2 ^ (k + 1) * max layers 2
    input.modulusTail.length ≤
      Nat.log 2 (100 * (18 * alphabet.length + 1) * (vertices * 4)) + 1 := by
  let points := 2 ^ ((wrappedDeBruijnClockTail layers).length + k + 2)
  have hpoints : 1 < points := Nat.one_lt_two_pow (by omega)
  dsimp only
  simp only [wrappedDeBruijnCompiledAffineInput_eq_affineInput, wrappedDeBruijnAffineInput,
    List.length_ofFn, BitString.length_enumList]
  rw [length_wrappedDeBruijnVerifierModulusTail hpoints]
  exact Nat.succ_le_succ (Nat.log_mono_right (Nat.mul_le_mul_left _
    ((Nat.sub_le points 1).trans (packedSize_selectedClock_le layers k))))

/-- With a clock selected from the layer request, the verifier draws logarithmically many bits
in the requested vertex count times one more than the alphabet size. The vertex count uses a
minimum of two layers, and the external word-query bound is 277. -/
theorem isCostBounded_wrappedDeBruijnCompiledAffineVerifier_selectedClock {A : Type}
    (layers k : A → ℕ) (alphabet : A → List (List Bool))
    (accepts : A → ℕ → List Bool → (Fin 3 → ℕ) → Bool) (a : A)
    (labelingWidth quotientWidth : ℕ) (coinCost : ℕ → ℕ) (queryCost : ℕ) :
    let prepare x := wrappedDeBruijnCompiledAffineInput (wrappedDeBruijnClockTail (layers x))
      (k x) (wrappedDeBruijnClockOrder (layers x)) (alphabet x) (accepts x)
      labelingWidth quotientWidth
    let vertices := 2 ^ (k a + 1) * max (layers a) 2
    let thresholdBound := 100 * (18 * (alphabet a).length + 1) * (vertices * 4)
    OracleComp.IsCostBounded (Sum.elim coinCost (fun _ => queryCost))
      (binaryAffineCanonicalPairedReedSolomonRandomCheck prepare (fun x => (alphabet x).length) a)
      (5 * (Nat.log 2 thresholdBound + 1) * coinCost 1 + 277 * queryCost) := by
  intro prepare vertices thresholdBound
  refine (isCostBounded_wrappedDeBruijnCompiledAffineVerifier (wrappedDeBruijnClockTail ∘ layers)
    k (wrappedDeBruijnClockOrder ∘ layers) alphabet accepts a labelingWidth quotientWidth
    coinCost queryCost).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) _)
  let rank := (prepare a).modulusTail.length
  change reedSolomonTapeBudget rank ≤ 5 * (Nat.log 2 thresholdBound + 1)
  have hclog := (Nat.clog_le_self 2 (rank - 5)).trans (Nat.sub_le rank 5)
  have hrank : rank ≤ Nat.log 2 thresholdBound + 1 :=
    length_wrappedDeBruijnCompiledAffineInput_modulusTail_le_selectedClock
      (layers a) (k a) (alphabet a) (accepts a) labelingWidth quotientWidth
  unfold reedSolomonTapeBudget
  omega

open Turing.MultiTapeTM ComputableInPolyTime in
/-- The compiled wrapped coloring verifier is strict oracle PPT when the instance parameters
and local predicate are polynomial-time and the explicit root domain is polynomially bounded.
The payload length, clock order, and the predicate's layer and color indices are unary. -/
theorem isOraclePPTOn_wrappedDeBruijnCompiledAffineVerifier {A : Type}
    {enc : A ↪ List Bool} {clockTail : A → List Bool} {k order : A → ℕ}
    {alphabet : A → List (List Bool)} {accepts : A → ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    {labelingWidth quotientWidth : ℕ}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (horder : ComputableInPolyTime order enc encUnary)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hbudget : PolyBounded (fun x => (enc x).length)
      fun x => 2 ^ ((clockTail x).length + k x + 2))
    (haccepts : ComputableInPolyTime
      (fun (((a, layer), payload), colors) => accepts a layer payload colors)
      (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)) encBool) :
    IsOraclePPTOn enc encBool (binaryAffineCanonicalPairedReedSolomonRandomCheck
      (fun x => wrappedDeBruijnCompiledAffineInput (clockTail x) (k x) (order x)
        (alphabet x) (accepts x) labelingWidth quotientWidth)
      (fun x => (alphabet x).length)) :=
  isOraclePPTOn_binaryAffineCanonicalPairedReedSolomonRandomCheck
    (computableInPolyTime_wrappedDeBruijnCompiledAffineInput hclock hk horder halphabet
      (const labelingWidth) (const quotientWidth) hbudget haccepts)
    (length_list_binary' halphabet)

open Turing.MultiTapeTM ComputableInPolyTime in
/-- With the primitive clock selected from a unary layer request, strict oracle time follows
from a polynomial bound on the requested vertex count with at least two layers. Padding to
a full clock and adding the translated vertices increase that count by at most a factor
of four. -/
theorem isOraclePPTOn_wrappedDeBruijnCompiledAffineVerifier_selectedClock {A : Type}
    {enc : A ↪ List Bool} {layers k : A → ℕ}
    {alphabet : A → List (List Bool)} {accepts : A → ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    {labelingWidth quotientWidth : ℕ}
    (hlayers : ComputableInPolyTime layers enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hsize : PolyBounded (fun x => (enc x).length)
      fun x => 2 ^ (k x + 1) * max (layers x) 2)
    (haccepts : ComputableInPolyTime
      (fun (((a, layer), payload), colors) => accepts a layer payload colors)
      (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)) encBool) :
    IsOraclePPTOn enc encBool (binaryAffineCanonicalPairedReedSolomonRandomCheck
      (fun x => wrappedDeBruijnCompiledAffineInput (wrappedDeBruijnClockTail (layers x)) (k x)
        (wrappedDeBruijnClockOrder (layers x)) (alphabet x) (accepts x) labelingWidth quotientWidth)
      (fun x => (alphabet x).length)) := by
  refine isOraclePPTOn_wrappedDeBruijnCompiledAffineVerifier
    (computableInPolyTime_wrappedDeBruijnClockTail.comp hlayers) hk
    (computableInPolyTime_wrappedDeBruijnClockOrder.comp hlayers) halphabet ?_ haccepts
  growth_poly [fun x => packedSize_selectedClock_le (layers x) (k x)]

private theorem eval_rootWords_iff_affineConstraintEval (p : BinaryAffineVerifierInput)
    [Fact (Irreducible (polyOfBits (p.modulusTail ++ [true])))] :
    let q := polyOfBits (p.modulusTail ++ [true])
    ∀ (constraint : MvPolynomial (Fin (p.slots.length + 1)) (AdjoinRoot q)),
      polynomialOfTerms (modulusBasis p.modulusTail) p.terms =
        MvPolynomial.rename Fin.val constraint →
      ∀ f : AdjoinRoot q → AdjoinRoot q,
        let scale (i : Fin p.slots.length) := AdjoinRoot.mk q (polyOfBits p.slots[i.val].scale)
        let offset (i : Fin p.slots.length) := AdjoinRoot.mk q (polyOfBits p.slots[i.val].offset)
        (∀ word ∈ p.roots,
          let labels := p.slots.map fun slot =>
            f (AdjoinRoot.mk q (polyOfBits (slot.address p.modulusTail word)))
          MvPolynomial.eval
            (fun j => (labels ++ [AdjoinRoot.mk q (polyOfBits word)]).getD j 0)
            (polynomialOfTerms (modulusBasis p.modulusTail) p.terms) = 0) ↔
          ∀ x ∈ (p.roots.map (AdjoinRoot.mk q ∘ polyOfBits)).toFinset,
            affineConstraintEval constraint scale offset f x = 0 := by
  intro q constraint hrename f scale offset
  have heval (word : List Bool) :
      let point := AdjoinRoot.mk (polyOfBits (p.modulusTail ++ [true])) (polyOfBits word)
      let labels := p.slots.map fun slot =>
        f (AdjoinRoot.mk _ (polyOfBits (slot.address p.modulusTail word)))
      MvPolynomial.eval (fun j => (labels ++ [point]).getD j 0)
        (polynomialOfTerms (modulusBasis p.modulusTail) p.terms) =
        affineConstraintEval constraint scale offset f point := by
    intro point labels
    rw [hrename]
    apply eval_rename_affineConstraint_eq constraint scale offset f point labels (List.length_map _)
    intro j
    have hj : j.val < labels.length := by simpa only [labels, List.length_map] using j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    simp only [labels, List.getElem_map, point, scale, offset]
    exact congrArg f (AffineLabelSlot.mk_polyOfBits_address _ _ _)
  simp only [List.mem_toFinset, List.forall_mem_map, Function.comp_apply]
  exact forall₂_congr fun word _ => Iff.of_eq (congrArg (· = 0) (heval word))

/-- A satisfiable wrapped coloring has a fixed oracle that the compiled paired affine
verifier accepts with probability one. If the coloring instance is unsatisfiable, every
oracle is rejected with the paired Reed–Solomon lower bound. This uses the supplied
full-order clock, the decoded distinct alphabet, and the eighteen affine slots of the
compiler. Full order makes the two tagged vertex copies fill the packed root domain,
so completeness uses the coloring interpolation on the vertex set. The preparation and
answer degree need only match the compiled instance at the supplied argument. -/
theorem wrappedDeBruijnCompiledAffineVerifier_correct {α : Type} {clockTail : List Bool}
    (prepare : α → BinaryAffineVerifierInput) (answerDegree : α → ℕ) (a : α)
    (g : (AdjoinRoot (polyOfBits (clockTail ++ [true])))ˣ)
    (hg : (g : AdjoinRoot (polyOfBits (clockTail ++ [true]))) =
      AdjoinRoot.root (polyOfBits (clockTail ++ [true])))
    (horder : orderOf g + 1 = 2 ^ clockTail.length) {k : ℕ}
    (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    {labelingWidth quotientWidth : ℕ}
    (hprepare : prepare a = wrappedDeBruijnCompiledAffineInput clockTail k (orderOf g)
      alphabet accepts labelingWidth quotientWidth) (hdegree : answerDegree a = alphabet.length) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k (orderOf g) alphabet accepts
      labelingWidth quotientWidth
    let q := polyOfBits (input.modulusTail ++ [true])
    let symbol : Fin alphabet.length → AdjoinRoot q := fun j =>
      fieldOfBits (modulusBasis input.modulusTail) (alphabet.getD j [])
    let I : WrappedDeBruijnColoringInstance (Fin alphabet.length) :=
      ⟨k, orderOf g, fun v colors =>
        accepts v.layer.val (List.ofFn fun j => BitString.bitEquiv (v.word j))
          (fun j => (colors j).val) = true⟩
    let verifier := binaryAffineCanonicalPairedReedSolomonRandomCheck prepare answerDegree a
    let Reply := AffineProximityWordOp Bool Bool × List Bool → List Bool
    let bound := (1 : ℝ≥0∞) / (((200 + 10 * input.slots.length : ℕ) : ℝ≥0∞) *
      (880 : ℝ≥0∞) ^ Nat.clog 2 (input.modulusTail.length - 5))
    Function.Injective symbol →
      (I.Satisfiable → ∃ reply : Reply,
        ProbComp.eval (verifier.run (fun x => pure (reply x))) = PMF.pure true) ∧
      (¬ I.Satisfiable → ∀ reply : Reply,
        bound ≤ (ProbComp.eval (verifier.run (fun x => pure (reply x)))) false) := by
  classical
  intro input q symbol I verifier Reply bound hdistinct
  let _ : Fact (Irreducible (polyOfBits (clockTail ++ [true]))) := ⟨by
    have : Finite (AdjoinRoot (polyOfBits (clockTail ++ [true]))) :=
      Nat.finite_of_card_ne_zero (by
        rw [natCard_adjoinRoot_append_true]
        positivity)
    apply irreducible_of_orderOf_root
    · rw [natDegree_polyOfBits_append_true, ← Nat.pow_lt_pow_iff_right (by decide : 1 < 2),
        pow_zero, ← horder]
      exact Nat.succ_lt_succ (orderOf_pos g)
    · rw [← hg, orderOf_units, ZMod.card, natDegree_polyOfBits_append_true]
      omega⟩
  let _ : Fact (Irreducible q) := ⟨irreducible_wrappedDeBruijnCompiledAffineInput
    clockTail k (orderOf g) alphabet accepts labelingWidth quotientWidth⟩
  let base := wrappedDeBruijnAffineInput clockTail k alphabet.length [] labelingWidth quotientWidth
  let terms := wrappedDeBruijnConstraintTerms clockTail base.modulusTail (orderOf g) alphabet
    base.roots accepts
  have hinput : input = wrappedDeBruijnAffineInput clockTail k alphabet.length terms
      labelingWidth quotientWidth :=
    wrappedDeBruijnCompiledAffineInput_eq_affineInput clockTail k (orderOf g) alphabet accepts
      labelingWidth quotientWidth
  have hslots : input.slots = List.ofFn (wrappedDeBruijnAffineSlot clockTail k) := by
    rw [hinput, wrappedDeBruijnAffineInput]
  have hnodup : (input.roots.map (AdjoinRoot.mk q ∘ polyOfBits)).Nodup :=
    (congrArg (fun p : BinaryAffineVerifierInput =>
      (p.roots.map (AdjoinRoot.mk (polyOfBits (p.modulusTail ++ [true])) ∘ polyOfBits)).Nodup)
      hinput).mpr
      (wrappedDeBruijnAffineInput_domain clockTail (k := k) alphabet.length
        terms labelingWidth quotientWidth g horder).2.2.1
  let H := (input.roots.map (AdjoinRoot.mk q ∘ polyOfBits)).toFinset
  have hcard : H.card = input.roots.length :=
    (List.toFinset_card_of_nodup hnodup).trans (List.length_map _)
  have hcount : input.roots.length = 2 ^ (clockTail.length + k + 2) := by
    rw [hinput, wrappedDeBruijnAffineInput, BitString.length_enumList]
  have hnonempty : H.Nonempty := by
    rw [← Finset.card_pos, hcard, hcount]
    positivity
  have hfield := wrappedDeBruijnAffineInput_verifierField clockTail k alphabet.length terms
    labelingWidth quotientWidth
  dsimp only at hfield
  rw [← hinput] at hfield
  obtain ⟨hwidth, hmod, hfield, hlabel, hquotient⟩ := hfield
  obtain ⟨constraint, hrename, hlast, hanswer⟩ :=
    exists_wrappedDeBruijnCompiledAffineInput_constraint clockTail k (orderOf g) alphabet
      accepts labelingWidth quotientWidth
  have hclockSize : Fintype.card (WrappedDeBruijnVertex k (orderOf g)) ≤ H.card := by
    rw [hcard, hcount, WrappedDeBruijnVertex.card, horder, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hscale (i : Fin input.slots.length) :
      AdjoinRoot.mk q (polyOfBits input.slots[i.val].scale) ≠ 0 := by
    simp only [hslots, List.getElem_ofFn]
    exact mk_polyOfBits_wrappedDeBruijnAffineSlot_scale_ne_zero clockTail input.modulusTail k
      _ (by omega)
  have hstrong := eval_wrappedDeBruijnCompiledAffineInput_roots_eq_zero_iff g hg horder
    alphabet accepts labelingWidth quotientWidth hdistinct
  have hpolynomial := exists_wrappedDeBruijnCompiledAffineInput_polynomial_iff g hg horder
    alphabet accepts labelingWidth quotientWidth hdistinct
  rw [← hcard] at hlast
  have hverifier : verifier = binaryAffineCanonicalPairedReedSolomonRandomCheck
      (fun _ : Unit => input) (fun _ => alphabet.length) () :=
    binaryAffineCanonicalPairedReedSolomonRandomCheck_congr hprepare hdegree
  rw [hverifier]
  constructor
  · intro hs
    obtain ⟨p, hp, hzero⟩ := hpolynomial.mpr hs
    exact binaryAffineCanonicalPairedReedSolomonRandomCheck_complete
      (fun _ : Unit => input) (fun _ => alphabet.length) () hmod constraint hrename hnodup p
      hnonempty (natDegree_le_pred_of_degree_lt (hp.trans_le (by exact_mod_cast hclockSize)))
      hlast hanswer (hcard.symm ▸ hlabel) (hcard.symm ▸ hquotient)
      ((eval_rootWords_iff_affineConstraintEval input constraint hrename p.eval).mp hzero)
  · intro hs reply
    refine binaryAffineCanonicalPairedReedSolomonRandomCheck_rejection_ge
      (fun _ : Unit => input) (fun _ => alphabet.length) () (by omega) hmod constraint hrename
      hnodup reply hscale hlast hanswer (hcard.symm ▸ hfield) ?_
    intro p _
    by_contra! hzero
    obtain ⟨color, hcolor⟩ := (hstrong p.eval).mp
      ((eval_rootWords_iff_affineConstraintEval input constraint hrename p.eval).mpr hzero)
    exact hs ⟨color, fun v => (hcolor v).2⟩

/-- The inverse-polylogarithmic bound in the compiled instance's consistency threshold
is at most the paired verifier's rejection bound. The threshold uses the eighteen slots,
the alphabet length, and the number of packed roots. -/
theorem wrappedDeBruijnCompiledAffineInput_rejectionBound_le (clockTail : List Bool)
    (k order : ℕ) (alphabet : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (labelingWidth quotientWidth : ℕ) :
    let input := wrappedDeBruijnCompiledAffineInput clockTail k order alphabet accepts
      labelingWidth quotientWidth
    let threshold := 100 * (18 * alphabet.length + 1) * (2 ^ (clockTail.length + k + 2) - 1)
    (1 : ℝ≥0∞) / (380 * (2 * ((Nat.log 2 threshold + 2 : ℕ) : ℝ≥0∞)) ^ 10) ≤
      1 / (((200 + 10 * input.slots.length : ℕ) : ℝ≥0∞) *
        (880 : ℝ≥0∞) ^ Nat.clog 2 (input.modulusTail.length - 5)) := by
  dsimp only
  simp only [wrappedDeBruijnCompiledAffineInput_eq_affineInput, wrappedDeBruijnAffineInput,
    List.length_ofFn, BitString.length_enumList]
  let points := 2 ^ (clockTail.length + k + 2)
  have hpoints : 1 < points := Nat.one_lt_two_pow (by omega)
  have hwidth := length_wrappedDeBruijnVerifierModulusTail (queries := 18)
    (degree := alphabet.length) hpoints
  apply ENNReal.div_le_div_left
  have hfactor := reedSolomonEncoded_rejectionFactor_le
    (wrappedDeBruijnVerifierModulusTail 18 alphabet.length points).length
  rw [hwidth] at hfactor
  rw [show ((200 + 10 * 18 : ℕ) : ℝ≥0∞) = 380 by norm_num, hwidth]
  exact mul_le_mul_right hfactor (380 : ℝ≥0∞)

/-- For the clock selected from a layer request, a satisfiable wrapped coloring has a fixed reply
function under which the verifier accepts with probability one. For an unsatisfiable coloring,
the verifier rejects every fixed reply function with at least the stated inverse-polylogarithmic
probability. Decoded alphabet symbols must be distinct so that field labels determine colors.
The bound uses the padded vertex count, including the translated copies, and the alphabet size. -/
theorem wrappedDeBruijnCompiledAffineVerifier_selectedClock_correct {A : Type}
    (layers k : A → ℕ) (alphabet : A → List (List Bool))
    (accepts : A → ℕ → List Bool → (Fin 3 → ℕ) → Bool) (a : A)
    (labelingWidth quotientWidth : ℕ) :
    let prepare x := wrappedDeBruijnCompiledAffineInput (wrappedDeBruijnClockTail (layers x))
      (k x) (wrappedDeBruijnClockOrder (layers x)) (alphabet x) (accepts x)
      labelingWidth quotientWidth
    let input := prepare a
    let q := polyOfBits (input.modulusTail ++ [true])
    let symbol : Fin (alphabet a).length → AdjoinRoot q := fun j =>
      fieldOfBits (modulusBasis input.modulusTail) ((alphabet a).getD j [])
    let coloring : WrappedDeBruijnColoringInstance (Fin (alphabet a).length) :=
      ⟨k a, wrappedDeBruijnClockOrder (layers a), fun v colors =>
        accepts a v.layer.val (List.ofFn fun j => BitString.bitEquiv (v.word j))
          (fun j => (colors j).val) = true⟩
    let verifier := binaryAffineCanonicalPairedReedSolomonRandomCheck prepare
      (fun x => (alphabet x).length) a
    let Reply := AffineProximityWordOp Bool Bool × List Bool → List Bool
    let points := 2 ^ (Nat.clog 2 (max (layers a) 2) + k a + 2)
    let threshold := 100 * (18 * (alphabet a).length + 1) * (points - 1)
    Function.Injective symbol →
      (coloring.Satisfiable → ∃ reply : Reply,
        ProbComp.eval (verifier.run (fun x => pure (reply x))) = PMF.pure true) ∧
      (¬ coloring.Satisfiable → ∀ reply : Reply,
        (1 : ℝ≥0∞) / (380 * (2 * ((Nat.log 2 threshold + 2 : ℕ) : ℝ≥0∞)) ^ 10) ≤
          (ProbComp.eval (verifier.run (fun x => pure (reply x)))) false) := by
  intro prepare input q symbol coloring verifier Reply points threshold hdistinct
  obtain ⟨hlen, _, g, hg, hfull, horder, _, _⟩ := wrappedDeBruijnClockTail_spec (layers a)
  have hprepare : prepare a = wrappedDeBruijnCompiledAffineInput
      (wrappedDeBruijnClockTail (layers a)) (k a) (orderOf g) (alphabet a) (accepts a)
      labelingWidth quotientWidth := by
    simp only [prepare, horder]
  have hc := wrappedDeBruijnCompiledAffineVerifier_correct prepare (fun x => (alphabet x).length)
    a g hg hfull (alphabet a) (accepts a) hprepare rfl
  rw [horder] at hc
  obtain ⟨hcomplete, hreject⟩ := hc hdistinct
  refine ⟨hcomplete, fun hbad reply => ?_⟩
  have hbound := wrappedDeBruijnCompiledAffineInput_rejectionBound_le
    (wrappedDeBruijnClockTail (layers a)) (k a) (wrappedDeBruijnClockOrder (layers a))
    (alphabet a) (accepts a) labelingWidth quotientWidth
  dsimp only at hbound
  rw [hlen] at hbound
  exact hbound.trans (hreject hbad reply)

/-- For CNFs supported on successor triples of the selected wrapped graph, the encoded
callback gives perfect completeness and inverse-polylogarithmic rejection. The two Boolean
symbols decode to distinct field elements. The supplied clauses lie on the padded graph. -/
theorem wrappedDeBruijnCNFVerifier_correct {A : Type} (layers k : A → ℕ)
    (clauses : (x : A) → List (WrappedDeBruijnClause (k x) (wrappedDeBruijnClockOrder (layers x))))
    (a : A) (labelingWidth quotientWidth : ℕ) :
    let prepare x := wrappedDeBruijnCompiledAffineInput (wrappedDeBruijnClockTail (layers x)) (k x)
      (wrappedDeBruijnClockOrder (layers x)) [[false], [true]]
      (wrappedDeBruijnEncodedCNFAccepts ((clauses x).map wrappedDeBruijnEncodedClauseOf) (k x)
        (wrappedDeBruijnClockOrder (layers x))) labelingWidth quotientWidth
    let verifier := binaryAffineCanonicalPairedReedSolomonRandomCheck prepare (fun _ => 2) a
    let Reply := AffineProximityWordOp Bool Bool × List Bool → List Bool
    let points := 2 ^ (Nat.clog 2 (max (layers a) 2) + k a + 2)
    let threshold := 3700 * (points - 1)
    ((wrappedDeBruijnCNFOfClauses (clauses a)).Satisfiable → ∃ reply : Reply,
      ProbComp.eval (verifier.run (fun x => pure (reply x))) = PMF.pure true) ∧
    (¬ (wrappedDeBruijnCNFOfClauses (clauses a)).Satisfiable → ∀ reply : Reply,
      (1 : ℝ≥0∞) / (380 * (2 * ((Nat.log 2 threshold + 2 : ℕ) : ℝ≥0∞)) ^ 10) ≤
        (ProbComp.eval (verifier.run (fun x => pure (reply x)))) false) := by
  intro prepare verifier Reply points threshold
  let accepts x := wrappedDeBruijnEncodedCNFAccepts
    ((clauses x).map wrappedDeBruijnEncodedClauseOf) (k x) (wrappedDeBruijnClockOrder (layers x))
  let tail := (prepare a).modulusTail
  let _ : Fact (Irreducible (polyOfBits (tail ++ [true]))) :=
    ⟨irreducible_wrappedDeBruijnCompiledAffineInput (wrappedDeBruijnClockTail (layers a)) (k a)
      (wrappedDeBruijnClockOrder (layers a)) [[false], [true]] (accepts a)
      labelingWidth quotientWidth⟩
  have h := wrappedDeBruijnCompiledAffineVerifier_selectedClock_correct layers k
    (fun _ => [[false], [true]]) accepts a labelingWidth quotientWidth
    (injective_wrappedDeBruijnCNFAlphabet (modulusTail := tail))
  have hsat :
      (⟨k a, wrappedDeBruijnClockOrder (layers a), fun v (colors : Fin 3 → Fin 2) =>
        accepts a v.layer.val (List.ofFn fun j => BitString.bitEquiv (v.word j))
          (fun j => (colors j).val) = true⟩ : WrappedDeBruijnColoringInstance (Fin 2)).Satisfiable ↔
        (wrappedDeBruijnCNFOfClauses (clauses a)).Satisfiable := by
    simp only [accepts, wrappedDeBruijnEncodedCNFAccepts_ofClause,
      satisfiable_wrappedDeBruijnCNFAccepts_iff]
  exact ⟨fun hgood => h.1 (hsat.mpr hgood), fun hbad => h.2 (mt hsat.mp hbad)⟩

end Cslib.PCP
