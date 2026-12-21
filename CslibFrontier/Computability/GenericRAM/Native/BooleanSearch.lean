/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.GenericRAM.Native.BooleanFold
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Bool
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Streaming first-match search on Boolean words

The width is a runtime unary natural. The test receives the retained context and one Boolean
word, and the search retains at most one matching word. The implementation uses `BooleanFold`;
the list of all words occurs only in the correctness specification.

This supplies the unrestricted representative scan of [OpenAI2026ETH], Lemma 3.2, printed p. 23.
In that application the test checks measurements, without the fixed-bit restriction used in the
second scan. This module does not implement that second scan or the counting algorithm.

## Main definitions

* `Cslib.GenericRAM.BooleanSearch.run`: first matching word, or `none`.
* `Cslib.GenericRAM.BooleanSearch.runPrefix`: the complete state after a prefix of the traversal.
* `Cslib.GenericRAM.BooleanSearch.certificate`: native search from a supplied native test.

## Main results

* `Cslib.GenericRAM.BooleanSearch.run_eq_find?`: equality with the existing enumeration's search.
* `Cslib.GenericRAM.BooleanSearch.run_eq_none_iff`,
  `Cslib.GenericRAM.BooleanSearch.run_some`: completeness and soundness.
* `Cslib.GenericRAM.BooleanSearch.length_prefix_le`: complete live-state bound at every prefix.
* `Cslib.GenericRAM.BooleanSearch.exists_computableInO`: traversal-proportional time and
  polynomial workspace when the test has polynomial resource bounds.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Lemma 3.2, pp. 22–23.
-/

public section

namespace Cslib.GenericRAM.BooleanSearch

open Turing.MultiTapeTM Cslib.BitString

variable {C : Type}

/-- An optional Boolean word: `none` is empty; `some` has a leading `true` followed by the
list encoding, which frames each bit. -/
abbrev encResult : Option (List Bool) ↪ List Bool := encSilentOption (encList encBool)

/-- A context paired with a Boolean word: the context is framed, followed by the list encoding,
which frames each bit. -/
abbrev encTestInput (encC : C ↪ List Bool) : C × List Bool ↪ List Bool :=
  encProd encC (encList encBool)

/-- Retain the context and the first match, using the existing list-search step. -/
@[expose] def step (test : C × List Bool → Bool)
    (p : BooleanFold.CallbackInput (C × Option (List Bool))) : C × Option (List Bool) :=
  (p.acc.1,
    if p.acc.2.isSome then p.acc.2 else if test (p.acc.1, p.word) then some p.word else none)

/-- Prefix state: binary index, unary width, context and at most one matching word. -/
@[expose] def runPrefix (test : C × List Bool → Bool) (p : C × ℕ) (j : ℕ) :
    ℕ × BooleanFold.StreamAcc (C × Option (List Bool)) :=
  BooleanFold.runPrefix (step test) p.2 j (p.1, none)

/-- Stream all words of the runtime width and return the first match in enumeration order.
After finding a match the traversal retains it and makes no further calls to the test. -/
@[expose] def run (test : C × List Bool → Bool) (p : C × ℕ) : Option (List Bool) :=
  (runPrefix test p (2 ^ p.2)).2.acc.2

private theorem foldl_step (test : C × List Bool → Bool) (ctx : C)
    (words : List (List Bool)) (acc : Option (List Bool)) :
    words.foldl
        (fun (s : C × Option (List Bool)) w =>
          (s.1, if s.2.isSome then s.2 else if test (s.1, w) then some w else none))
        (ctx, acc) =
      (ctx, acc.or (words.find? fun w => test (ctx, w))) := by
  induction words generalizing acc with
  | nil => simp
  | cons w words ih =>
    rw [List.foldl_cons, ih]
    cases acc with
    | some v => simp
    | none => cases h : test (ctx, w) <;> simp [h]

/-- Every prefix retains the original context and the first match among the visited words.
The list on the right is specification-only, not a stored traversal history. -/
theorem prefix_accumulator (test : C × List Bool → Bool) (p : C × ℕ) (j : ℕ) :
    (runPrefix test p j).2.acc =
      (p.1, ((List.range j).map (lowBits p.2)).find? fun w => test (p.1, w)) := by
  rw [runPrefix, BooleanFold.prefix_accumulator,
    ← List.foldl_map (f := lowBits p.2) (g := fun s w => step test ⟨⟨p.2, w⟩, s⟩)]
  simpa only [step, Option.none_or] using
    foldl_step test p.1 ((List.range j).map (lowBits p.2)) none

/-- The streaming result has exactly the first-match semantics of the existing enumeration. -/
theorem run_eq_find? (test : C × List Bool → Bool) (p : C × ℕ) :
    run test p = (enumList p.2).find? fun w => test (p.1, w) := by
  rw [run, prefix_accumulator, BooleanFold.decoded_range_eq_enumList]

/-- A returned word passes the test and every earlier word in enumeration order fails it. -/
theorem run_eq_some_iff (test : C × List Bool → Bool) (p : C × ℕ) (word : List Bool) :
    run test p = some word ↔ test (p.1, word) = true ∧
      ∃ before after, enumList p.2 = before ++ word :: after ∧
        ∀ w ∈ before, test (p.1, w) = false := by
  rw [run_eq_find?, List.find?_eq_some_iff_append]
  simp

/-- A match retained at any prefix has the requested width and passes the test. -/
theorem prefix_some (test : C × List Bool → Bool) (p : C × ℕ) (j : ℕ)
    {word : List Bool} (h : (runPrefix test p j).2.acc.2 = some word) :
    word.length = p.2 ∧ test (p.1, word) = true := by
  rw [prefix_accumulator] at h
  have hm := List.mem_of_find?_eq_some h
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hm
  refine ⟨?_, List.find?_some (p := fun w => test (p.1, w)) h⟩
  rw [← hi, length_lowBits]

/-- Every returned word has the requested width and passes the test. -/
theorem run_some (test : C × List Bool → Bool) (p : C × ℕ)
    {word : List Bool} (h : run test p = some word) :
    word.length = p.2 ∧ test (p.1, word) = true :=
  prefix_some test p _ h

/-- Failure means that no word of the requested width passes the test. -/
theorem run_eq_none_iff (test : C × List Bool → Bool) (p : C × ℕ) :
    run test p = none ↔ ∀ word : List Bool, word.length = p.2 → test (p.1, word) = false := by
  rw [run_eq_find?, List.find?_eq_none]
  simp only [mem_enumList, Bool.not_eq_true]

/-- A word satisfying the test exists exactly when the streaming search returns a word. -/
theorem run_ne_none_iff (test : C × List Bool → Bool) (p : C × ℕ) :
    run test p ≠ none ↔ ∃ word : List Bool, word.length = p.2 ∧ test (p.1, word) = true := by
  rw [ne_eq, run_eq_none_iff]
  simp only [not_forall, exists_prop, Bool.not_eq_false]

variable {encC : C ↪ List Bool}

/-- A prefix stores at most one width-sized result, including the option tag and list framing. -/
theorem length_prefix_result_le (test : C × List Bool → Bool) (p : C × ℕ) (j : ℕ) :
    (encResult (runPrefix test p j).2.acc.2).length ≤ 3 * p.2 + 1 := by
  cases h : (runPrefix test p j).2.acc.2 with
  | none => simp
  | some word =>
    have hw := (prefix_some test p j h).1
    enc_len [length_encList_encBool, hw]

/-- The complete captured accumulator has polynomial size at every prefix, independently of
the number of visited assignments. -/
theorem length_prefix_accumulator_le (test : C × List Bool → Bool) (p : C × ℕ) (j : ℕ) :
    (encProd encC encResult (runPrefix test p j).2.acc).length ≤
      2 * (encC p.1).length + 3 * p.2 + 2 := by
  have hc : (runPrefix test p j).2.acc.1 = p.1 := by rw [prefix_accumulator]
  have := length_prefix_result_le test p j
  enc_len [hc]

/-- The full index/width/context/result state stays polynomial even at the terminal prefix. -/
theorem length_prefix_le (test : C × List Bool → Bool) (p : C × ℕ) (j : ℕ)
    (hj : j ≤ 2 ^ p.2) :
    (BooleanFold.encStreamState (encProd encC encResult) (runPrefix test p j)).length ≤
      2 * (encC p.1).length + 7 * p.2 + 6 := by
  exact (BooleanFold.length_prefix_le (step test) p.2 j _ (p.1, none) hj
    (length_prefix_accumulator_le test p j)).trans (by omega)

private abbrev encAccumulator (encC : C ↪ List Bool) :=
  encProd encC encResult

private abbrev encCallback (encC : C ↪ List Bool) :=
  BooleanFold.encCallbackInput (encAccumulator encC)

private def contextCertificate :
    NativeCertificate (fun p : BooleanFold.CallbackInput (C × Option (List Bool)) => p.acc.1)
      (encCallback encC) encC :=
  NativeCertificate.linear ((ComputableInOWithOutput.fst encC encResult).comp_linear
    (BooleanFold.encCallbackInput_acc_inO (encAccumulator encC)))

private def resultCertificate :
    NativeCertificate (fun p : BooleanFold.CallbackInput (C × Option (List Bool)) => p.acc.2)
      (encCallback encC) encResult :=
  NativeCertificate.linear ((ComputableInOWithOutput.snd encC encResult).comp_linear
    (BooleanFold.encCallbackInput_acc_inO (encAccumulator encC)))

private theorem word_polyTime :
    ComputableInPolyTime (fun p : BooleanFold.CallbackInput (C × Option (List Bool)) => p.word)
      (encCallback encC) (encList encBool) :=
  ComputableInPolyTime.bitsToList.comp
    (BooleanFold.encVisitItem_word_polyTime
      (BooleanFold.encCallbackInput_toVisitItem_polyTime (encAccumulator encC) .id'))

private noncomputable def wordCertificate :
    NativeCertificate (fun p : BooleanFold.CallbackInput (C × Option (List Bool)) => p.word)
      (encCallback encC) (encList encBool) :=
  NativeCertificate.ofPolyTime word_polyTime

/-- Certify the captured search step with an arbitrary native test. The outer branch skips the
test when a word has already been found; the decoder's bit word is converted to the agreed list
encoding before invoking the test. -/
noncomputable def stepCertificate {test : C × List Bool → Bool}
    (ct : NativeCertificate test (encTestInput encC) encBool) :
    NativeCertificate (step test)
      (BooleanFold.encCallbackInput (encProd encC encResult)) (encProd encC encResult) :=
  (contextCertificate.prod
    (NativeCertificate.branch
      (resultCertificate.post (ComputableInDegree.isSome (encList encBool)).inO_one)
      resultCertificate
      (NativeCertificate.branch (ct.comp (contextCertificate.prod wordCertificate))
        wordCertificate.some (NativeCertificate.const none)))).congr (fun _ => rfl)

/-- A polynomial native test gives a polynomial step in the complete captured input encoding.
This does not assert polynomial time for the exponential traversal. -/
theorem stepCertificate_isPolynomial {test : C × List Bool → Bool}
    (ct : NativeCertificate test (encTestInput encC) encBool)
    (hct : ct.IsPolynomial) : (stepCertificate ct).IsPolynomial :=
  NativeCertificate.prod_isPolynomial _ _ (NativeCertificate.linear_isPolynomial _)
    (NativeCertificate.branch_isPolynomial _ _ _ (NativeCertificate.linear_isPolynomial _)
      (NativeCertificate.linear_isPolynomial _)
      (NativeCertificate.branch_isPolynomial _ _ _
        (NativeCertificate.comp_isPolynomial _ _ hct
          (NativeCertificate.prod_isPolynomial _ _ (NativeCertificate.linear_isPolynomial _)
            (NativeCertificate.ofPolyTime_isPolynomial _)))
        (NativeCertificate.ofPolyTime_isPolynomial _)
        (NativeCertificate.const_isPolynomial _)))

/-- One fixed native machine searches all runtime widths and contexts. Its independently
charged time and space bounds are those of the binary streaming iterator, including count
preparation, initialization, decoding, the selected test calls and output projection. -/
noncomputable def certificate {test : C × List Bool → Bool}
    (ct : NativeCertificate test (encTestInput encC) encBool) :
    NativeCertificate (run test) (encProd encC encUnary) encResult :=
  (NativeCertificate.snd ((NativeCertificate.snd
    (BooleanFold.certificate
      (NativeCertificate.linear (ComputableInOWithOutput.snd encC encUnary))
      ((NativeCertificate.linear (ComputableInOWithOutput.fst encC encUnary)).prod
        (NativeCertificate.const none)) (stepCertificate ct))).post
    (BooleanFold.encStreamAcc_acc_inO _))).congr (fun _ => rfl)

private theorem stepCertificate_bounds {test : C × List Bool → Bool}
    (ct : NativeCertificate test (encTestInput encC) encBool)
    (q : BooleanFold.CallbackInput (C × Option (List Bool))) :
    (stepCertificate ct).time q ≤ 4 * (encCallback encC q).length +
        2 * (wordCertificate (encC := encC)).time q + ct.time (q.acc.1, q.word) ∧
      (stepCertificate ct).space q ≤ 4 * (encCallback encC q).length +
        2 * (wordCertificate (encC := encC)).space q + ct.space (q.acc.1, q.word) := by
  dsimp only [stepCertificate, contextCertificate, resultCertificate,
    NativeCertificate.congr, NativeCertificate.prod, NativeCertificate.branch,
    NativeCertificate.post, NativeCertificate.linear, NativeCertificate.comp,
    NativeCertificate.some, NativeCertificate.const]
  split_ifs <;> omega

/-- Search with independent bounds on the reachable visits. The bounds `R` and `Q` need not be
polynomial; the traversal count multiplies time only. All fixed preparation and state costs are
included in the polynomial overhead. -/
theorem exists_computableInO_of_visit_bounds {test : C × List Bool → Bool}
    (ct : NativeCertificate test (encTestInput encC) encBool)
    {R Q : C × ℕ → ℕ}
    (hR : ∀ p j, j ≤ 2 ^ p.2 →
      (BooleanFold.visitCertificate (stepCertificate ct)).time (runPrefix test p j) ≤ R p)
    (hQ : ∀ p j, j ≤ 2 ^ p.2 →
      (BooleanFold.visitCertificate (stepCertificate ct)).space (runPrefix test p j) ≤ Q p) :
    ∃ overhead : C × ℕ → ℕ,
      PolyBounded (fun p => (encProd encC encUnary p).length) overhead ∧
      ComputableInOWithOutput (run test) (encProd encC encUnary) encResult
        (fun p => (2 ^ p.2 + 1) * (overhead p + R p)) (fun p => overhead p + Q p) := by
  obtain ⟨overhead, hov, hrun⟩ := BooleanFold.exists_computableInO_of_visit_bounds
    (NativeCertificate.linear (ComputableInOWithOutput.snd encC encUnary))
    ((NativeCertificate.linear (ComputableInOWithOutput.fst encC encUnary)).prod
      (NativeCertificate.const (em := encResult) none))
    (stepCertificate ct) (NativeCertificate.linear_isPolynomial _)
    (NativeCertificate.prod_isPolynomial _ _ (NativeCertificate.linear_isPolynomial _)
      (NativeCertificate.const_isPolynomial _))
    (B := fun p => 3 * (encProd encC encUnary p).length + 2) (by growth_poly) hR hQ
    (fun p j _ => (length_prefix_accumulator_le test p j).trans (by enc_len))
  exact ⟨overhead, hov, (ComputableInOWithOutput.snd encC encResult).comp_linear
    ((BooleanFold.encStreamAcc_acc_inO (encAccumulator encC)).comp_linear
      ((ComputableInOWithOutput.snd encNat
        (BooleanFold.encStreamAcc (encAccumulator encC))).comp_linear hrun))⟩

/-- Search with arbitrary, independent bounds on the original test. Only the fixed traversal
machinery is polynomial: `T` and `S` are any uniform bounds over the candidates of the runtime
width. Exponentially many visits multiply time, while their workspace is reused. -/
theorem exists_computableInO_of_bounds {test : C × List Bool → Bool}
    (ct : NativeCertificate test (encTestInput encC) encBool)
    {T S : C × ℕ → ℕ}
    (hT : ∀ p w, w.length = p.2 → ct.time (p.1, w) ≤ T p)
    (hS : ∀ p w, w.length = p.2 → ct.space (p.1, w) ≤ S p) :
    ∃ overhead : C × ℕ → ℕ,
      PolyBounded (fun p => (encProd encC encUnary p).length) overhead ∧
      ComputableInOWithOutput (run test) (encProd encC encUnary) encResult
        (fun p => (2 ^ p.2 + 1) * (overhead p + T p)) (fun p => overhead p + S p) := by
  have hw : (wordCertificate (encC := encC)).IsPolynomial :=
    NativeCertificate.ofPolyTime_isPolynomial (word_polyTime (encC := encC))
  obtain ⟨overhead, hov, hrun⟩ := BooleanFold.exists_computableInO_of_callback_bounds
    (NativeCertificate.linear (ComputableInOWithOutput.snd encC encUnary))
    ((NativeCertificate.linear (ComputableInOWithOutput.fst encC encUnary)).prod
      (NativeCertificate.const (em := encResult) none))
    (stepCertificate ct) (NativeCertificate.linear_isPolynomial _)
    (NativeCertificate.prod_isPolynomial _ _ (NativeCertificate.linear_isPolynomial _)
      (NativeCertificate.const_isPolynomial _))
    (B := fun p => 3 * (encProd encC encUnary p).length + 2)
    (glueT := fun q =>
      4 * (encCallback encC q).length + 2 * (wordCertificate (encC := encC)).time q)
    (glueS := fun q =>
      4 * (encCallback encC q).length + 2 * (wordCertificate (encC := encC)).space q)
    (by growth_poly) (by growth_poly [hw.1]) (by growth_poly [hw.2])
    (fun p j _ => (length_prefix_accumulator_le test p j).trans (by enc_len))
    (fun p j _ => (stepCertificate_bounds ct _).1.trans (Nat.add_le_add_left
      (by
        have hc : (BooleanFold.runPrefix (step test) p.2 j (p.1, none)).2.acc.1 = p.1 := by
          rw [← runPrefix, prefix_accumulator]
        simpa only [hc] using hT p (lowBits p.2 j) (length_lowBits p.2 j)) _))
    (fun p j _ => (stepCertificate_bounds ct _).2.trans (Nat.add_le_add_left
      (by
        have hc : (BooleanFold.runPrefix (step test) p.2 j (p.1, none)).2.acc.1 = p.1 := by
          rw [← runPrefix, prefix_accumulator]
        simpa only [hc] using hS p (lowBits p.2 j) (length_lowBits p.2 j)) _))
  exact ⟨overhead, hov, (ComputableInOWithOutput.snd encC encResult).comp_linear
    ((BooleanFold.encStreamAcc_acc_inO (encAccumulator encC)).comp_linear
      ((ComputableInOWithOutput.snd encNat
        (BooleanFold.encStreamAcc (encAccumulator encC))).comp_linear hrun))⟩

/-- With a polynomial test, search takes the traversal count times polynomial overhead and
only polynomial charged workspace. The two polynomials and the realizing machine are fixed
before the runtime context and width. In particular, the traversal count does not enter space. -/
theorem exists_computableInO {test : C × List Bool → Bool}
    (ct : NativeCertificate test (encTestInput encC) encBool)
    (hct : ct.IsPolynomial) :
    ∃ overhead workspace : C × ℕ → ℕ,
      PolyBounded (fun p => (encProd encC encUnary p).length) overhead ∧
      PolyBounded (fun p => (encProd encC encUnary p).length) workspace ∧
      ComputableInOWithOutput (run test) (encProd encC encUnary) encResult
        (fun p => (2 ^ p.2 + 1) * overhead p) workspace := by
  let B (p : C × ℕ) : ℕ := 3 * (encProd encC encUnary p).length + 1
  have hlen (p : C × ℕ) (w : List Bool) (hw : w.length = p.2) :
      (encTestInput encC (p.1, w)).length ≤ B p := by
    enc_len [length_encList_encBool, hw, B]
  obtain ⟨overhead, ho, h⟩ := exists_computableInO_of_bounds ct
    (T := fun p => polyEnvelope hct.1 (B p)) (S := fun p => polyEnvelope hct.2 (B p))
    (fun p w hw => le_polyEnvelope hct.1 (p.1, w) (hlen p w hw))
    (fun p w hw => le_polyEnvelope hct.2 (p.1, w) (hlen p w hw))
  have hB : PolyBounded (fun p => (encProd encC encUnary p).length) B := by growth_poly
  exact ⟨_, _, ho.add (polyBounded_polyEnvelope_comp hct.1 hB),
    ho.add (polyBounded_polyEnvelope_comp hct.2 hB), h⟩

end Cslib.GenericRAM.BooleanSearch
