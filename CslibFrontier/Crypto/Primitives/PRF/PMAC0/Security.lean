/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRF.PMAC0.Evaluation
public import Mathlib.Data.Set.Finite.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.QueryBounds
import CslibFrontier.Crypto.Computational.PseudorandomFunction.GuardedGame
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Foundations.Data.BitString.List.BinaryOrder
import CslibFrontier.Foundations.Data.BitString.List.Injectivity
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Finite and uniform PMAC0 word security

This module proves both the fixed-instance finite comparison and uniform PRF security for
the flat-word adaptation of PMAC0 ([BonehShoup2023], v0.6, §6.11, Figure 6.9, Theorem 6.11
and equation (6.28), printed p. 244, and §7.3, printed pp. 263–266).

* **Finite comparison**: fixed-instance comparison toward equation (6.28) following the two
  hash-then-PRF switches and the XOR-hash switch of §7.3.3. The comparison tracks query
  counts; Theorem 6.11 requires computational reductions over families of primes and digest
  widths.
* **Tagged word domain**: recognizes canonical tagged residue words for the inner mask of
  §7.3.3 and bounds the collision probability under both the uniform residue and fair-bit
  mask draws.
* **Inner-table reduction**: simulates the outer interface of PMAC0 by sampling an outer key
  once and forwarding position-tagged blocks to its challenge oracle. The digest reduction
  sends canonical fixed-width tagged words, so the lazy oracle agrees with a uniform table
  of the declared width on every adversary trace.
* **Outer PRF reduction**: after the inner switch, samples the uniform table on
  position-tagged blocks on demand and shares its entries across requests. Valid messages
  forward one digest to the outer oracle, while malformed messages carry no query. A real
  outer challenger reproduces the lazy inner-table experiment; an ideal outer challenger
  gives two independent tables, one on tagged blocks and one on digests.
* **Real word game and inner switch**: agrees with the deterministic evaluator; the inner
  PRF sees only encoded residues and the real digest consumes a fixed-width prefix from each
  accepted reply. Replacing the fair-bit mask residue by a uniform residue costs at most
  `2⁻ⁿ` for the batch as a whole, with pairwise collision bound `1/p`.
* **Uniform security**: the two strict oracle-PPT reductions transfer the inner and outer
  PRF bounds to the encoded PMAC0 message game. Polynomial query and block caps turn the
  finite collision losses into negligible errors when the modulus and digest range have
  negligible reciprocals. The inner challenger is queried only on the fixed-width encodings
  of canonical residues.

## Main definitions

* `Cslib.Crypto.PRF.pmac0TaggedWordValid`: the domain test for the inner wrapper.
* `Cslib.Crypto.PRF.pmac0DigestReductionAt`: inner-table simulation at supplied parameters.
* `Cslib.Crypto.PRF.pmac0DigestReduction`: the security-level specialization.
* `Cslib.Crypto.PRF.pmac0OuterReductionAt`: outer simulation at supplied parameters.
* `Cslib.Crypto.PRF.pmac0OuterReduction`: the security-level specialization.
* `Cslib.Crypto.PRF.pmac0RealWordGame`: the real flat-word experiment with three private keys.
* `Cslib.Crypto.PRF.pmac0ResidueWordValid`: the inner PRF domain of encoded residues.

## Main results

* `Cslib.Crypto.PRF.advantage_pmac0_finite_le`: two explicit wrappers with query budgets
  `Q` and `Q * ℓ`, and the finite advantage bound with exact unordered-pair terms.
* `Cslib.Crypto.PRF.pmac0TaggedWordValid_iff`: the test recognizes the tagged residue words.
* `Cslib.Crypto.PRF.computableInPolyTime_pmac0TaggedWordValid`: the test runs in polynomial
  time.
* `Cslib.Crypto.PRF.isUniversalHash_pmac0MaskedWord`: the uniform-residue collision bound.
* `Cslib.Crypto.PRF.isUniversalHash_pmac0MaskWordHash`: the fair-bit mask has collision
  probability at most `1 / p + 1 / 2 ^ n` on distinct valid requests.
* `Cslib.Crypto.PRF.isOraclePPTOn_pmac0DigestReductionOn` and
  `Cslib.Crypto.PRF.isOraclePPT_pmac0DigestReduction`: uniform strict oracle PPT.
* `Cslib.Crypto.PRF.isOraclePPTOn_pmac0InnerReductionOn`: strict oracle PPT for the
  sampled-parameter inner challenger on encoded residues.
* `Cslib.Crypto.PRF.isQueryBounded_pmac0DigestReductionAt` and
  `Cslib.Crypto.PRF.isQueryBounded_pmac0DigestReduction`: at most `Q * ℓ` tagged calls.
* `Cslib.Crypto.PRF.queriesSatisfy_pmac0DigestReduction`: preserve tagged request invariants.
* `Cslib.Crypto.PRF.run_pmac0DigestReduction_randomFunctionOracle`: exact fixed-table simulation.
* `Cslib.Crypto.PRF.runState_pmac0DigestReductionAt` and
  `Cslib.Crypto.PRF.runState_pmac0DigestReduction`: simulation with shared inner oracle state.
* `Cslib.Crypto.PRF.run_pmac0OuterReduction`: a shared lazy inner table and capped outer
  replies.
* `Cslib.Crypto.PRF.isQueryBounded_pmac0OuterReductionAt` and
  `Cslib.Crypto.PRF.isQueryBounded_pmac0OuterReduction`: at most one outer call per request.
* `Cslib.Crypto.PRF.isOraclePPTOn_pmac0OuterReductionOn` and
  `Cslib.Crypto.PRF.isOraclePPT_pmac0OuterReduction`: strict oracle PPT with unary width
  schedules.
* `Cslib.Crypto.PRF.queriesSatisfy_pmac0DigestReduction_tagged`: canonical fixed-width
  requests.
* `Cslib.Crypto.PRF.eval_pmac0DigestReduction_idealRun`: the decision law with a uniform table.
* `Cslib.Crypto.PRF.queriesSatisfy_pmac0MaskReduction_residue`: fixed-width residue queries.
* `Cslib.Crypto.PRF.eval_hashThenPRFWordRealGame_pmac0DigestReduction`: the three-key game law.
* `Cslib.Crypto.PRF.withSetup_realPRF_eq_pmac0RealWordGame`: the real inner PRF
  gives the PMAC0 game over a shared setup law.
* `Cslib.Crypto.PRF.withSetup_idealInner_eq_realOuter`: the next hybrid over the same setup law.
* `Cslib.Crypto.PRF.eval_pmac0RealWordGame_congr_inner`: the real game only evaluates residues.
* `Cslib.Crypto.PRF.eval_prfRealGame_pmac0OuterReduction`: the real outer experiment
  reproduces the lazy ideal inner experiment.
* `Cslib.Crypto.PRF.eval_prfIdealGame_pmac0OuterReduction`: the ideal outer experiment
  samples independent uniform inner and outer tables.
* `Cslib.Crypto.PRF.advantage_prfIdealGame_pmac0OuterReduction_le`: the adaptive collision
  bound when switching to a uniform function on valid messages.
* `Cslib.Crypto.PRF.advantage_withSetup_prfIdealGame_pmac0OuterReductionAt_le`:
  the expected digest collision bound over sampled public parameters.
* `Cslib.Crypto.PRF.pmac0Mask_multiQueryGame_le`: the mask collision bound with one sampling
  error.
* `Cslib.Crypto.PRF.advantage_pmac0MaskInner_le`: the comparison with the ideal table on the
  canonical tagged words.
* `Cslib.Crypto.PRF.advantage_pmac0DigestInner_le`: the inner switch for the real game.
* `Cslib.Crypto.PRF.advantage_pmac0RealWordGame_le`: the pointwise two-reduction bound.
* `Cslib.Crypto.PRF.pmac0Word_indistinguishable_withSetup_of_componentPRF`: the
  uniform PMAC0 comparison over public setup laws with polynomially bounded descriptors.
* `Cslib.Crypto.PRF.pmac0Word_indistinguishable`: the fair-bit PMAC0 word game's uniform
  security with deterministic parameter schedules.
* `Cslib.Crypto.PRF.advantage_withSetup_pmac0RealWordGame_le`: the finite advantage
  bound under a shared public setup.
-/

public section

namespace Cslib.Crypto.PRF

/-! ## Finite PMAC0 advantage bound -/

section

open Cslib.Probability
open scoped ENNReal

/-- Bounded residue lists are finite by Mathlib's bounded-length theorem. -/
noncomputable local instance instFintypeBoundedResidueLists {p ℓ : ℕ} [NeZero p] :
    Fintype {xs : List (ZMod p) // xs.length ≤ ℓ} :=
  (List.finite_length_le (ZMod p) ℓ).fintype

/-- Fixed-instance step toward (6.28) of [BonehShoup2023], v0.6, printed p. 244.
The product key samples the mask and both component keys independently. The inner wrapper
uses at most `Q * ℓ` queries and the outer wrapper uses at most `Q`. The two collision terms
use unordered pairs of mask inputs and digest queries, respectively. Above the prime-sized
cap, the mask term already reaches one if the query budget is positive. -/
theorem advantage_pmac0_finite_le {p ℓ n : ℕ} [Fact p.Prime]
    {K₁ K₂ Z : Type} [Fintype K₁] [Nonempty K₁] [Fintype K₂] [Nonempty K₂] [Fintype Z] [Nonempty Z]
    (F₁ : K₁ → ZMod p → BitString n) (F₂ : K₂ → BitString n → Z)
    {A : Adversary {xs : List (ZMod p) // xs.length ≤ ℓ} Z} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    let innerTable := hashThenPRF (pmac0MaskedBlock (ℓ := ℓ)) F₁
    let digest := fun key m => UHF.xorHash (innerTable key) m
    let B₁ := hashReduction pmac0MaskedBlock
      (UHF.xorHashMultiQueryReduction (Y := BitString n) Q (idealQueries A))
    let B₂ := hashReduction digest A
    B₁.IsQueryBounded (Q * ℓ) ∧ B₂.IsQueryBounded Q ∧
      (advantage (fun
        | ((mask, inner), outer) => pmac0 F₁ F₂ (⟨mask, inner, outer⟩ : PMAC0Key p K₁ K₂)) A :
        ℝ≥0∞) ≤
      advantage F₂ B₂ + ((advantage F₁ B₁ + ((Q * ℓ).choose 2 : ℕ) / p) + Q.choose 2 / 2 ^ n) := by
  intro innerTable digest B₁ B₂
  have hXorQueries := UHF.isQueryBounded_xorHashMultiQueryReduction (Y := BitString n)
    Q (idealQueries A)
  refine ⟨isQueryBounded_hashReduction _ hXorQueries, isQueryBounded_hashReduction _ hQ, ?_⟩
  change (advantage (hashThenPRF digest F₂) A : ℝ≥0∞) ≤ _
  by_cases hcap : ℓ ≤ p
  · have hInner := advantage_hashThenPRF_le (isUniversalHash_pmac0MaskedBlock hcap) F₁ hXorQueries
    have hXor := UHF.eval_multiQueryExperiment_xorHash_le_prfAdvantage innerTable (idealQueries A)
      (fun _ hmem => length_le_of_mem_support_idealQueries hQ hmem)
    simpa only [B₁, B₂, BitString.card, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv, one_mul]
      using (advantage_hashThenPRF_le_add_multiQuery digest F₂ A).trans
        (add_le_add le_rfl (hXor.trans (add_le_add hInner le_rfl)))
  by_cases hzero : Q = 0
  · rw [advantage_eq_zero_of_isQueryBounded_zero _ (hzero ▸ hQ), ENNReal.coe_zero]
    exact zero_le
  exact (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans
    ((one_le_pmac0MaskPairTerm_of_modulus_lt_cap (Fact.out : p.Prime).pos
      (Nat.lt_of_not_ge hcap) (Nat.pos_of_ne_zero hzero)).trans
      (le_add_left (le_add_right (le_add_left le_rfl))))

end

/-! ## Tagged word domain for the PMAC0 mask -/

section

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-- Check that the padded unary position is below the cap and the binary residue is
below the modulus. Re-encoding checks the canonical tag and binary padding. -/
@[expose] def pmac0TaggedWordValid (p ℓ width : ℕ) (word : List Bool) : Bool :=
  let i := (word.take ℓ).count true
  let a := BitString.binaryValue (word.drop ℓ)
  decide (i < ℓ) && decide (a < p) &&
    decide (word = UHF.xorHashTaggedWord ℓ (BitString.binaryWord width a) i)

/-- The valid words represent exactly one residue and one position below the block cap.
A modulus that fits in the declared width gives fixed-width binary blocks. -/
theorem pmac0TaggedWordValid_iff {p ℓ width : ℕ} [NeZero p] {word : List Bool} :
    pmac0TaggedWordValid p ℓ width word = true ↔
      ∃ (block : ZMod p) (i : Fin ℓ),
        word = UHF.xorHashTaggedWord ℓ (BitString.binaryWord width block.val) i.val := by
  simp only [pmac0TaggedWordValid, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hi, ha⟩, hword⟩
    exact ⟨_, ⟨_, hi⟩, (ZMod.val_natCast_of_lt ha).symm ▸ hword⟩
  · rintro ⟨block, i, rfl⟩
    simp [UHF.count_take_xorHashTaggedWord i.isLt.le, UHF.drop_xorHashTaggedWord i.isLt.le,
      i.isLt, ZMod.val_lt block]

/-- The tagged test runs in polynomial time when its encoded input supplies a binary
modulus, unary cap and unary residue width in polynomial time. -/
theorem computableInPolyTime_pmac0TaggedWordValid {α : Type} {enc : α ↪ List Bool}
    {p ℓ width : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hwidth : ComputableInPolyTime width enc encUnary) :
    ComputableInPolyTime (fun x => pmac0TaggedWordValid (p x.1) (ℓ x.1) (width x.1) x.2)
      (encProd enc encBits) encBool := by
  have _ : ComputableInPolyTime
      (fun x : α × List Bool =>
        BitString.binaryWord (width x.1) (BitString.binaryValue (x.2.drop (ℓ x.1))))
      (encProd enc encBits) encBits :=
    Complexity.binaryWord_polyTime (by realize_ppt) (by realize_ppt)
  realize_ppt [pmac0TaggedWordValid]

/-- The affine evaluator on canonical tagged words has collision bound `1/p`
under a uniform residue key and the textbook's position cap. -/
theorem isUniversalHash_pmac0MaskedWord (p ℓ width : ℕ) [Fact p.Prime] (hcap : ℓ ≤ p) :
    IsUniversalHash (PMF.uniformOfFintype (ZMod p))
      (fun mask (word : {w // pmac0TaggedWordValid p ℓ width w = true}) =>
        pmac0MaskedWord ⟨p, ℓ, width, mask.val, word.val⟩)
      (1 / (p : ℝ≥0∞)) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro word word' hne
  obtain ⟨b, i, hb⟩ := pmac0TaggedWordValid_iff.mp word.property
  obtain ⟨b', i', hb'⟩ := pmac0TaggedWordValid_iff.mp word'.property
  have hpair : (b, i) ≠ (b', i') := by
    rintro ⟨rfl, rfl⟩
    exact hne (Subtype.ext (hb.trans hb'.symm))
  refine (PMF.toOuterMeasure_mono _ fun key ⟨hcollision, _⟩ => ?_).trans
    (isUniversalHash_pmac0MaskedBlock hcap (b, i) (b', i') hpair)
  simp only [Set.mem_ofPred_eq, hb, hb', pmac0MaskedWord_tagged] at hcollision
  apply ZMod.val_injective
  simpa only [BitString.binaryValue_binaryWord] using congrArg BitString.binaryValue hcollision

/-- With the textbook's prime modulus and position cap, the affine mask on valid words is
almost universal under the actual fair-bit draw. The `2⁻ⁿ` term is the sampling error. -/
theorem isUniversalHash_pmac0MaskWordHash (p ℓ width n : ℕ) [Fact p.Prime] (hcap : ℓ ≤ p) :
    IsUniversalHash (ProbComp.eval (BitString.sampleList (pmac0MaskKeyWidth p n)))
      (fun key (word : {w // pmac0TaggedWordValid p ℓ width w = true}) =>
        pmac0MaskWordHash (fun _ => p) (fun _ => ℓ) (fun _ => width) n key word.val)
      ((p : ℝ≥0∞)⁻¹ + 1 / 2 ^ n) := by
  let : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro word word' hne
  have hmeasure := (closeTo_uniform_pmac0MaskKey p n).symm
    {mask | pmac0MaskedWord ⟨p, ℓ, width, mask.val, word.val⟩ =
      pmac0MaskedWord ⟨p, ℓ, width, mask.val, word'.val⟩}
  rw [PMF.toOuterMeasure_map_apply] at hmeasure
  simpa only [Set.preimage, Set.mem_ofPred_eq, pmac0MaskWordHash, pmac0MaskWordHashOn,
    ZMod.val_natCast, one_div] using hmeasure.trans
    (add_le_add (isUniversalHash_pmac0MaskedWord p ℓ width hcap word word' hne) le_rfl)

end

/-! ## The PMAC0 inner-table reduction -/

section

open Cslib.Probability Turing.MultiTapeTM

private def pmac0DigestHandler (p ℓ width digestWidth outWidth : ℕ)
    (outer : List Bool → List Bool → List Bool) (key : List Bool) (request : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  if pmac0MessageWordValid p ℓ width request.2 then
    (fun digest => (prfOracle outer digestWidth key digest).take outWidth) <$>
      pmac0DigestQueries ℓ width digestWidth request.2
  else pure []

/-- Simulate the PMAC0 oracle at the supplied parameters with an independent fair-bit
outer key of length `n`. Malformed messages return the empty reply without making
digest queries. -/
noncomputable def pmac0DigestReductionAt (n p ℓ width digestWidth outWidth : ℕ)
    (outer : List Bool → List Bool → List Bool) (A : FunctionOracleComp Unit Bool) :
    FunctionOracleComp Unit Bool := do
  let key ← ProbOracleComp.sample (BitString.sampleList n)
  ProbOracleComp.simulate (pmac0DigestHandler p ℓ width digestWidth outWidth outer key) A

/-- Specialize the PMAC0 digest reduction to parameters scheduled by security level. -/
noncomputable def pmac0DigestReduction (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) : OracleDistinguisher :=
  fun n aux => pmac0DigestReductionAt n (p n) (ℓ n) (width n) (digestWidth n) (outWidth n)
    outer (A n aux)

/-- Each valid message causes at most the block cap in external calls. Sampling the outer
key makes no external calls. -/
theorem isQueryBounded_pmac0DigestReductionAt
    (n p ℓ width digestWidth outWidth : ℕ) (outer : List Bool → List Bool → List Bool)
    {A : FunctionOracleComp Unit Bool} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (pmac0DigestReductionAt n p ℓ width digestWidth outWidth outer A).IsQueryBounded (Q * ℓ) := by
  rw [pmac0DigestReductionAt, ← Nat.zero_add (Q * ℓ)]
  refine (ProbOracleComp.IsQueryBounded.sample _).bind fun key => ?_
  refine ProbOracleComp.isCostBounded_simulate (cost := fun _ => ℓ) (fun request => ?_)
    (hQ.mul_of_le fun q => by cases q <;> simp)
  unfold pmac0DigestHandler
  split_ifs
  · rw [OracleComp.isCostBounded_map_iff]
    exact UHF.isQueryBounded_xorHashWordQueries _ _ _
  · exact OracleComp.IsCostBounded.pure _ _

/-- The scheduled reduction makes at most `Q * ℓ n` inner calls at level `n`. -/
theorem isQueryBounded_pmac0DigestReduction
    (p ℓ width digestWidth outWidth : ℕ → ℕ) (outer : List Bool → List Bool → List Bool)
    {A : OracleDistinguisher} {n Q : ℕ} {aux : List Bool} (hQ : (A n aux).IsQueryBounded Q) :
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).IsQueryBounded
      (Q * ℓ n) :=
  isQueryBounded_pmac0DigestReductionAt n (p n) (ℓ n) (width n) (digestWidth n)
    (outWidth n) outer hQ

/-- A request property preserved by digest evaluation on valid words is preserved by
the reduction on all adversary traces. -/
theorem queriesSatisfy_pmac0DigestReduction
    (p ℓ width digestWidth outWidth : ℕ → ℕ) (outer : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ) (aux : List Bool) {valid : List Bool → Prop}
    (hvalid : ∀ word, pmac0MessageWordValid (p n) (ℓ n) (width n) word = true →
      (pmac0DigestQueries (ℓ n) (width n) (digestWidth n) word).QueriesSatisfy
        (fun q => valid q.2)) :
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).QueriesSatisfy
      (fun q => valid q.2) := by
  rw [pmac0DigestReduction, pmac0DigestReductionAt]
  refine (ProbOracleComp.QueriesSatisfy.sample _).bind fun key => ?_
  refine ProbOracleComp.queriesSatisfy_simulate (fun request => ?_) _
  unfold pmac0DigestHandler
  split_ifs with h
  · exact (OracleComp.queriesSatisfy_map_iff _ _).mpr (hvalid request.2 h)
  · exact OracleComp.QueriesSatisfy.pure _

/-- Strict oracle-PPT certification of the PMAC0 digest reduction. The outer evaluator and the
test share the encoded input. The certificate works for arbitrary inner oracle reply lengths. -/
theorem isOraclePPTOn_pmac0DigestReductionOn {α : Type} {enc : α ↪ List Bool}
    {level p ℓ width digestWidth outWidth : α → ℕ}
    {outer : α → List Bool → List Bool → List Bool}
    (hlevel : ComputableInPolyTime level enc encUnary)
    (hp : ComputableInPolyTime p enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hw : ComputableInPolyTime width enc encUnary)
    (hd : ComputableInPolyTime digestWidth enc encUnary)
    (hout : ComputableInPolyTime outWidth enc encUnary)
    (houter : ComputableInPolyTime (fun (input, key, query) => outer input key query)
      (encKeyedWordInput enc) encBits)
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn enc encBool A) :
    IsOraclePPTOn enc encBool
      (fun input => pmac0DigestReductionAt (level input) (p input) (ℓ input) (width input)
        (digestWidth input) (outWidth input) (outer input) (A input)) := by
  have _ := computableInPolyTime_pmac0MessageWordValid hp hℓ hw
  have _ := isOraclePPTOn_pmac0DigestQueries hℓ hw hd
  realize_oracle_ppt [pmac0DigestReductionAt, pmac0DigestHandler, prfOracle]

/-- Polynomial-time schedules, a polynomial-time outer evaluator and a strict oracle-PPT
test give a strict oracle-PPT reduction, including against arbitrary inner reply lengths. -/
theorem isOraclePPT_pmac0DigestReduction {p ℓ width digestWidth outWidth : ℕ → ℕ}
    {outer : List Bool → List Bool → List Bool}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hw : ComputableInPolyTime width encUnary encUnary)
    (hd : ComputableInPolyTime digestWidth encUnary encUnary)
    (hout : ComputableInPolyTime outWidth encUnary encUnary)
    (houter : ComputableInPolyTime (fun x : List Bool × List Bool => outer x.1 x.2)
      (encProd encBits encBits) encBits)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (pmac0DigestReduction p ℓ width digestWidth outWidth outer A) :=
  IsOraclePPTOn.isOraclePPT <|
    isOraclePPTOn_pmac0DigestReductionOn (outer := fun _ => outer) (by polytime) (by polytime)
      (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) hA.on

/-- The inner PRF reduction for PMAC0 is strict oracle PPT when the level and public
parameters are computed from the test's encoded input. It samples the mask and outer
keys independently and forwards only the digest prefix of each inner reply. -/
theorem isOraclePPTOn_pmac0InnerReductionOn {α : Type} {enc : α ↪ List Bool}
    {level p ℓ width digestWidth outWidth : α → ℕ}
    {outer : α → List Bool → List Bool → List Bool}
    (hlevel : ComputableInPolyTime level enc encUnary)
    (hp : ComputableInPolyTime p enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hwidth : ComputableInPolyTime width enc encUnary)
    (hdigest : ComputableInPolyTime digestWidth enc encUnary)
    (hout : ComputableInPolyTime outWidth enc encUnary)
    (houter : ComputableInPolyTime (fun (input, key, query) => outer input key query)
      (encKeyedWordInput enc) encBits)
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn enc encBool A) :
    IsOraclePPTOn enc encBool
      (fun input => hashThenPRFWordReductionAt (pmac0MaskKeyWidth (p input) (level input))
        (digestWidth input) (pmac0TaggedWordValid (p input) (ℓ input) (width input))
        (pmac0MaskWordHashOn p ℓ width input)
        (pmac0DigestReductionAt (level input) (p input) (ℓ input) (width input)
          (digestWidth input) (outWidth input) (outer input) (A input))) :=
  isOraclePPTOn_hashThenPRFWordReductionOn (by realize_ppt [pmac0MaskKeyWidth]) hdigest
    (valid := fun input => pmac0TaggedWordValid (p input) (ℓ input) (width input))
    (computableInPolyTime_pmac0TaggedWordValid hp hℓ hwidth)
    (computableInPolyTime_pmac0MaskWordHashOn hp hℓ hwidth)
    (isOraclePPTOn_pmac0DigestReductionOn hlevel hp hℓ hwidth hdigest hout houter hA)

/-- A deterministic inner oracle can truncate its replies to the digest width. -/
theorem run_pmac0DigestReduction_take_reply (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) (aux : List Bool)
    (table : List Bool → List Bool) :
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).run
        (fun q => pure ((table q.2).take (digestWidth n))) =
      (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).run
        (fun q => pure (table q.2)) := by
  simp only [pmac0DigestReduction, pmac0DigestReductionAt, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_simulate]
  congr 1 with key
  congr 1 with request
  unfold pmac0DigestHandler
  split_ifs
  · simp only [ProbOracleComp.run_map, pmac0DigestQueries, UHF.run_xorHashWordQueries_take_reply]
  · rfl

/-- Against a fixed tagged table, the reduction gives the adversary the exact table
digest under the sampled outer key. Invalid words receive empty replies. -/
theorem run_pmac0DigestReduction_randomFunctionOracle (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) (aux : List Bool)
    (table : BitString (ℓ n + width n) → BitString (digestWidth n)) :
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).run
        (fun q => pure (randomFunctionOracle (ℓ n + width n) table q.2)) = (do
      let key ← BitString.sampleList n
      (A n aux).run fun q => pure (if pmac0MessageWordValid (p n) (ℓ n) (width n) q.2 then
        (outer key (List.ofFn (pmac0DigestFromTable (ℓ n) (width n) table q.2))).take (outWidth n)
        else [])) := by
  simp only [pmac0DigestReduction, pmac0DigestReductionAt, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_simulate]
  congr 1 with key
  congr 1 with request
  unfold pmac0DigestHandler
  split_ifs
  · simp [run_pmac0DigestQueries_randomFunctionOracle table, prfOracle]
  · exact ProbOracleComp.run_pure _ _

/-- The inner oracle shares its state across all valid message queries. -/
theorem runState_pmac0DigestReductionAt {σ : Type}
    (n p ℓ width digestWidth outWidth : ℕ)
    (outer : List Bool → List Bool → List Bool) (A : FunctionOracleComp Unit Bool)
    (oracle : Unit × List Bool → StateT σ ProbComp (List Bool)) :
    (pmac0DigestReductionAt n p ℓ width digestWidth outWidth outer A).runState oracle =
    (do
      let key ← StateT.lift (BitString.sampleList n)
      A.runState fun request =>
        if pmac0MessageWordValid p ℓ width request.2 then
          (fun digest => (prfOracle outer digestWidth key digest).take outWidth) <$>
            (pmac0DigestQueries ℓ width digestWidth request.2).runState oracle
        else pure []) := by
  simp only [pmac0DigestReductionAt, ProbOracleComp.runState_bind, ProbOracleComp.runState_sample]
  congr 1 with key
  rw [show (ProbOracleComp.simulate
      (pmac0DigestHandler p ℓ width digestWidth outWidth outer key) A).runState oracle =
      A.runState (fun q => (pmac0DigestHandler p ℓ width digestWidth outWidth
        outer key q).runState oracle) from ProbOracleComp.interpret_simulate ..]
  refine congrFun (congrArg A.runState (funext fun request => ?_)) _
  unfold pmac0DigestHandler
  split_ifs
  · exact ProbOracleComp.runState_map _ _ _
  · rfl

/-- The stateful simulation law for parameters scheduled by security level. -/
theorem runState_pmac0DigestReduction {σ : Type} (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) (aux : List Bool)
    (oracle : Unit × List Bool → StateT σ ProbComp (List Bool)) :
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).runState oracle = (do
      let key ← StateT.lift (BitString.sampleList n)
      (A n aux).runState fun request => if pmac0MessageWordValid (p n) (ℓ n) (width n) request.2
        then (fun digest => (prfOracle outer (digestWidth n) key digest).take (outWidth n)) <$>
          (pmac0DigestQueries (ℓ n) (width n) (digestWidth n) request.2).runState oracle
        else pure []) :=
  runState_pmac0DigestReductionAt n (p n) (ℓ n) (width n) (digestWidth n) (outWidth n)
    outer (A n aux) oracle

end

/-! ## The PMAC0 outer PRF reduction -/

section

open Cslib.Probability Turing.MultiTapeTM

private noncomputable def pmac0TagStep (digestWidth : ℕ) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  memoize (fun _ => BitString.sampleList digestWidth) req.2

private noncomputable def pmac0SampledDigest (ℓ width digestWidth : ℕ) (word : List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  (pmac0DigestQueries ℓ width digestWidth word).runState (pmac0TagStep digestWidth)

private noncomputable def pmac0OuterHandler (p ℓ width digestWidth outWidth : ℕ)
    (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) (FunctionOracleComp Unit) (List Bool) :=
  fun cache =>
    if pmac0MessageWordValid p ℓ width req.2 then do
      let (digest, cache') ← ProbOracleComp.sample
        ((pmac0SampledDigest ℓ width digestWidth req.2).run cache)
      (fun reply => (reply, cache')) <$>
        ((·.take outWidth) <$> ProbOracleComp.query ((), digest))
    else
      pure ([], cache)

/-- Simulate PMAC0 against the outer challenger at the supplied parameters.
One private cache supplies the lazy inner table. A valid message sends one digest and
reads the declared prefix of the reply. An invalid message receives the empty word. -/
noncomputable def pmac0OuterReductionAt (p ℓ width digestWidth outWidth : ℕ)
    (A : FunctionOracleComp Unit Bool) : FunctionOracleComp Unit Bool :=
  Prod.fst <$> (OracleComp.interpret (OracleComp.sumHandler
    (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
    (pmac0OuterHandler p ℓ width digestWidth outWidth)) A).run []

/-- Specialize the PMAC0 outer simulation to parameters scheduled by security level. -/
noncomputable def pmac0OuterReduction (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (A : OracleDistinguisher) : OracleDistinguisher :=
  fun n aux => pmac0OuterReductionAt (p n) (ℓ n) (width n) (digestWidth n) (outWidth n) (A n aux)

/-- Run the outer reduction against an oracle on digest words. The adversary's valid
messages share one lazy table of uniform tagged replies. A valid message sends its
digest to `outer` and receives the capped reply. An invalid message returns the empty
word without a call or a table update. -/
theorem run_pmac0OuterReduction (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) (aux : List Bool)
    (outer : List Bool → ProbComp (List Bool)) :
    (pmac0OuterReduction p ℓ width digestWidth outWidth A n aux).run
        (fun q => outer q.2) =
      Prod.fst <$> ((A n aux).runState fun request =>
        if pmac0MessageWordValid (p n) (ℓ n) (width n) request.2 then do
          let digest ← (pmac0DigestQueries (ℓ n) (width n) (digestWidth n) request.2).runState
            (fun q => memoize (fun _ => BitString.sampleList (digestWidth n)) q.2)
          StateT.lift (List.take (outWidth n) <$> outer digest)
        else pure []).run [] := by
  let oracle : Unit × List Bool → ProbComp (List Bool) := fun q => outer q.2
  have hrun : IsMonadHom (FunctionOracleComp Unit) ProbComp
      (fun {_} program => program.run oracle) :=
    .mk' (fun a => ProbOracleComp.run_pure a oracle) (fun p k => ProbOracleComp.run_bind p k oracle)
  simp only [pmac0OuterReduction, pmac0OuterReductionAt, ProbOracleComp.run_map]
  refine congrArg (Functor.map Prod.fst) ?_
  rw [OracleComp.map_run_interpret hrun, ProbOracleComp.runState]
  congr 2 with (k | request) cache
  · simp [OracleComp.sumHandler, StateT.lift]
  · simp only [OracleComp.sumHandler, pmac0OuterHandler]
    split_ifs
    · change _ = (do
          let digest ← pmac0SampledDigest (ℓ n) (width n) (digestWidth n) request.2
          StateT.lift (List.take (outWidth n) <$> outer digest)).run cache
      simp [pmac0SampledDigest, oracle, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_map, ProbOracleComp.run_query, StateT.run_bind, StateT.run_lift,
        bind_pure_comp]
    · rfl

/-- The outer reduction is strict oracle PPT in the explicit input encoding. Each
simulated message adds at most one cache entry per block and reads only the declared
prefix of the outer reply. -/
theorem isOraclePPTOn_pmac0OuterReductionOn {α : Type} {enc : α ↪ List Bool}
    {p ℓ width digestWidth outWidth : α → ℕ}
    (hp : ComputableInPolyTime p enc encNat)
    (hℓ : ComputableInPolyTime ℓ enc encUnary)
    (hwidth : ComputableInPolyTime width enc encUnary)
    (hdigest : ComputableInPolyTime digestWidth enc encUnary)
    (hout : ComputableInPolyTime outWidth enc encUnary)
    {A : α → FunctionOracleComp Unit Bool} (hA : IsOraclePPTOn enc encBool A) :
    IsOraclePPTOn enc encBool (fun input =>
      pmac0OuterReductionAt (p input) (ℓ input) (width input) (digestWidth input) (outWidth input)
        (A input)) := by
  let cacheEnc := encMemoCache encBits encBits
  have htagGrowth {d : ℕ} {req : Unit × List Bool} {cache : List (List Bool × List Bool)}
      {res : List Bool × List (List Bool × List Bool)}
      (hres : res ∈ (ProbComp.eval ((pmac0TagStep d req).run cache)).support) :
      (cacheEnc res.2).length ≤ (cacheEnc cache).length + (4 * req.2.length + 2 * d + 3) := by
    rw [pmac0TagStep, StateT.run, ProbComp.eval_memoize] at hres
    simpa only [encBits_apply, Nat.add_assoc] using memoize_cache_growth_le encBits encBits _
      req.2 cache d (fun v hv => (BitString.length_of_mem_support_uniformList (by
        rwa [BitString.eval_sampleList] at hv)).le) res hres
  have hsample : IsPPTOn (encProd (encProd enc encBits) cacheEnc) (encProd encBits cacheEnc)
      (fun ((input, word), cache) =>
        (pmac0SampledDigest (ℓ input) (width input) (digestWidth input) word).run cache) := by
    have hstep : IsPPTOn
        (encHandlerCall (encProd (encProd enc encBits) cacheEnc) (encFinEnum Unit) cacheEnc)
        (encProd encBits cacheEnc) (fun (((input, _), _), req, cache) =>
          (pmac0TagStep (digestWidth input) req).run cache) := by
      realize_ppt [pmac0TagStep, StateT.run, encHandlerCall, cacheEnc]
    have _ : PolyBounded (fun x : ((α × List Bool) × _) × List Bool =>
        (encProd (encProd (encProd enc encBits) cacheEnc) encBits x).length)
        (fun (((input, _), _), _) => digestWidth input) :=
      (by realize_ppt : ComputableInPolyTime (fun (((input, _), _), _) => digestWidth input)
        (encProd (encProd (encProd enc encBits) cacheEnc) encBits) encUnary).polyBounded
    exact (isOraclePPTOn_pmac0DigestQueries hℓ hwidth hdigest)
      |>.run_interpret_preprocess_of_bounded_growth (operationEncoding := encFinEnum Unit)
        (prepare := Prod.fst)
        (growth := fun ((input, _), _) word => 4 * word.length + 2 * digestWidth input + 3)
        (by realize_ppt) hstep (by realize_ppt) (fun _ _ => True) (fun _ => trivial)
        (by growth_poly) (fun _ _ _ _ _ hres => ⟨trivial, htagGrowth hres⟩)
  have hhandler : IsOraclePPTOn (encHandlerCall enc (encFinEnum Unit) cacheEnc)
      (encProd encBits cacheEnc) (fun (input, req, cache) =>
        (pmac0OuterHandler (p input) (ℓ input) (width input)
          (digestWidth input) (outWidth input) req).run cache) := by
    have _ := computableInPolyTime_pmac0MessageWordValid hp hℓ hwidth
    dsimp only [StateT.run] at hsample
    realize_ppt [pmac0OuterHandler, StateT.run, encHandlerCall, cacheEnc]
  refine (hA.run_interpret_preprocess_open_of_bounded_growth (operationEncoding := encFinEnum Unit)
    (prepare := id) (growth := fun x _ => ℓ x * (4 * (ℓ x + width x) + 2 * digestWidth x + 3))
    .id' hhandler (.const []) (fun _ _ => True) (fun _ => trivial) (by growth_poly)
    fun x req cache _ res hres => ⟨trivial, ?_⟩).map (ComputableInPolyTime.fst encBool cacheEnc)
  simp only [pmac0OuterHandler, StateT.run] at hres
  split at hres
  · supp_cases hres with ⟨⟨digest, cache'⟩, hmem, _, _, rfl⟩
    rw [← OracleComp.support, ProbOracleComp.support_sample] at hmem
    have hcost := (UHF.isQueryBounded_xorHashWordQueries (ℓ x) (digestWidth x)
      (BitString.listRows (req.2.length / width x) (width x) req.2)).mul_of_le_of_queriesSatisfy
      (c := 4 * (ℓ x + width x) + 2 * digestWidth x + 3)
      (cost' := Sum.elim (fun _ => 0) fun q : Unit × List Bool =>
        4 * q.2.length + 2 * digestWidth x + 3)
      (queriesSatisfy_pmac0DigestQueries_length (ℓ x) (width x) (digestWidth x) req.2)
      (fun | .inl _ => fun _ => Nat.zero_le _ | .inr _ => fun hq =>
        le_of_eq ((congrArg (4 * · + 2 * digestWidth x + 3) hq).trans (Nat.one_mul _).symm))
    exact ProbOracleComp.measure_runState_le hcost (pmac0TagStep (digestWidth x))
      (fun s => (cacheEnc s).length) (fun _ _ _ hz => htagGrowth hz) cache (digest, cache') hmem
  · supp_cases hres
    exact Nat.le_add_right _ _

/-- The strict oracle-PPT outer reduction specialized to security-level schedules. -/
theorem isOraclePPT_pmac0OuterReduction {p ℓ width digestWidth outWidth : ℕ → ℕ}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hdigest : ComputableInPolyTime digestWidth encUnary encUnary)
    (hout : ComputableInPolyTime outWidth encUnary encUnary)
    {A : OracleDistinguisher} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (pmac0OuterReduction p ℓ width digestWidth outWidth A) :=
  IsOraclePPTOn.isOraclePPT <|
    isOraclePPTOn_pmac0OuterReductionOn (by polytime) (by polytime) (by polytime)
      (by polytime) (by polytime) hA.on

/-- A valid message sends one digest to the outer challenger. Private table draws
and malformed messages consume no outer calls. -/
theorem isQueryBounded_pmac0OuterReductionAt (p ℓ width digestWidth outWidth : ℕ)
    {A : FunctionOracleComp Unit Bool} {Q : ℕ} (hQ : A.IsQueryBounded Q) :
    (pmac0OuterReductionAt p ℓ width digestWidth outWidth A).IsQueryBounded Q := by
  refine ProbOracleComp.IsCostBounded.run_interpret_map_fst (fun req cache => ?_) hQ []
  simp only [pmac0OuterHandler, StateT.run]
  split_ifs
  · refine ProbOracleComp.isCostBounded_sample_bind fun ⟨digest, cache'⟩ => ?_
    simp only [Functor.map_map, OracleComp.isCostBounded_map_iff]
    exact ProbOracleComp.IsQueryBounded.query ((), digest)
  · exact OracleComp.IsCostBounded.pure _ 1

/-- The scheduled outer reduction preserves the test's query bound. -/
theorem isQueryBounded_pmac0OuterReduction (p ℓ width digestWidth outWidth : ℕ → ℕ)
    {A : OracleDistinguisher} {n Q : ℕ} {aux : List Bool}
    (hQ : (A n aux).IsQueryBounded Q) :
    (pmac0OuterReduction p ℓ width digestWidth outWidth A n aux).IsQueryBounded Q :=
  isQueryBounded_pmac0OuterReductionAt (p n) (ℓ n) (width n) (digestWidth n) (outWidth n) hQ

end

/-! ## The PMAC0 ideal inner game -/

section

open Cslib.Probability

/-- Every digest-reduction request is a canonical tag followed by a fixed-width residue. -/
theorem queriesSatisfy_pmac0DigestReduction_tagged
    (p ℓ width digestWidth outWidth : ℕ → ℕ) (outer : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ) (aux : List Bool) :
    (pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux).QueriesSatisfy
      (fun q => pmac0TaggedWordValid (p n) (ℓ n) (width n) q.2 = true ∧
        q.2.length = ℓ n + width n) := by
  let valid (q : List Bool) :=
    pmac0TaggedWordValid (p n) (ℓ n) (width n) q = true ∧ q.length = ℓ n + width n
  refine queriesSatisfy_pmac0DigestReduction p ℓ width digestWidth outWidth outer A n aux
    (valid := valid) fun word hword => by
      unfold pmac0DigestQueries
      refine UHF.queriesSatisfy_xorHashWordQueries (valid := valid) ?_
      rintro ⟨block, i⟩ hpair
      have hmem := List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hpair)
      have hi : i < ℓ n :=
        (Nat.zero_add _ ▸ List.snd_lt_add_of_mem_zipIdx hpair).trans_le (List.length_take_le _ _)
      simp only [pmac0MessageWordValid, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hword
      have hres := hword.2 block hmem
      let _ : NeZero (p n) := ⟨(Nat.zero_lt_of_lt hres).ne'⟩
      refine ⟨pmac0TaggedWordValid_iff.mpr
        ⟨(BitString.binaryValue block : ZMod (p n)), ⟨i, hi⟩, ?_⟩,
        length_xorHashTaggedWord_of_mem_pmac0Rows hpair⟩
      rw [ZMod.val_natCast_of_lt hres, ← BitString.length_of_mem_listRows hmem,
        BitString.binaryWord_binaryValue]

/-- The lazy canonical-tag oracle can be replaced by a uniform table on all tagged words
of the scheduled width. Every request that the reduction can make satisfies both guards. -/
theorem eval_pmac0DigestReduction_idealRun
    (p ℓ width digestWidth outWidth : ℕ → ℕ) (outer : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n : ℕ) :
    let B := pmac0DigestReduction p ℓ width digestWidth outWidth outer A
    (ProbComp.eval (hashThenPRFWordIdealRun digestWidth
      (fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)) B (n, []))).map Prod.fst =
      ProbComp.eval (prfIdealGame (fun k => ℓ k + width k) digestWidth B n) := by
  intro B
  rw [eval_hashThenPRFWordIdealRun_map_fst_eq_prfIdealGameOn, ← eval_prfIdealGameOn_length_eq]
  exact eval_prfIdealGameOn_congr
    ((queriesSatisfy_pmac0DigestReduction_tagged p ℓ width digestWidth outWidth outer A n []).mono
      fun q ⟨hvalid, hlen⟩ => by simp [hvalid, hlen])

end

/-! ## The PMAC0 real word game -/

section

open Cslib.Probability

/-- Recognize the fixed-width binary encodings of residues modulo `p`. -/
@[expose] def pmac0ResidueWordValid (p width : ℕ) (word : List Bool) : Bool :=
  word.length == width && decide (BitString.binaryValue word < p)

private theorem pmac0MaskWordHash_residue_of_tagged {p ℓ width : ℕ → ℕ} {n : ℕ}
    (hfit : p n ≤ 2 ^ width n) (key word : List Bool)
    (hword : pmac0TaggedWordValid (p n) (ℓ n) (width n) word = true) :
    let query := pmac0MaskWordHash p ℓ width n key word
    query.length = width n ∧ BitString.binaryValue query < p n := by
  simp only [pmac0TaggedWordValid, Bool.and_eq_true, decide_eq_true_eq] at hword
  exact pmac0MaskWordHash_width_and_residue hfit (Nat.zero_lt_of_lt hword.1.2) key word

/-- The inner challenger receives only fixed-width encodings of residues.
This holds for any message adversary and any replies from the inner challenger. -/
theorem queriesSatisfy_pmac0MaskReduction_residue {p ℓ width digestWidth : ℕ → ℕ}
    (A : OracleDistinguisher) (n : ℕ) (aux : List Bool) (hfit : p n ≤ 2 ^ width n) :
    (hashThenPRFWordReduction (fun k => pmac0MaskKeyWidth (p k) k) digestWidth
      (fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)) (pmac0MaskWordHash p ℓ width)
      A n aux).QueriesSatisfy
        (fun q => q.2.length = width n ∧ BitString.binaryValue q.2 < p n) := by
  refine queriesSatisfy_hashThenPRFWordReduction _ _ _ _ A n aux
    (P := fun word => word.length = width n ∧ BitString.binaryValue word < p n)
    fun key word _ hword => ?_
  exact pmac0MaskWordHash_residue_of_tagged hfit key word hword

private theorem queriesSatisfy_pmac0MaskReductionAt_guard
    {p ℓ width : ℕ} (n digestWidth : ℕ) (A : FunctionOracleComp Unit Bool)
    (hfit : p ≤ 2 ^ width) :
    (hashThenPRFWordReductionAt (pmac0MaskKeyWidth p n) digestWidth
      (pmac0TaggedWordValid p ℓ width)
      (pmac0MaskWordHash (fun _ => p) (fun _ => ℓ) (fun _ => width) n) A).QueriesSatisfy
        (fun q => pmac0ResidueWordValid p width q.2 = (q.2.length == width)) :=
  (queriesSatisfy_hashThenPRFWordReductionAt _ _ _ _ A
    (P := fun word => word.length = width ∧ BitString.binaryValue word < p)
    fun key word _ hword => pmac0MaskWordHash_residue_of_tagged
      (p := fun _ => p) (ℓ := fun _ => ℓ) (width := fun _ => width) hfit key word hword).mono
    fun q ⟨hlen, hres⟩ => by simp [pmac0ResidueWordValid, hlen, hres]

/-- The flat-word PMAC0 game samples independent fair-bit words for the mask, inner and
outer keys. The evaluator interprets the mask modulo `p n`, XORs the inner evaluations
of masked blocks and applies the keyed outer function. It caps replies at `outWidth n`
and gives the empty reply to malformed words. -/
@[expose] noncomputable def pmac0RealWordGame (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (inner outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) :
    ProbComp Bool := do
  let maskKey ← BitString.sampleList (pmac0MaskKeyWidth (p n) n)
  let innerKey ← BitString.sampleList n
  let outerKey ← BitString.sampleList n
  (A n []).run fun q => pure (pmac0WordEval p ℓ width digestWidth outWidth inner outer
    ⟨n, maskKey, innerKey, outerKey, q.2⟩)

/-- Only the digest-width prefixes of inner replies on residues affect the real PMAC0 game.
At modulus zero there are no such residues, so every accepted word makes no inner calls. -/
theorem eval_pmac0RealWordGame_congr_inner {p ℓ width digestWidth outWidth : ℕ → ℕ}
    {inner inner' : List Bool → List Bool → List Bool}
    (outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ)
    (hfit : p n ≤ 2 ^ width n)
    (hinner : ∀ key query, key.length = n → query.length = width n →
      BitString.binaryValue query < p n →
      (inner key query).take (digestWidth n) = (inner' key query).take (digestWidth n)) :
    ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner outer A n) =
      ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner' outer A n) := by
  simp only [pmac0RealWordGame, ProbComp.eval_bind, BitString.eval_sampleList]
  refine PMF.bind_congr_on_support _ _ _ fun maskKey _ =>
    PMF.bind_congr_on_support _ _ _ fun innerKey hkey =>
      congrArg (PMF.bind _) (funext fun outerKey =>
        congrArg (fun oracle => ProbComp.eval ((A n []).run oracle)) (funext fun req => ?_))
  dsimp only [pmac0WordEval]
  split_ifs with hvalid
  · congr 3
    unfold BitString.listXor
    apply List.map_congr_left
    intro bit hbit
    congr 1
    simp only [List.map_map, Function.comp_def]
    apply List.map_congr_left
    rintro ⟨block, i⟩ hmem
    simp only [pmac0MessageWordValid, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hvalid
    obtain ⟨hwidth, hresidue⟩ := pmac0MaskWordHash_width_and_residue (ℓ := ℓ) hfit
      (Nat.zero_lt_of_lt (hvalid.2 block (List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx hmem))))
      maskKey (UHF.xorHashTaggedWord (ℓ n) block i)
    simpa only [List.getElem?_take_of_lt (List.mem_range.mp hbit)] using
      congrArg (fun word : List Bool => word[bit]?.getD false)
        (hinner _ _ (BitString.length_of_mem_support_uniformList hkey) hwidth hresidue)
  · rfl

/-- The real inner experiment of the reduction implements the flat-word PMAC0 game
when the keyed inner function supplies at least the declared digest width on encoded
residues. The digest consumes only that prefix. -/
theorem eval_hashThenPRFWordRealGame_pmac0DigestReduction
    {p ℓ width digestWidth outWidth : ℕ → ℕ}
    (inner outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ)
    (hfit : p n ≤ 2 ^ width n)
    (hinner : ∀ key query, key.length = n → query.length = width n →
      BitString.binaryValue query < p n → digestWidth n ≤ (inner key query).length) :
    ProbComp.eval (hashThenPRFWordRealGame (fun k => pmac0MaskKeyWidth (p k) k)
      (fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)) (pmac0MaskWordHash p ℓ width)
      inner (pmac0DigestReduction p ℓ width digestWidth outWidth outer A) n) =
      ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner outer A n) := by
  simp only [hashThenPRFWordRealGame, pmac0RealWordGame, pmac0WordEval_eq_table,
    ProbComp.eval_bind, BitString.eval_sampleList]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun maskKey _ =>
    Probability.PMF.bind_congr_on_support _ _ _ fun innerKey hkey => ?_
  let table : BitString (ℓ n + width n) → BitString (digestWidth n) := fun q =>
    BitString.ofList (digestWidth n)
      (inner innerKey (pmac0MaskWordHash p ℓ width n maskKey (List.ofFn q)))
  rw [← run_pmac0DigestReduction_take_reply p ℓ width digestWidth outWidth outer A n []
    (fun word => if pmac0TaggedWordValid (p n) (ℓ n) (width n) word then
      hashThenPRF (pmac0MaskWordHash p ℓ width n) inner (maskKey, innerKey) word else [])]
  refine (ProbOracleComp.QueriesSatisfy.eval_run_congr
    (queriesSatisfy_pmac0DigestReduction_tagged p ℓ width digestWidth outWidth outer A n [])
    (oracle' := fun q => pure (randomFunctionOracle (ℓ n + width n) table q.2))
    fun q ⟨hq, hlen⟩ => ?_).trans (by
      simpa only [ProbComp.eval_bind, BitString.eval_sampleList, table] using
        congrArg ProbComp.eval (run_pmac0DigestReduction_randomFunctionOracle
          p ℓ width digestWidth outWidth outer A n [] table))
  obtain ⟨hmasked, hresidue⟩ := pmac0MaskWordHash_residue_of_tagged hfit maskKey q.2 hq
  have hreply := hinner innerKey _ (BitString.length_of_mem_support_uniformList hkey)
    hmasked hresidue
  simp only [hq, ite_true, hashThenPRF, ProbComp.eval_pure, randomFunctionOracle,
    ite_eq_left hlen, BitString.ofFn_ofList hlen, table, BitString.ofFn_ofList_eq_take,
    List.take_append_of_le_length hreply]

private theorem eval_prfRealGame_pmac0InnerReduction
    {p ℓ width digestWidth outWidth : ℕ → ℕ}
    (inner outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ)
    (hfit : p n ≤ 2 ^ width n)
    (hinner : ∀ key query, key.length = n → query.length = width n →
      BitString.binaryValue query < p n → digestWidth n ≤ (inner key query).length) :
    ProbComp.eval (prfRealGame width inner
      (hashThenPRFWordReduction (fun k => pmac0MaskKeyWidth (p k) k) digestWidth
        (fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)) (pmac0MaskWordHash p ℓ width)
        (pmac0DigestReduction p ℓ width digestWidth outWidth outer A)) n) =
      ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner outer A n) := by
  let capped (key query : List Bool) := (inner key query).take (digestWidth n)
  rw [← prfRealGame_hashThenPRFWordReduction_take_reply,
    eval_prfRealGame_hashThenPRFWordReduction _ _ capped n
      (fun key word _ hword => (pmac0MaskWordHash_residue_of_tagged hfit key word hword).1)
      (fun _ _ _ _ _ _ => List.length_take_le _ _),
    eval_hashThenPRFWordRealGame_pmac0DigestReduction capped outer A n hfit
      (fun key query hk hw hr => by simp [capped, List.length_take, hinner key query hk hw hr])]
  exact (eval_pmac0RealWordGame_congr_inner (inner' := capped) outer A n hfit
    fun _ _ _ _ _ => by simp [capped, List.take_take]).symm

/-- The real inner PRF challenger on encoded residues implements the PMAC0 word game
over shared sampled public parameters. The reductions consume the same descriptor
as the test and read only the declared digest prefix of each oracle reply. -/
theorem withSetup_realPRF_eq_pmac0RealWordGame {α : Type} (setup : PMF α) (n : ℕ)
    (p ℓ width digestWidth outWidth : α → ℕ) (inner outer : α → List Bool → List Bool → List Bool)
    (A : α → FunctionOracleComp Unit Bool)
    (hfit : ∀ input ∈ setup.support, p input ≤ 2 ^ width input)
    (hinner : ∀ input ∈ setup.support, ∀ key query, key.length = n → query.length = width input →
      BitString.binaryValue query < p input → digestWidth input ≤ (inner input key query).length) :
    let B input := pmac0DigestReductionAt n (p input) (ℓ input) (width input)
      (digestWidth input) (outWidth input) (outer input) (A input)
    let C input := hashThenPRFWordReductionAt (pmac0MaskKeyWidth (p input) n) (digestWidth input)
      (pmac0TaggedWordValid (p input) (ℓ input) (width input))
      (pmac0MaskWordHashOn p ℓ width input) (B input)
    Game.withSetup setup (fun input =>
      prfRealGameOn (fun _ => pmac0ResidueWordValid (p input) (width input))
        (inner input) (fun _ _ => C input) n) =
    Game.withSetup setup (fun input =>
      pmac0RealWordGame (fun _ => p input) (fun _ => ℓ input) (fun _ => width input)
        (fun _ => digestWidth input) (fun _ => outWidth input)
        (inner input) (outer input) (fun _ _ => A input) n) := by
  intro B C
  refine PMF.bind_congr_on_support _ _ _ fun input hinput => ?_
  rw [eval_prfRealGameOn_congr (valid' := fun _ word => word.length == width input)
      (queriesSatisfy_pmac0MaskReductionAt_guard (ℓ := ℓ input) n (digestWidth input)
        (B input) (hfit input hinput)),
    eval_prfRealGameOn_length_eq]
  simpa only [prfRealGame, C, B, pmac0DigestReduction, run_hashThenPRFWordReductionAt,
      run_hashThenPRFWordReduction_capped, pmac0MaskWordHash, pmac0MaskWordHashOn] using
    eval_prfRealGame_pmac0InnerReduction (p := fun _ => p input) (ℓ := fun _ => ℓ input)
      (width := fun _ => width input) (digestWidth := fun _ => digestWidth input)
      (outWidth := fun _ => outWidth input) (inner input) (outer input)
      (fun _ _ => A input) n (hfit input hinput) (hinner input hinput)

end

/-! ## The PMAC0 outer challenger games -/

section

open Cslib.Probability
open scoped ENNReal NNReal

/-- The real outer challenger reproduces the lazy ideal inner experiment. In both games
the outer key is sampled independently, the inner table is shared across valid messages,
and malformed messages get the empty reply. -/
theorem eval_prfRealGame_pmac0OuterReduction (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (outer : List Bool → List Bool → List Bool) (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfRealGame digestWidth outer
      (pmac0OuterReduction p ℓ width digestWidth outWidth A) n) =
      (ProbComp.eval (hashThenPRFWordIdealRun digestWidth
        (fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k))
        (pmac0DigestReduction p ℓ width digestWidth outWidth outer A) (n, []))).map Prod.fst := by
  have hguard :
      ((pmac0DigestReduction p ℓ width digestWidth outWidth outer A n []).runState
        fun req => memoize (fun _ => BitString.sampleList (digestWidth n)) req.2).run [] =
      hashThenPRFWordIdealRun digestWidth
        (fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k))
        (pmac0DigestReduction p ℓ width digestWidth outWidth outer A) (n, []) :=
    congrArg (·.run []) (runState_cachedSamplerOracle_congr (valid := fun _ => true)
      (BitString.sampleList (digestWidth n))
      ((queriesSatisfy_pmac0DigestReduction_tagged p ℓ width digestWidth outWidth outer A n
        []).mono fun _ h => h.1.symm))
  rw [← hguard, ← ProbComp.eval_map]
  congr 1
  simp only [prfRealGame, runState_pmac0DigestReduction, StateT.run_bind, StateT.run_lift,
    map_bind, bind_assoc, pure_bind]
  congr 1 with key
  rw [run_pmac0OuterReduction p ℓ width digestWidth outWidth A n []
    (fun digest => pure (prfOracle outer (digestWidth n) key digest))]
  congr 3 with request cache

/-- After sampling the public descriptor, switching the inner challenger to a shared
random table gives the real outer challenge for the same descriptor and test. -/
theorem withSetup_idealInner_eq_realOuter {α : Type}
    (setup : PMF α) (n : ℕ) (p ℓ width digestWidth outWidth : α → ℕ)
    (outer : α → List Bool → List Bool → List Bool) (A : α → FunctionOracleComp Unit Bool) :
    Game.withSetup setup (fun input =>
      Prod.fst <$> hashThenPRFWordIdealRun (fun _ => digestWidth input)
        (fun _ => pmac0TaggedWordValid (p input) (ℓ input) (width input))
        (fun _ _ =>
          pmac0DigestReductionAt n (p input) (ℓ input) (width input) (digestWidth input)
            (outWidth input) (outer input) (A input))
        (n, [])) =
    Game.withSetup setup (fun input =>
      prfRealGame (fun _ => digestWidth input) (outer input)
        (fun _ _ => pmac0OuterReductionAt (p input) (ℓ input) (width input) (digestWidth input)
          (outWidth input) (A input)) n) := by
  unfold Game.withSetup
  refine PMF.bind_congr_on_support _ _ _ fun input _ => ?_
  simpa only [ProbComp.eval_map, hashThenPRFWordIdealRun, prfRealGame, pmac0DigestReduction,
    pmac0OuterReduction] using
    (eval_prfRealGame_pmac0OuterReduction (fun _ => p input) (fun _ => ℓ input)
      (fun _ => width input) (fun _ => digestWidth input) (fun _ => outWidth input)
      (outer input) (fun _ _ => A input) n).symm

/-- The ideal outer experiment first chooses an independent tagged inner table and
a uniform function on digests. It evaluates the composed table on each valid message
and returns the empty word on malformed messages. -/
theorem eval_prfIdealGame_pmac0OuterReduction (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (A : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prfIdealGame digestWidth outWidth
      (pmac0OuterReduction p ℓ width digestWidth outWidth A) n) =
      (PMF.uniformOfFintype (BitString (ℓ n + width n) → BitString (digestWidth n))).bind
        fun innerTable =>
          (PMF.uniformOfFintype (BitString (digestWidth n) → BitString (outWidth n))).bind
            fun outerTable => ProbComp.eval ((A n []).run fun q =>
              pure (if pmac0MessageWordValid (p n) (ℓ n) (width n) q.2 then
                List.ofFn (outerTable (pmac0DigestFromTable (ℓ n) (width n) innerTable q.2))
                else [])) := by
  let reply (table : BitString (digestWidth n) → BitString (outWidth n)) :=
    randomFunctionOracle (digestWidth n) table
  have hlaw (table : BitString (digestWidth n) → BitString (outWidth n)) :
      ProbComp.eval ((pmac0OuterReduction p ℓ width digestWidth outWidth A n []).run
        fun q => pure (reply table q.2)) =
      ProbComp.eval (prfIdealGame (fun k => ℓ k + width k) digestWidth
        (pmac0DigestReduction p ℓ width digestWidth outWidth (fun _ => reply table) A) n) := by
    have hreal := eval_prfRealGame_pmac0OuterReduction p ℓ width digestWidth outWidth
      (fun _ => reply table) A n
    rw [eval_pmac0DigestReduction_idealRun, prfRealGame, ProbComp.eval_bind] at hreal
    have hreply (key query : List Bool) :
        prfOracle (fun _ => reply table) (digestWidth n) key query = reply table query := by
      by_cases h : query.length = digestWidth n <;>
        simp [prfOracle, reply, randomFunctionOracle, h]
    simpa only [hreply, PMF.bind_const] using hreal
  simp only [prfIdealGame, ProbComp.eval_uniform, pmf_norm]
  pmf_swap with table
  rw [hlaw table, prfIdealGame]
  simp only [ProbComp.eval_uniform, run_pmac0DigestReduction_randomFunctionOracle, reply,
    take_randomFunctionOracle_ofFn, PMF.bind_const, pmf_norm]

/-- Replacing the ideal outer experiment by a uniform function on the valid messages
costs at most one digest-collision probability per unordered pair of queries. The bound
counts raw queries, and the ideal run caches only distinct valid messages. -/
theorem advantage_prfIdealGame_pmac0OuterReduction_le (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (A : OracleDistinguisher) (n Q : ℕ) (hQ : (A n []).IsQueryBounded Q) :
    (Game.advantage
      (ProbComp.eval (prfIdealGame digestWidth outWidth
        (pmac0OuterReduction p ℓ width digestWidth outWidth A) n))
      ((ProbComp.eval (hashThenPRFWordIdealRun outWidth
        (fun k => pmac0MessageWordValid (p k) (ℓ k) (width k)) A (n, []))).map Prod.fst) :
        ℝ≥0∞) ≤ (Q.choose 2 : ℕ) / (Fintype.card (BitString (digestWidth n)) : ℝ≥0∞) := by
  let valid := fun k => pmac0MessageWordValid (p k) (ℓ k) (width k)
  let ε : ℝ≥0 := (Fintype.card (BitString (digestWidth n)) : ℝ≥0)⁻¹
  have εne : (Fintype.card (BitString (digestWidth n)) : ℝ≥0) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eval_prfIdealGame_pmac0OuterReduction]
  refine (advantage_hashThenRandomFunctionWord_le_multiQuery valid
    (fun _ d => pmac0DigestFromTable (digestWidth := digestWidth d) (ℓ d) (width d)) A n).trans ?_
  rw [← Game.coe_succProbability_ennreal]
  have hbound := UHF.succProbability_multiQueryGame_le_of_isUniversalHash (fun k => pure k)
    (fun k _ => valid k)
    (fun _ d => pmac0DigestFromTable (digestWidth := digestWidth d) (ℓ d) (width d))
    (fun x => hashThenPRFWordIdealQueries outWidth valid A (x.1, [])) n (Q := Q) (ε := ε)
    (fun d hd m m' hne hm hm' => by
      have hd' : d = n := by simpa using hd
      subst d
      have hv {w} (hw : valid n w = true) := (Bool.and_eq_true _ _ ▸ hw).1
      simpa only [ε, ENNReal.coe_inv εne, ENNReal.coe_natCast] using
        isUniversalHash_pmac0DigestFromTable (ℓ n) (width n) (digestWidth n)
          ⟨m, hv hm⟩ ⟨m', hv hm'⟩ (fun h => hne (congrArg Subtype.val h)))
    (fun _ _ _ hs => length_le_of_mem_support_hashThenPRFWordIdealQueries hQ hs)
  simpa only [ε, ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv εne, div_eq_mul_inv]
    using ENNReal.coe_le_coe.mpr hbound

/-- The collision term for the sampled-setup ideal-outer game is the expectation of
the descriptor's unordered-pair term divided by its digest range size. Both games
pass the same sampled descriptor to the test. The query bound may depend on that
descriptor and is required on the support of the setup law. -/
theorem advantage_withSetup_prfIdealGame_pmac0OuterReductionAt_le {α : Type}
    (setup : PMF α) (n : ℕ) (p ℓ width digestWidth outWidth Q : α → ℕ)
    (A : α → FunctionOracleComp Unit Bool)
    (hQ : ∀ input ∈ setup.support, (A input).IsQueryBounded (Q input)) :
    (Game.advantage
      (Game.withSetup setup (fun input =>
        prfIdealGame (fun _ => digestWidth input) (fun _ => outWidth input)
          (fun _ _ => pmac0OuterReductionAt (p input) (ℓ input) (width input) (digestWidth input)
            (outWidth input) (A input)) n))
      (Game.withSetup setup (fun input =>
        Prod.fst <$> hashThenPRFWordIdealRun (fun _ => outWidth input)
          (fun _ => pmac0MessageWordValid (p input) (ℓ input) (width input))
          (fun _ _ => A input) (n, []))) : ℝ≥0∞) ≤
      ∑' input, setup input *
        (((Q input).choose 2 : ℕ) / (Fintype.card (BitString (digestWidth input)) : ℝ≥0∞)) := by
  unfold Game.withSetup
  refine (Game.coe_advantage_bind_le_tsum setup _ _).trans ?_
  refine Probability.PMF.tsum_mul_mono_support setup fun input hinput => ?_
  simpa only [ProbComp.eval_map, prfIdealGame, pmac0OuterReduction] using
    advantage_prfIdealGame_pmac0OuterReduction_le (fun _ => p input) (fun _ => ℓ input)
      (fun _ => width input) (fun _ => digestWidth input) (fun _ => outWidth input)
      (fun _ _ => A input) n (Q input) (hQ input hinput)

end

/-! ## Multi-query bound for the PMAC0 inner mask -/

section

open Cslib.Probability
open scoped ENNReal NNReal

/-- At a prime modulus and a cap at most the modulus, the tagged word batch game has the
exact unordered-pair term plus one fair-bit sampling error. The binary residue fits in
the declared width. -/
theorem pmac0Mask_multiQueryGame_le (p ℓ width : ℕ → ℕ) (n Q : ℕ) [Fact (p n).Prime]
    (hcap : ℓ n ≤ p n) (hfit : p n ≤ 2 ^ width n) (guess : ProbComp (List (List Bool)))
    (hQ : ∀ ms ∈ (ProbComp.eval guess).support, ms.length ≤ Q) :
    UHF.multiQueryGame pure (fun k _ => pmac0TaggedWordValid (p k) (ℓ k) (width k))
      (hashThenPRFWordHash (fun k => pmac0MaskKeyWidth (p k) k) width
        (pmac0MaskWordHash p ℓ width)) (fun _ => guess) n true ≤
      ((Q.choose 2 : ℕ) : ℝ≥0∞) / p n + 1 / 2 ^ n := by
  let : NeZero (p n) := ⟨(Fact.out : (p n).Prime).ne_zero⟩
  have hp := (Fact.out : (p n).Prime).pos
  let hash (mask : ZMod (p n)) (word : List Bool) :=
    BitString.ofList (width n) (pmac0MaskedWord ⟨p n, ℓ n, width n, mask.val, word⟩)
  have hmask := (closeTo_uniform_pmac0MaskKey (p n) n).symm
  simp only [BitString.eval_sampleList, BitString.uniformList, PMF.map_comp,
    Function.comp_def] at hmask
  have hclose : CloseTo
      (UHF.multiQueryGame pure (fun k _ => pmac0TaggedWordValid (p k) (ℓ k) (width k))
        (hashThenPRFWordHash (fun k => pmac0MaskKeyWidth (p k) k) width
          (pmac0MaskWordHash p ℓ width)) (fun _ => guess) n)
      (UHF.multiQueryGame pure (fun _ _ => pmac0TaggedWordValid (p n) (ℓ n) (width n))
        (fun _ _ => hash) (fun _ => guess) n) (1 / 2 ^ n) := by
    simp only [UHF.multiQueryGame, Game.withSetup_pure, ProbComp.eval_bind, ProbComp.eval_uniform,
      ProbComp.eval_pure]
    refine CloseTo.bind_right _ fun ms _ => ?_
    have hwin := hmask.bind_left fun mask => PMF.pure (decide (∃ m ∈ ms, ∃ m' ∈ ms,
      m ≠ m' ∧ pmac0TaggedWordValid (p n) (ℓ n) (width n) m = true ∧
      pmac0TaggedWordValid (p n) (ℓ n) (width n) m' = true ∧ hash mask m = hash mask m'))
    simp only [PMF.bind_map, Function.comp_def, ZMod.val_natCast, hash] at hwin
    simp only [hashThenPRFWordHash, pmac0MaskWordHash, pmac0MaskWordHashOn]
    convert hwin using 1
    congr 1
  have hcloseTrue := hclose {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at hcloseTrue
  refine hcloseTrue.trans (add_le_add ?_ le_rfl)
  have hp0 : (p n : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hbound := UHF.succProbability_multiQueryGame_le_of_isUniversalHash pure
    (fun _ _ => pmac0TaggedWordValid (p n) (ℓ n) (width n)) (fun _ _ => hash)
    (fun _ => guess) n (Q := Q) (ε := (p n : ℝ≥0)⁻¹) (fun _ _ m m' hne hm hm' => by
      rw [ENNReal.coe_inv hp0, ENNReal.coe_natCast, ← one_div]
      refine (PMF.toOuterMeasure_mono _ fun mask ⟨heq, _⟩ => BitString.ofList_injOn _
        (length_pmac0MaskedWord ⟨p n, ℓ n, width n, mask.val, m⟩ hp hfit)
        (length_pmac0MaskedWord ⟨p n, ℓ n, width n, mask.val, m'⟩ hp hfit) heq).trans
        (isUniversalHash_pmac0MaskedWord (p n) (ℓ n) (width n) hcap ⟨m, hm⟩ ⟨m', hm'⟩
          (fun h => hne (congrArg Subtype.val h))))
    (fun _ _ => hQ)
  rw [← Game.coe_succProbability_ennreal]
  simpa only [ENNReal.coe_mul, ENNReal.coe_natCast, ENNReal.coe_inv hp0, div_eq_mul_inv] using
    ENNReal.coe_le_coe.mpr hbound

/-- The inner hash-then-PRF switch for the encoded PMAC0 mask. The real game samples
independent mask and PRF keys. Both games reject noncanonical queries, and the
ideal game memoizes random replies to canonical requests. The modulus must fit the
declared width and the PRF replies on encoded residues must fit the cap at the tested level.
The explicit wrapper is certified by `isOraclePPT_pmac0MaskReduction`. -/
theorem advantage_pmac0MaskInner_le {p ℓ width outLen : ℕ → ℕ}
    (F : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n Q : ℕ) [Fact (p n).Prime]
    (hF : ∀ key query, key.length = n → query.length = width n →
      BitString.binaryValue query < p n → (F key query).length ≤ outLen n)
    (hcap : ℓ n ≤ p n) (hfit : p n ≤ 2 ^ width n)
    (hQ : (A n []).IsQueryBounded Q) :
    let valid := fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)
    let keyLen := fun k => pmac0MaskKeyWidth (p k) k
    let H := pmac0MaskWordHash p ℓ width
    let B := hashThenPRFWordReduction keyLen outLen valid H A
    (Game.advantage (ProbComp.eval (hashThenPRFWordRealGame keyLen valid H F A n))
      ((ProbComp.eval (hashThenPRFWordIdealRun outLen valid A (n, []))).map Prod.fst) : ℝ≥0∞) ≤
      (Game.advantage (ProbComp.eval (prfRealGame width F B n))
        (ProbComp.eval (prfIdealGame width outLen B n)) : ℝ≥0∞) +
        (((Q.choose 2 : ℕ) : ℝ≥0∞) / p n + 1 / 2 ^ n) := by
  intro valid keyLen H B
  have hImage (key word : List Bool) :=
    pmac0MaskWordHash_width_and_residue (ℓ := ℓ) hfit (Fact.out : (p n).Prime).pos key word
  have h := ENNReal.coe_le_coe.mpr (advantage_hashThenPRFWord_le_add_multiQuery
    (keyLen := keyLen) valid H F n (fun key word _ _ => (hImage key word).1)
    (fun key hashKey word hk _ _ => hF key _ hk (hImage hashKey word).1 (hImage hashKey word).2) A)
  rw [ENNReal.coe_add, Game.coe_succProbability_ennreal] at h
  have hq := pmac0Mask_multiQueryGame_le p ℓ width n Q hcap hfit
    (hashThenPRFWordIdealQueries outLen valid A (n, []))
    fun _ => length_le_of_mem_support_hashThenPRFWordIdealQueries hQ
  simp only [UHF.multiQueryGame] at h hq
  exact h.trans (add_le_add le_rfl hq)

private theorem advantage_prfIdealGame_pmac0MaskReduction_le
    (p ℓ width digestWidth outWidth : ℕ → ℕ)
    (outer : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n Q : ℕ) [Fact (p n).Prime]
    (hfit : p n ≤ 2 ^ width n) (hQ : (A n []).IsQueryBounded Q) :
    let B := pmac0DigestReduction p ℓ width digestWidth outWidth outer A
    let valid := fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)
    let keyLen := fun k => pmac0MaskKeyWidth (p k) k
    let H := pmac0MaskWordHash p ℓ width
    let C := hashThenPRFWordReduction keyLen digestWidth valid H B
    (Game.advantage (ProbComp.eval (prfIdealGame width digestWidth C n))
      ((ProbComp.eval (hashThenPRFWordIdealRun digestWidth valid B (n, []))).map Prod.fst) :
      ℝ≥0∞) ≤
      (((Q * ℓ n).choose 2 : ℕ) : ℝ≥0∞) / p n + 1 / 2 ^ n := by
  intro B valid keyLen H C
  by_cases hover : p n < ℓ n ∧ 0 < Q
  · exact (ENNReal.coe_le_one_iff.mpr (Game.advantage_le_one _ _)).trans
      ((one_le_pmac0MaskPairTerm_of_modulus_lt_cap (Fact.out : (p n).Prime).pos
        hover.1 hover.2).trans (le_add_right le_rfl))
  refine (advantage_prfIdealGame_hashThenPRFWordReduction_le valid H n
    (fun key word _ hword => (pmac0MaskWordHash_residue_of_tagged hfit key word hword).1)
    B).trans ?_
  have hlen (ms : List (List Bool)) := length_le_of_mem_support_hashThenPRFWordIdealQueries
    (outLen := digestWidth) (valid := valid) (A := B) (n := n) (aux := []) (ms := ms)
    (isQueryBounded_pmac0DigestReduction p ℓ width digestWidth outWidth outer hQ)
  by_cases hcap : ℓ n ≤ p n
  · simpa only [UHF.multiQueryGame, Game.withSetup_pure] using
      pmac0Mask_multiQueryGame_le p ℓ width n (Q * ℓ n) hcap hfit
        (hashThenPRFWordIdealQueries digestWidth valid B (n, [])) hlen
  have hzero : Q = 0 := Nat.eq_zero_of_not_pos fun h => hover ⟨Nat.lt_of_not_ge hcap, h⟩
  have hnone := UHF.succProbability_multiQueryGame_le_of_isUniversalHash pure
    (fun k _ => valid k) (hashThenPRFWordHash keyLen width H)
    (fun p => hashThenPRFWordIdealQueries digestWidth valid B (p.1, [])) n (Q := 0) (ε := 1)
    (fun _ _ _ _ _ _ _ => PMF.toOuterMeasure_le_one _ _)
    (fun _ _ ms hms => by simpa only [hzero, Nat.zero_mul] using hlen ms hms)
  refine le_trans ?_ zero_le
  simpa [Game.coe_succProbability_ennreal] using ENNReal.coe_le_coe.mpr hnone

/-- In the flat-word PMAC0 reduction, replacing the sampled affine mask and keyed inner
oracle by a uniform tagged table costs the inner PRF advantage plus the mask collision
and sampling losses. At most `Q` message queries produce at most `Q * ℓ n` tagged calls.
The compared games both run the same independently keyed outer evaluator.
Inner replies on encoded residues must supply the digest-width prefix. The bound covers
all block caps, including the over-cap case where either no queries occur or the pair
term already dominates the advantage. -/
theorem advantage_pmac0DigestInner_le
    {p ℓ width digestWidth outWidth : ℕ → ℕ}
    (inner outer : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n Q : ℕ) [Fact (p n).Prime]
    (hinner : ∀ key query, key.length = n → query.length = width n →
      BitString.binaryValue query < p n → digestWidth n ≤ (inner key query).length)
    (hfit : p n ≤ 2 ^ width n)
    (hQ : (A n []).IsQueryBounded Q) :
    let B := pmac0DigestReduction p ℓ width digestWidth outWidth outer A
    let valid := fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)
    let keyLen := fun k => pmac0MaskKeyWidth (p k) k
    let H := pmac0MaskWordHash p ℓ width
    let C := hashThenPRFWordReduction keyLen digestWidth valid H B
    (Game.advantage
      (ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner outer A n))
      (ProbComp.eval (prfIdealGame (fun k => ℓ k + width k) digestWidth B n)) : ℝ≥0∞) ≤
      (Game.advantage (ProbComp.eval (prfRealGame width inner C n))
        (ProbComp.eval (prfIdealGame width digestWidth C n)) : ℝ≥0∞) +
        ((((Q * ℓ n).choose 2 : ℕ) : ℝ≥0∞) / p n + 1 / 2 ^ n) := by
  intro B valid keyLen H C
  rw [← eval_prfRealGame_pmac0InnerReduction inner outer A n hfit hinner,
    ← eval_pmac0DigestReduction_idealRun p ℓ width digestWidth outWidth outer A n,
    ← Game.closeTo_iff_coe_advantage_le]
  exact (Game.closeTo_iff_coe_advantage_le.mpr le_rfl).trans
    (Game.closeTo_iff_coe_advantage_le.mpr
      (advantage_prfIdealGame_pmac0MaskReduction_le p ℓ width digestWidth outWidth outer A n Q
        hfit hQ))

end

/-! ## Quantitative PMAC0 comparison with sampled public parameters -/

section

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- At a fixed security level with sampled public parameters, PMAC0's word-game advantage
is bounded by the inner residue-domain and outer PRF advantages under the same setup law plus
the expected collision and mask-sampling losses. Each PRF advantage compares the games after
averaging over the sampled descriptor. The query bound may depend on the descriptor.
For a block cap above the modulus, either the query budget is zero or the mask-collision
term already bounds the advantage of the inner switch. -/
theorem advantage_withSetup_pmac0RealWordGame_le {α : Type}
    (setup : PMF α) (n : ℕ) (p ℓ width digestWidth outWidth Q : α → ℕ)
    (inner outer : α → List Bool → List Bool → List Bool) (A : α → FunctionOracleComp Unit Bool)
    (hprime : ∀ input ∈ setup.support, (p input).Prime)
    (hfit : ∀ input ∈ setup.support, p input ≤ 2 ^ width input)
    (hinner : ∀ input ∈ setup.support, ∀ key query, key.length = n → query.length = width input →
      BitString.binaryValue query < p input → digestWidth input ≤ (inner input key query).length)
    (hQ : ∀ input ∈ setup.support, (A input).IsQueryBounded (Q input)) :
    let digestTest input := pmac0DigestReductionAt n (p input) (ℓ input) (width input)
      (digestWidth input) (outWidth input) (outer input) (A input)
    let innerTest input := hashThenPRFWordReductionAt (pmac0MaskKeyWidth (p input) n)
      (digestWidth input) (pmac0TaggedWordValid (p input) (ℓ input) (width input))
      (pmac0MaskWordHashOn p ℓ width input) (digestTest input)
    let outerTest input := pmac0OuterReductionAt (p input) (ℓ input) (width input)
      (digestWidth input) (outWidth input) (A input)
    let realGame := Game.withSetup setup (fun input =>
      pmac0RealWordGame (fun _ => p input) (fun _ => ℓ input) (fun _ => width input)
        (fun _ => digestWidth input) (fun _ => outWidth input)
        (inner input) (outer input) (fun _ _ => A input) n)
    let idealGame := Game.withSetup setup (fun input =>
      Prod.fst <$> hashThenPRFWordIdealRun (fun _ => outWidth input)
        (fun _ => pmac0MessageWordValid (p input) (ℓ input) (width input))
        (fun _ _ => A input) (n, []))
    let innerReal := Game.withSetup setup (fun input =>
      prfRealGameOn (fun _ => pmac0ResidueWordValid (p input) (width input))
        (inner input) (fun _ _ => innerTest input) n)
    let innerIdeal := Game.withSetup setup (fun input =>
      prfIdealGameOn (fun _ => pmac0ResidueWordValid (p input) (width input))
        (fun _ => digestWidth input) (fun _ _ => innerTest input) n)
    let outerReal := Game.withSetup setup (fun input =>
      prfRealGame (fun _ => digestWidth input) (outer input) (fun _ _ => outerTest input) n)
    let outerIdeal := Game.withSetup setup (fun input =>
      prfIdealGame (fun _ => digestWidth input) (fun _ => outWidth input)
        (fun _ _ => outerTest input) n)
    (Game.advantage realGame idealGame : ℝ≥0∞) ≤
      (Game.advantage innerReal innerIdeal : ℝ≥0∞) + (Game.advantage outerReal outerIdeal : ℝ≥0∞) +
      (∑' input, setup input *
        ((((Q input * ℓ input).choose 2 : ℕ) : ℝ≥0∞) / p input + 1 / 2 ^ n)) +
      ∑' input, setup input *
        (((Q input).choose 2 : ℕ) / (Fintype.card (BitString (digestWidth input)) : ℝ≥0∞)) := by
  intro digestTest innerTest outerTest realGame idealGame innerReal innerIdeal outerReal outerIdeal
  rw [← (show innerReal = realGame from withSetup_realPRF_eq_pmac0RealWordGame
    setup n p ℓ width digestWidth outWidth inner outer A hfit hinner)]
  have hmask : (Game.advantage innerIdeal outerReal : ℝ≥0∞) ≤
      ∑' input, setup input *
        ((((Q input * ℓ input).choose 2 : ℕ) : ℝ≥0∞) / p input + 1 / 2 ^ n) := by
    rw [show outerReal = _ from (withSetup_idealInner_eq_realOuter
      setup n p ℓ width digestWidth outWidth outer A).symm]
    refine (Game.coe_advantage_bind_le_tsum setup _ _).trans
      (Probability.PMF.tsum_mul_mono_support setup fun input hinput => ?_)
    let : Fact (p input).Prime := ⟨hprime input hinput⟩
    rw [eval_prfIdealGameOn_congr (valid' := fun _ word => word.length == width input)
      (queriesSatisfy_pmac0MaskReductionAt_guard (ℓ := ℓ input) n (digestWidth input)
        (digestTest input) (hfit input hinput)), eval_prfIdealGameOn_length_eq]
    simpa only [ProbComp.eval_map, prfIdealGame, hashThenPRFWordIdealRun, innerTest, digestTest,
      run_hashThenPRFWordReduction_capped, run_hashThenPRFWordReductionAt, pmac0DigestReduction,
      pmac0MaskWordHash, pmac0MaskWordHashOn] using
      advantage_prfIdealGame_pmac0MaskReduction_le (fun _ => p input) (fun _ => ℓ input)
        (fun _ => width input) (fun _ => digestWidth input) (fun _ => outWidth input)
        (outer input) (fun _ _ => A input) n (Q input) (hfit input hinput) (hQ input hinput)
  have hdigest := advantage_withSetup_prfIdealGame_pmac0OuterReductionAt_le
    setup n p ℓ width digestWidth outWidth Q A hQ
  rw [← Game.closeTo_iff_coe_advantage_le] at hmask hdigest ⊢
  game_trans [innerIdeal, outerReal, outerIdeal] using
    [Game.closeTo_iff_coe_advantage_le.mpr le_rfl, hmask,
      Game.closeTo_iff_coe_advantage_le.mpr le_rfl, hdigest]

/-- A randomized-setup word-model step toward [BonehShoup2023], v0.6, Theorem 6.11.
The component PRF assumptions are over joint games with the same public setup law. The
encoded descriptors on its support have polynomially bounded length. Each descriptor controls
the query domains and reply widths. Each keyed evaluator takes the level, the descriptor,
a key and a query. The inner domain is the fixed-width encoding of residues. The reduction
reads the digest-width prefix of each reply and pads short replies with zeros. The two PRF keys
are independent uniform `n`-bit words.
The real PMAC0 game uses the bounded fair-bit mask sampler. The lower bounds on modulus and
digest size hold throughout the setup support. The test receives the framed unary level
followed by the descriptor encoding. A strict PPT sampler gives the support-length bound
by `IsPPTOn.length_le`. -/
theorem pmac0Word_indistinguishable_withSetup_of_componentPRF {α : Type}
    {enc : α ↪ List Bool} {setup : ℕ → PMF α}
    (hsetupLength : ∃ c d : ℕ, ∀ n input, input ∈ (setup n).support →
      (enc input).length ≤ c * (n + 1) ^ d)
    {p ℓ width digestWidth outWidth : ℕ × α → ℕ}
    {inner outer : ℕ × α → List Bool → List Bool → List Bool}
    (hp : ComputableInPolyTime p (encProd encUnary enc) encNat)
    (hℓ : ComputableInPolyTime ℓ (encProd encUnary enc) encUnary)
    (hw : ComputableInPolyTime width (encProd encUnary enc) encUnary)
    (hd : ComputableInPolyTime digestWidth (encProd encUnary enc) encUnary)
    (ho : ComputableInPolyTime outWidth (encProd encUnary enc) encUnary)
    (houter : ComputableInPolyTime (fun (input, key, query) => outer input key query)
      (encKeyedWordInput (encProd encUnary enc)) encBits)
    (hprime : ∀ n input, input ∈ (setup n).support → (p (n, input)).Prime)
    (hfit : ∀ n input, input ∈ (setup n).support → p (n, input) ≤ 2 ^ width (n, input))
    (modulusFloor digestFloor : ℕ → ℕ)
    (hpPos : ∀ n, 0 < modulusFloor n) (hdPos : ∀ n, 0 < digestFloor n)
    (hpNeg : Negligible fun n => (modulusFloor n : ℝ≥0)⁻¹)
    (hdNeg : Negligible fun n => (digestFloor n : ℝ≥0)⁻¹)
    (hpFloor : ∀ n input, input ∈ (setup n).support → modulusFloor n ≤ p (n, input))
    (hdFloor : ∀ n input, input ∈ (setup n).support →
      digestFloor n ≤ Fintype.card (BitString (digestWidth (n, input))))
    (hInnerPRF : Game.Indistinguishable
      (fun B n => Game.withSetup (setup n) fun input =>
        prfRealGameOn (fun _ => pmac0ResidueWordValid (p (n, input)) (width (n, input)))
          (inner (n, input)) (fun _ _ => B (n, input)) n)
      (fun B n => Game.withSetup (setup n) fun input =>
        prfIdealGameOn (fun _ => pmac0ResidueWordValid (p (n, input)) (width (n, input)))
          (fun _ => digestWidth (n, input)) (fun _ _ => B (n, input)) n)
      (IsOraclePPTOn (encProd encUnary enc) encBool))
    (hOuterPRF : Game.Indistinguishable
      (fun C n => Game.withSetup (setup n) fun input =>
        prfRealGame (fun _ => digestWidth (n, input)) (outer (n, input))
          (fun _ _ => C (n, input)) n)
      (fun C n => Game.withSetup (setup n) fun input =>
        prfIdealGame (fun _ => digestWidth (n, input)) (fun _ => outWidth (n, input))
          (fun _ _ => C (n, input)) n)
      (IsOraclePPTOn (encProd encUnary enc) encBool)) :
    Game.Indistinguishable
      (fun A n => Game.withSetup (setup n) fun input =>
        pmac0RealWordGame (fun _ => p (n, input)) (fun _ => ℓ (n, input))
          (fun _ => width (n, input))
          (fun _ => digestWidth (n, input)) (fun _ => outWidth (n, input))
          (inner (n, input)) (outer (n, input))
          (fun _ _ => A (n, input)) n)
      (fun A n => Game.withSetup (setup n) fun input =>
        Prod.fst <$> hashThenPRFWordIdealRun (fun _ => outWidth (n, input))
          (fun _ => pmac0MessageWordValid (p (n, input)) (ℓ (n, input)) (width (n, input)))
          (fun _ _ => A (n, input)) (n, []))
      (IsOraclePPTOn (encProd encUnary enc) encBool) := by
  intro A hA
  obtain ⟨c, d, hlength⟩ := hsetupLength
  let m n := 2 * n + 1 + c * (n + 1) ^ d
  have hlen n i (hs : i ∈ (setup n).support) : (encProd encUnary enc (n, i)).length ≤ m n := by
    simpa [m, length_encProd, encUnary_apply] using Nat.add_le_add_left (hlength n i hs) (2 * n + 1)
  obtain ⟨Q, _, hQpoly, hqueries⟩ := hA.exists_computable_queryBound Prod.fst
    (by fun_prop : PolynomiallyBounded fun n => 2 * n + 1 + c * (n + 1) ^ d)
  obtain ⟨cℓ, dℓ, hcap⟩ := hℓ.polyBounded_length.exists_le
  have hblk n i (hs : i ∈ (setup n).support) : ℓ (n, i) ≤ cℓ * (m n + 1) ^ dℓ := by
    simpa only [encUnary_apply, List.length_replicate] using (hcap (n, i)).trans
      (Nat.mul_le_mul_left cℓ (Nat.pow_le_pow_left (Nat.add_le_add_right (hlen n i hs) 1) dℓ))
  let pad w r := (r ++ List.replicate w false).take w
  have hpad w r : pad w r = _ := (BitString.ofFn_ofList_eq_take w r).symm
  let read x (r : List Bool) := pad (digestWidth x) (r.take (digestWidth x))
  let v x := pmac0ResidueWordValid (p x) (width x)
  let B x := hashThenPRFWordReductionAt (pmac0MaskKeyWidth (p x) x.1) (digestWidth x)
    (pmac0TaggedWordValid (p x) (ℓ x) (width x)) (pmac0MaskWordHashOn p ℓ width x)
    (pmac0DigestReductionAt x.1 (p x) (ℓ x) (width x) (digestWidth x) (outWidth x) (outer x) (A x))
  let B' x := ProbOracleComp.simulate (precomposeFunctionOracleQuery (v x) id (read x) ·) (B x)
  have _ := hInnerPRF B' <| by
    have _ := isOraclePPTOn_pmac0InnerReductionOn (.fst _ _) hp hℓ hw hd ho houter hA
    simp only [B', B, v, precomposeFunctionOracleQuery, id_eq, read, ← Functor.map_map]
    realize_oracle_ppt [pad, pmac0ResidueWordValid]
  have _ := hOuterPRF _ (isOraclePPTOn_pmac0OuterReductionOn hp hℓ hw hd ho hA)
  have hle (n : ℕ) := by
    let inner' i k w := pad (digestWidth (n, i)) (inner (n, i) k w)
    have hbound := advantage_withSetup_pmac0RealWordGame_le (setup n) n (p ⟨n, ·⟩) (ℓ ⟨n, ·⟩)
      (width ⟨n, ·⟩) (digestWidth ⟨n, ·⟩) (outWidth ⟨n, ·⟩) (fun _ => Q n) inner' (outer ⟨n, ·⟩)
      (A ⟨n, ·⟩) (hprime n) (hfit n) (fun _ _ _ _ _ _ _ => by simp [inner', hpad])
      fun i hs => (hqueries (n, i) (hlen n i hs)).1
    have hreal i : (prfRealGameOn (fun _ => v (n, i)) (inner' i) (fun _ _ => B (n, i)) n).eval =
        (prfRealGameOn (fun _ => v (n, i)) (inner (n, i)) (fun _ _ => B' (n, i)) n).eval := by
      simp only [prfRealGameOn, B', ProbComp.eval_bind, ProbOracleComp.run_simulate]
      congr 1 with key
      congr 3 with req
      by_cases h : v (n, i) req.2 = true <;> simp [v, precomposeFunctionOracleQuery, prfOracleOn,
        inner', read, h, hpad, BitString.ofList_take]
    have hideal i := eval_prfIdealGameOn_injective_precomposition (n := n)
      (valid := fun _ => v (n, i)) (targetValid := fun _ => v (n, i)) (encode := fun _ => id)
      (outLen := fun _ => digestWidth (n, i)) (read := fun _ => read (n, i)) (Set.injOn_id _)
      (fun _ h => h) (fun r h => by
        simpa only [read, hpad, BitString.ofList_take] using BitString.ofFn_ofList h)
      (fun _ _ => B (n, i))
    have hpadGame {p ℓ w d o f g A k} : pmac0RealWordGame p ℓ w d o
        (fun x y => pad (d k) (f x y)) g A k = pmac0RealWordGame p ℓ w d o f g A k := by
      simp only [pmac0RealWordGame, pmac0WordEval_eq_table, hpad, BitString.ofList_ofFn]
    have hEq {f g : α → ProbComp Bool} (h : ∀ i, (f i).eval = (g i).eval) :
        Game.withSetup (setup n) f = Game.withSetup (setup n) g := congrArg (PMF.bind _) (funext h)
    simp only [v, B, inner'] at hreal hideal
    simp only [inner', hpadGame, show pmac0MaskWordHashOn (p ⟨n, ·⟩) (ℓ ⟨n, ·⟩) (width ⟨n, ·⟩) =
      fun i => pmac0MaskWordHashOn p ℓ width (n, i) from rfl, hEq hreal, hEq hideal] at hbound
    replace hbound := hbound.trans (add_le_add (add_le_add le_rfl
      (PMF.tsum_mul_le_of_support _ fun i hi => add_le_add (ENNReal.div_le_div (Nat.cast_le.mpr
        (Nat.choose_le_choose 2 (Nat.mul_le_mul_left _ (hblk n i hi))))
        (Nat.cast_le.mpr (hpFloor n i hi))) le_rfl)) (PMF.tsum_mul_le_of_support _ fun i hi =>
        ENNReal.div_le_div le_rfl (Nat.cast_le.mpr (hdFloor n i hi))))
    have ⟨_, _⟩ : modulusFloor n ≠ 0 ∧ digestFloor n ≠ 0 := ⟨(hpPos n).ne', (hdPos n).ne'⟩
    ennreal_to_nnreal at hbound
    exact hbound
  negligible using hle

end

/-! ## Uniform PMAC0 word security -/

section

open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-- A pointwise word-game bound toward (6.28) of [BonehShoup2023], v0.6, §6.11.
The inner and outer PRF advantages are measured on the explicit reductions. The encoded
mask draws fair bits, with one additional `2⁻ⁿ` term for the sampling error. The inner
collision term counts pairs of tagged calls and the outer term counts pairs of messages.
The inner replies on encoded residues supply at least the digest-width prefix. -/
theorem advantage_pmac0RealWordGame_le {p ℓ width digestWidth outWidth : ℕ → ℕ}
    (inner outer : List Bool → List Bool → List Bool)
    (A : OracleDistinguisher) (n Q : ℕ) [Fact (p n).Prime]
    (hinner : ∀ key query, key.length = n → query.length = width n →
      BitString.binaryValue query < p n → digestWidth n ≤ (inner key query).length)
    (hfit : p n ≤ 2 ^ width n) (hQ : (A n []).IsQueryBounded Q) :
    let innerTest := hashThenPRFWordReduction (fun k => pmac0MaskKeyWidth (p k) k) digestWidth
      (fun k => pmac0TaggedWordValid (p k) (ℓ k) (width k)) (pmac0MaskWordHash p ℓ width)
      (pmac0DigestReduction p ℓ width digestWidth outWidth outer A)
    let outerTest := pmac0OuterReduction p ℓ width digestWidth outWidth A
    (Game.advantage
      (ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner outer A n))
      ((ProbComp.eval (hashThenPRFWordIdealRun outWidth
        (fun k => pmac0MessageWordValid (p k) (ℓ k) (width k)) A (n, []))).map Prod.fst) :
        ℝ≥0∞) ≤
      (Game.advantage (ProbComp.eval (prfRealGame width inner innerTest n))
        (ProbComp.eval (prfIdealGame width digestWidth innerTest n)) : ℝ≥0∞) +
      (Game.advantage (ProbComp.eval (prfRealGame digestWidth outer outerTest n))
        (ProbComp.eval (prfIdealGame digestWidth outWidth outerTest n)) : ℝ≥0∞) +
      (((Q * ℓ n).choose 2 : ℕ) : ℝ≥0∞) / p n + 1 / 2 ^ n +
      (Q.choose 2 : ℕ) / (Fintype.card (BitString (digestWidth n)) : ℝ≥0∞) := by
  intro innerTest outerTest
  have hInner := advantage_pmac0DigestInner_le (p := p) (ℓ := ℓ) (width := width)
    (digestWidth := digestWidth) (outWidth := outWidth) inner outer A n Q hinner hfit hQ
  dsimp only at hInner
  rw [← eval_pmac0DigestReduction_idealRun, ← eval_prfRealGame_pmac0OuterReduction] at hInner
  have hOuter :=
    advantage_prfIdealGame_pmac0OuterReduction_le p ℓ width digestWidth outWidth A n Q hQ
  rw [← Game.closeTo_iff_coe_advantage_le] at hInner hOuter ⊢
  game_trans using [hInner, Game.closeTo_iff_coe_advantage_le.mpr le_rfl, hOuter]

/-- The deterministically scheduled strict oracle-PPT word-game specialization of
[BonehShoup2023], v0.6, §6.11, Theorem 6.11, printed p. 244.

From the unary security parameter, deterministic polynomial-time schedules compute the
prime in binary and the block cap and encoding width in unary. The public system parameters
of Definitions 2.9 and 4.4 also permit randomized setup. Tests here are strict oracle-PPT
and start with empty auxiliary input. The book's efficient-adversary notion uses the
probabilistic running-time bound of Definition 2.8.

The inner PRF takes fixed-width encodings of `ZMod (p n)`. Its digest words give the full
input domain of the outer PRF. Both use independent uniform `n`-bit keys. The modulus and
digest range have negligible reciprocals. The game admits the empty message and returns the
empty word on malformed requests. Its bounded fair-bit mask sampler reduces the sample modulo
`p n`, with a negligible sampling error compared with the source's uniform residue. -/
theorem pmac0Word_indistinguishable
    {p ℓ width digestWidth outWidth : ℕ → ℕ}
    {inner outer : List Bool → List Bool → List Bool}
    (hp : ComputableInPolyTime p encUnary encNat)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hprime : ∀ n, (p n).Prime) (hfit : ∀ n, p n ≤ 2 ^ width n)
    (hPrimeSize : Negligible (fun n => (p n : ℝ≥0)⁻¹))
    (hDigestSize : Negligible (fun n => (Fintype.card (BitString (digestWidth n)) : ℝ≥0)⁻¹))
    (hInnerPRF : PseudorandomFunctionOn (fun n => pmac0ResidueWordValid (p n) (width n))
      digestWidth inner)
    (hOuterPRF : PseudorandomFunctionOver digestWidth outWidth outer) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval (pmac0RealWordGame p ℓ width digestWidth outWidth inner outer A n))
      (fun A n => (ProbComp.eval (hashThenPRFWordIdealRun outWidth
        (fun k => pmac0MessageWordValid (p k) (ℓ k) (width k)) A (n, []))).map Prod.fst)
      (IsOraclePPT encBool) := by
  have hdigest : ComputableInPolyTime digestWidth encUnary encUnary := by
    refine prfOutLen_polyTime_of_query hInnerPRF.polyTime
      ((ComputableInPolyTime.bitsReplicate false).comp hwidth) fun n => ?_
    simpa only [Function.comp_apply, List.length_replicate] using
      hInnerPRF.length_eq (List.replicate n false) (List.replicate (width n) false) (by
        simp [pmac0ResidueWordValid, BitString.binaryValue_replicate_false, (hprime n).pos])
  have hout := hOuterPRF.outLen_polyTime hdigest
  have _ := hOuterPRF.polyTime
  have hSec := pmac0Word_indistinguishable_withSetup_of_componentPRF
    (enc := encFinEnum Unit) (setup := fun _ => PMF.pure ())
    ⟨(encFinEnum Unit ()).length, 0, fun _ _ _ => by simp⟩
    (p := fun x => p x.1) (ℓ := fun x => ℓ x.1) (width := fun x => width x.1)
    (digestWidth := fun x => digestWidth x.1) (outWidth := fun x => outWidth x.1)
    (inner := fun _ => inner) (outer := fun _ => outer)
    (by polytime) (by polytime) (by polytime) (by polytime) (by polytime) (by polytime)
    (fun n _ _ => hprime n) (fun n _ _ => hfit n) p
    (fun n => Fintype.card (BitString (digestWidth n))) (fun n => (hprime n).pos)
    (fun _ => Fintype.card_pos) hPrimeSize hDigestSize (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun B hB => by
      simpa only [Game.withSetup_pure, prfRealGameOn, prfIdealGameOn] using
        hInnerPRF.secure (fun n _ => B (n, ())) (by realize_ppt))
    (fun C hC => by
      simpa only [Game.withSetup_pure, prfRealGame, prfIdealGame] using
        hOuterPRF.secure (fun n _ => C (n, ())) (by realize_ppt))
  intro A hA
  simpa only [Game.withSetup_pure, ProbComp.eval_map, pmac0RealWordGame, pmac0WordEval,
      pmac0MaskWordHash, pmac0MaskWordHashOn, hashThenPRFWordIdealRun] using
    hSec (fun x => A x.1 []) (by realize_ppt)

end

end Cslib.Crypto.PRF
