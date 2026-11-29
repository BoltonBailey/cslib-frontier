/-
Copyright (c) 2026 Samuel Schlesinger, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Cascade.AdjacentPRF
public import CslibFrontier.Crypto.Primitives.UHF.PrefixFreePRF
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Crypto.Negligible.Dyadic

/-!
# Cascade as a multi-query universal hash

Appending one fresh block to each candidate hash input gives a prefix-free batch
and preserves every collision. The cascade reduction then compares that batch against
the base PRF. The loss is the query budget times the extended block cap, plus the
ideal birthday term.

## Main results

* `Cslib.Crypto.PseudorandomFunctionOver.isComputationalUHF_cascade` proves single-pair
  cascade universality for every eventually positive block width.
* `Cslib.Crypto.PseudorandomFunctionOver.isMultiQueryUHF_cascade` proves the asymptotic
  large-alphabet multi-query cascade case of Corollary 7.5.
* `Cslib.Crypto.UHF.succProbability_multiQueryGame_cascade_le_pointwise` proves (7.11)
  with the exact unordered-pair birthday term.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal

private theorem cascade_collision_extend
    {width : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hLen : ∀ key block, block.length = width key.length → (family key block).length = key.length)
    {key left right block : List Bool} (hWidth : 0 < width key.length)
    (hLeft : width key.length ∣ left.length) (hRight : width key.length ∣ right.length)
    (hBlock : block.length = width key.length)
    (hEq : cascadeFamily width family key left = cascadeFamily width family key right) :
    cascadeFamily width family key (left ++ block) = cascadeFamily width family key
      (right ++ block) := by
  have hab : width key.length ∣ block.length := by simp only [hBlock, dvd_refl]
  rw [cascadeFamily_append hLen key hWidth hLeft hab, cascadeFamily_append hLen key hWidth
    hRight hab, hEq]

/-- The PRF domain consists of aligned words with one extra block beyond the hash cap. -/
private def cascadeOracleValid (width hops : ℕ → ℕ) (n : ℕ) (word : List Bool) : Bool :=
  (word.length % width n == 0) && decide (word.length ≤ (hops n + 1) * width n)

private theorem computableInPolyTime_cascadeOracleValid {width hops : ℕ → ℕ}
    (hWidth : ComputableInPolyTime width encUnary encUnary)
    (hHops : ComputableInPolyTime hops encUnary encUnary) :
    ComputableInPolyTime (fun p : ℕ × List Bool => cascadeOracleValid width hops p.1 p.2)
      (encPair encUnary encBits) encBool := by
  have hLength := ComputableInPolyTime.length_bits.comp (.snd encUnary encBits)
  have hBlockWidth := hWidth.comp (.fst encUnary encBits)
  have hCap := (hHops.comp (.fst encUnary encBits)).unary_add' (.const 1)
  exact ((hLength.unary_mod' hBlockWidth).unary_beq' (.const 0)).bool_and'
    (hLength.unary_le' (hCap.unary_mul' hBlockWidth))

private theorem cascadeOracleValid_spec {width hops : ℕ → ℕ} {n : ℕ} {word : List Bool}
    (h : cascadeOracleValid width hops n word = true) :
    width n ∣ word.length ∧ word.length ≤ (hops n + 1) * width n := by
  simp only [cascadeOracleValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

private theorem cascadeOracleValid_append {width hops : ℕ → ℕ} {n : ℕ}
    {word block : List Bool} (hAligned : width n ∣ word.length)
    (hBlocks : word.length ≤ hops n * width n) (hBlock : block.length = width n) :
    cascadeOracleValid width hops n (word ++ block) = true := by
  simp only [cascadeOracleValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.length_append, hBlock, Nat.add_mod_right, Nat.mod_eq_zero_of_dvd hAligned,
    true_and, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_right hBlocks _

private theorem prefixFree_cascade_extended
    {width hops : ℕ → ℕ} {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver width id family)
    (hIn : ComputableInPolyTime width encUnary encUnary)
    (hHops : ComputableInPolyTime hops encUnary encUnary)
    (hWidth : ∀ᶠ n in Filter.atTop, 0 < width n) :
    PrefixFreePseudorandomFunctionOn (cascadeOracleValid width hops) id
      (cascadeFamily width family) :=
  hF.prefixFree_cascade (computableInPolyTime_cascadeOracleValid hIn hHops) hIn
    (hHops.unary_add' (.const 1)) hWidth (fun _ _ h => (cascadeOracleValid_spec h).1)
    (fun _ _ h => (cascadeOracleValid_spec h).2)

/-- The collision reductions require positive width on every admitted word. -/
private def positiveBlockDomain (width : ℕ → ℕ) (valid : ℕ → List Bool → Bool)
    (n : ℕ) (word : List Bool) : Bool :=
  decide (0 < width n) && valid n word

private theorem computableInPolyTime_positiveBlockDomain
    {width : ℕ → ℕ} {valid : ℕ → List Bool → Bool}
    (hIn : ComputableInPolyTime width encUnary encUnary)
    (hValid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encPair encUnary encBits) encBool) :
    ComputableInPolyTime (fun p : ℕ × List Bool => positiveBlockDomain width valid p.1 p.2)
      (encPair encUnary encBits) encBool :=
  ((ComputableInPolyTime.const 0).unary_lt' (hIn.comp (.fst _ _))).bool_and' hValid

private theorem positiveBlockDomain_spec {width : ℕ → ℕ} {valid : ℕ → List Bool → Bool}
    {n : ℕ} {word : List Bool} (h : positiveBlockDomain width valid n word = true) :
    0 < width n ∧ valid n word = true :=
  ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2⟩

private theorem cascade_collision_extend_of_positive
    {width : ℕ → ℕ} {valid : ℕ → List Bool → Bool} {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver width id family)
    (hAligned : ∀ n word, valid n word = true → width n ∣ word.length)
    {n : ℕ} {key left right block : List Bool} (hk : key.length = n)
    (hl : positiveBlockDomain width valid n left = true)
    (hr : positiveBlockDomain width valid n right = true) (hb : block.length = width n)
    (heq : cascadeFamily width family key left = cascadeFamily width family key right) :
    cascadeFamily width family key (left ++ block) =
      cascadeFamily width family key (right ++ block) := by
  subst n
  exact cascade_collision_extend hF.length_eq (positiveBlockDomain_spec hl).1
    (hAligned _ _ (positiveBlockDomain_spec hl).2)
    (hAligned _ _ (positiveBlockDomain_spec hr).2) hb heq

/-- The single-pair cascade case of [BonehShoup2023], v0.6, Corollary 7.5 (printed p. 260),
via Theorem 7.3 (printed pp. 258–259). A secure base PRF maps whole bit blocks to `n`-bit keys.
The hash domain consists of polynomial-time recognizable aligned words up to a unary
polynomial-time block cap. Eventual positive block width gives an alphabet with at least two
symbols. The certified reduction uses the cascade on the domain extended by one block. -/
theorem PseudorandomFunctionOver.isComputationalUHF_cascade
    {width hops : ℕ → ℕ} {valid : ℕ → List Bool → Bool}
    {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver width id family)
    (hIn : ComputableInPolyTime width encUnary encUnary)
    (hHops : ComputableInPolyTime hops encUnary encUnary)
    (hValid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encPair encUnary encBits) encBool)
    (hAligned : ∀ n word, valid n word = true → width n ∣ word.length)
    (hBlocks : ∀ n word, valid n word = true → word.length ≤ hops n * width n)
    (hWidth : ∀ᶠ n in Filter.atTop, 0 < width n) :
    UHF.IsComputationalUHF encUnary encBits pure (fun _ d => valid d)
      (fun _ d (key : BitString d) => cascadeFamily width family (List.ofFn key)) := by
  have hSecure := UHF.isComputationalUHF_of_extendable_prefixFreePRF
    (prefixFree_cascade_extended hF hIn hHops hWidth) hIn
    (computableInPolyTime_positiveBlockDomain hIn hValid)
    (fun n word hw => ⟨(positiveBlockDomain_spec hw).1,
      hAligned n word (positiveBlockDomain_spec hw).2⟩)
    (fun hw hb => cascadeOracleValid_append (hAligned _ _ (positiveBlockDomain_spec hw).2)
      (hBlocks _ _ (positiveBlockDomain_spec hw).2) hb)
    (cascade_collision_extend_of_positive hF hAligned) negligible_inv_two_pow
  apply Game.Indistinguishable.of_negligible_succProbability
  intro guess hGuess
  apply negligible_of_eventually_le (hSecure.negligible_succProbability guess hGuess)
  filter_upwards [hWidth] with n hn
  simp [UHF.collisionGame, positiveBlockDomain, hn]

/-- Multi-query cascade universality via the large-alphabet route to [BonehShoup2023],
v0.6, Corollary 7.5 (printed p. 260). The hash domain contains aligned words of
at most `hops n` blocks. The uniform reduction uses the internally defined PRF
domain with one extra block. The reciprocal of the block alphabet size is negligible,
so the block width is eventually positive. Keys and digests are `n` bits. -/
theorem PseudorandomFunctionOver.isMultiQueryUHF_cascade
    {width hops : ℕ → ℕ} {valid : ℕ → List Bool → Bool}
    {family : List Bool → List Bool → List Bool}
    (hF : PseudorandomFunctionOver width id family)
    (hIn : ComputableInPolyTime width encUnary encUnary)
    (hHops : ComputableInPolyTime hops encUnary encUnary)
    (hValid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encPair encUnary encBits) encBool)
    (hAligned : ∀ n word, valid n word = true → width n ∣ word.length)
    (hBlocks : ∀ n word, valid n word = true → word.length ≤ hops n * width n)
    (hAlphabet : Negligible (fun n => ((2 : ℝ≥0) ^ width n)⁻¹)) :
    UHF.IsMultiQueryUHF encUnary encBits pure (fun _ d => valid d)
      (fun _ d (key : BitString d) => cascadeFamily width family (List.ofFn key)) := by
  have hWidth : ∀ᶠ n in Filter.atTop, 0 < width n := by
    filter_upwards [(hAlphabet 0).eventually_lt_const zero_lt_one] with n hn
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hn
  have hPRF := prefixFree_cascade_extended hF hIn hHops hWidth
  have hProbe : ∀ᶠ n in Filter.atTop,
      cascadeOracleValid width hops n (List.replicate (width n) false) = true :=
    Filter.Eventually.of_forall fun n =>
      cascadeOracleValid_append (word := []) (Nat.dvd_zero _) (Nat.zero_le _)
        (List.length_replicate (a := false))
  have hValidOfPositive {n word} (h : positiveBlockDomain width valid n word = true) :
      valid n word = true :=
    (positiveBlockDomain_spec h).2
  have hPositiveAligned n word (h : positiveBlockDomain width valid n word = true) :
      0 < width n ∧ width n ∣ word.length :=
    ⟨(positiveBlockDomain_spec h).1, hAligned n word (hValidOfPositive h)⟩
  have hSecure := UHF.isMultiQueryUHF_of_extendable_prefixFreePRF hPRF hIn
    (computableInPolyTime_positiveBlockDomain hIn hValid)
    hPositiveAligned (fun n word hw => Nat.div_le_of_le_mul (by
      simpa only [Nat.mul_comm] using hBlocks n word (hValidOfPositive hw)))
    hHops.polynomiallyBounded
    (fun hw hb => cascadeOracleValid_append (hAligned _ _ (hValidOfPositive hw))
      (hBlocks _ _ (hValidOfPositive hw)) hb) hProbe
    (cascade_collision_extend_of_positive hF hAligned) hAlphabet negligible_inv_two_pow
  apply Game.Indistinguishable.of_negligible_succProbability
  intro guess hGuess
  apply negligible_of_eventually_le (hSecure.negligible_succProbability guess hGuess)
  filter_upwards [hWidth] with n hn
  simp [UHF.multiQueryGame, positiveBlockDomain, hn]

namespace UHF

/-- The concrete cascade bound of [BonehShoup2023], v0.6, Corollary 7.5, equation
(7.11) (printed p. 260), at a specified security parameter. The hash domain consists of aligned
bit words and the reduction gives its oracle one extra block. The block alphabet must have room
for a block absent from the batch as in Theorem 7.4. The witness for the one-block PRF game
may vary with the security parameter. The birthday term retains the number of unordered pairs,
`Q.choose 2`. -/
theorem succProbability_multiQueryGame_cascade_le_pointwise
    {width : ℕ → ℕ} {valid : ℕ → List Bool → Bool}
    {family : List Bool → List Bool → List Bool}
    (guessBatch : ℕ × ℕ → ProbComp (List (List Bool))) (n ℓ Q : ℕ)
    (hIn : ComputableInPolyTime width encUnary encUnary)
    (hValid : ComputableInPolyTime (fun p : ℕ × List Bool => valid p.1 p.2)
      (encPair encUnary encBits) encBool)
    (hLen : ∀ key block, block.length = width key.length → (family key block).length = key.length)
    (hEval : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encPair encBits encBits) encBits)
    (hGuess : IsPPTOn (encPair encUnary encUnary) (encList encBits) guessBatch)
    (hWidth : 0 < width n)
    (hAligned : ∀ word, valid n word = true → width n ∣ word.length)
    (hBlocks : ∀ word, valid n word = true → word.length ≤ ℓ * width n)
    (hAlphabet : ℓ * Q < 2 ^ width n)
    (hBudget : ∀ guesses ∈ (ProbComp.eval (guessBatch (n, n))).support, guesses.length ≤ Q) :
    ∃ reduction : OracleDistinguisher, IsOraclePPT encBool reduction ∧
      (reduction n []).IsQueryBounded Q ∧
      Game.succProbability (multiQueryGame pure (fun _ d => valid d)
        (fun _ d (key : BitString d) => cascadeFamily width family (List.ofFn key)) guessBatch n) ≤
      (Q * (ℓ + 1) : ℕ) * Game.advantage
        (ProbComp.eval (prfRealGame width family reduction n))
        (ProbComp.eval (prfIdealGame width id reduction n)) + Q.choose 2 / (2 : ℝ≥0) ^ n := by
  have hExtend {key left right block : List Bool} (hk : key.length = n)
      (hl : valid n left = true) (hr : valid n right = true) (hb : block.length = width n)
      (heq : cascadeFamily width family key left = cascadeFamily width family key right) :
      cascadeFamily width family key (left ++ block) =
        cascadeFamily width family key (right ++ block) := by
    have hw : 0 < width key.length := by simpa only [hk] using hWidth
    have hal : width key.length ∣ left.length := by simpa only [hk] using hAligned left hl
    have har : width key.length ∣ right.length := by simpa only [hk] using hAligned right hr
    exact cascade_collision_extend hLen hw hal har (by simpa only [hk] using hb) heq
  let batch := prefixFreeBatchReduction width id (fun _ => Q) valid guessBatch
  have hCollision := succProbability_multiQueryGame_le_prefixFreeBatchReduction
    (width := width) (outLen := id) (Q := fun _ => Q) (valid := valid)
    (oracleValid := cascadeOracleValid width (fun _ => ℓ)) (cascadeFamily width family)
    guessBatch n ℓ hBudget
    (fun word hw => Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm] using hBlocks word hw))
    hAlphabet (fun hw hb => cascadeOracleValid_append (hAligned _ hw) (hBlocks _ hw) hb) hExtend
  obtain ⟨reduction, hppt, hqueries, hCascade⟩ := advantage_cascade_le_pointwise
    (valid := cascadeOracleValid width (fun _ => ℓ)) (adversary := batch) n (ℓ + 1) Q
    (computableInPolyTime_cascadeOracleValid hIn (.const ℓ)) hIn hWidth
    (fun _ h => (cascadeOracleValid_spec h).1) (fun _ h => (cascadeOracleValid_spec h).2) hLen hEval
    (isOraclePPT_prefixFreeBatchReduction hIn .id' (.const Q) hValid hGuess)
    (isPrefixFreeOn_prefixFreeBatchReduction guessBatch n n
      (fun word hw => ⟨hWidth, hAligned word hw⟩))
    (isQueryBounded_prefixFreeBatchReduction width id (fun _ => Q) valid guessBatch n [])
  refine ⟨reduction, hppt, hqueries, hCollision.trans (add_le_add ?_ le_rfl)⟩
  simpa only [Nat.mul_comm (ℓ + 1) Q] using hCascade

end UHF

end Cslib.Crypto
