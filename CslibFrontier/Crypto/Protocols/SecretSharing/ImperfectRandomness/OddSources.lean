/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.StatisticalDistance
public import CslibFrontier.Foundations.Data.BitString.Sign
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.BoolBias

/-!
# Source classes from complementary branch sets

The common source family in [Aggarwal2026STOC], Sections 4 and 5: at each index,
a source includes either every branch in a fixed set or every branch outside it.
These definitions specify actual uniform laws. They do not assume the extraction
or privacy conclusions of the threshold constructions.

The extraction results formalize the complete parity and matching upper-bound arguments
of STOC submission 886, November 3, 2026, Lemmas 4.4 and 5.4. The branch type is an
arbitrary odd finite type. The index type is arbitrary for the lower bound, and even
and nonempty for tightness. The two nonempty branch classes must have sizes `a` and
`a+1` for the matching upper bound; either orientation is supported. The extractor
uses a half set whose existence is proved, rather than assumed.

For Theorem 4.1 take `|B| = 2*n-1`; for Theorem 5.1 take `|B| = 2^r-1`.
The two-out-of-two and two-out-of-`n` schemes use the same tagged affine map. Each party has one
side branch that reveals the index. Erasing it leaves as many ordinary-share keys as in the
central class.

## Main definitions

* `keys`: the allowed branch/index pairs for a choice of indices.
* `source`: the uniform law on those pairs.
* `taggedAffine`: ordinary affine shares and the tagged index on a selected side branch.
* `indexCount`: the number of keys at a specified set of indices.

## Main results

* `no_bit_extractor`, `no_string_extractor`: actual-source lower bounds `1/(2*|B|)`.
* `taggedAffine_expect`, `taggedAffine_privacy`: the shared score formula and privacy.
* `balanced_index_upper`: the all-source upper bound for a balanced index bit.
* `exists_tight_index_extractor`: existence of that bit and an actual source attaining equality.
* `support_source`, `minEntropy_source`: exact support and min-entropy of each source.

## References

* [Aggarwal2026STOC], equations (6) and (8), Lemmas 4.4 and 5.4,
  submission PDF pp. 8–11.
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness.OddSources

open Finset Cslib.Probability
open scoped Cslib.Probability.PMF

/-- A key records the selected branch and its index. -/
@[ext] structure Key (B I : Type*) where
  /-- The branch used by the dealer. -/
  branch : B
  /-- The index within that branch. -/
  index : I
  deriving DecidableEq

/-- Product coordinates for a branch-index key. -/
@[expose] def productEquiv (B I : Type*) : B × I ≃ Key B I where
  toFun p := ⟨p.1, p.2⟩
  invFun k := (k.branch, k.index)
  left_inv _ := rfl
  right_inv _ := rfl

instance {B I : Type*} [Fintype B] [Fintype I] : Fintype (Key B I) :=
  Fintype.ofEquiv (B × I) (productEquiv B I)

/-- Every branch has a key at each index. -/
@[simp] theorem card_key (B I : Type*) [Fintype B] [Fintype I] :
    Fintype.card (Key B I) = Fintype.card B * Fintype.card I := by
  rw [← Fintype.card_congr (productEquiv B I), Fintype.card_prod]

variable {B I : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]

/-- At indices in `T`, take the branches in `A`; at other indices, take the complement. -/
@[expose] def keys (A : Finset B) (T : Finset I) : Finset (Key B I) :=
  univ.filter fun k => (k.branch ∈ A ↔ k.index ∈ T)

/-- Membership records exactly which branch choice is used at an index. -/
@[simp] theorem mem_keys (A : Finset B) (T : Finset I) (k : Key B I) :
    k ∈ keys A T ↔ (k.branch ∈ A ↔ k.index ∈ T) := by
  simp [keys]

/-- Summation over an actual source, grouped by index and branch class. -/
private theorem sum_keys {M : Type*} [AddCommMonoid M]
    (A : Finset B) (T : Finset I) (f : Key B I → M) :
    (∑ k ∈ keys A T, f k) =
      ∑ i, if i ∈ T then ∑ b ∈ A, f ⟨b, i⟩ else ∑ b ∈ univ \ A, f ⟨b, i⟩ := by
  rw [keys, sum_filter, ← (productEquiv B I).sum_comp, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi <;> simp [productEquiv, hi, sum_filter, sdiff_eq_filter]

/-- Exact support size for an arbitrary complementary pair of branch classes. -/
theorem card_keys (A : Finset B) (T : Finset I) :
    (keys A T).card = A.card * T.card +
      (Fintype.card B - A.card) * (Fintype.card I - T.card) := by
  simpa [sum_ite, filter_mem_eq_inter, ← sdiff_eq_filter, card_sdiff_of_subset (subset_univ _),
    mul_comm] using sum_keys A T fun _ => (1 : ℕ)

/-- Nonempty branch choices and index space give a nonempty source for every `T`. -/
theorem keys_nonempty [Nonempty I] (A : Finset B) (hA : A.Nonempty)
    (hAc : (univ \ A).Nonempty) (T : Finset I) : (keys A T).Nonempty := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := And.intro hA hAc
  exact ⟨⟨if i ∈ T then a else b, i⟩, by grind [mem_keys]⟩

/-- The actual flat source indexed by `T`, with no additional dealer randomness. -/
@[expose] noncomputable def source [Nonempty I] (A : Finset B) (hA : A.Nonempty)
    (hAc : (univ \ A).Nonempty) (T : Finset I) : PMF (Key B I) :=
  PMF.uniformOfFinset (keys A T) (keys_nonempty A hA hAc T)

/-- The real expectation is the normalized sum over the allowed keys. -/
theorem source_expect [Nonempty I] (A : Finset B) (hA : A.Nonempty)
    (hAc : (univ \ A).Nonempty) (T : Finset I) (f : Key B I → ℝ) :
    (∑ k, (source A hA hAc T k).toReal * f k) =
      (∑ k ∈ keys A T, f k) / (keys A T).card := by
  simp only [source, PMF.uniformOfFinset_apply, apply_ite ENNReal.toReal, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_zero, ite_mul, zero_mul, ← sum_filter,
    filter_mem_eq_inter, univ_inter, ← mul_sum, div_eq_inv_mul]

/-- The selected side branch reveals the tagged index. Every other branch gives the
affine value with slope `a` and message `m`. -/
@[expose] def taggedAffine [Field I] (tag : B) (a m : I) (k : Key B I) : Sum I I :=
  if tag = k.branch then .inr k.index else .inl (a * k.index + m)

/-- When the ordinary-share multiplicities agree across the two branch classes, the
normalized share score depends only on the source support and the scoring function. -/
theorem taggedAffine_expect [Field I] (A : Finset B) (hA : A.Nonempty)
    {tag : B} (htag : tag ∈ univ \ A) (hcard : ((univ \ A).erase tag).card = A.card)
    (T : Finset I) {a : I} (ha : a ≠ 0) (m : I) (score : Sum I I → ℝ) :
    (∑ k, (source A hA ⟨tag, htag⟩ T k).toReal * score (taggedAffine tag a m k)) =
      (A.card * (∑ x : I, score (.inl x)) + ∑ i ∈ univ \ T, score (.inr i)) /
        (keys A T).card := by
  rw [source_expect A hA ⟨tag, htag⟩ T (fun k => score (taggedAffine tag a m k)), sum_keys]
  congr 1
  rw [← Equiv.sum_comp ((Equiv.mulLeft₀ a ha).trans (Equiv.addRight m)) (fun x => score (.inl x)),
    mul_sum, sdiff_eq_filter univ T, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · simpa [nsmul_eq_mul] using
      sum_eq_card_nsmul (s := A) (b := score (.inl (a * i + m))) fun b hb => by grind [taggedAffine]
  · rw [← sum_erase_add _ _ htag,
      sum_eq_card_nsmul (b := score (.inl (a * i + m))) fun b hb => by grind [taggedAffine]]
    simp [taggedAffine, hcard]

/-- Every single tagged affine share has a message-independent law under the same count
condition as `taggedAffine_expect`. -/
theorem taggedAffine_privacy [Field I] (A : Finset B) (hA : A.Nonempty)
    {tag : B} (htag : tag ∈ univ \ A) (hcard : ((univ \ A).erase tag).card = A.card)
    (T : Finset I) {a : I} (ha : a ≠ 0) (m m' : I) :
    (source A hA ⟨tag, htag⟩ T).map (taggedAffine tag a m) =
      (source A hA ⟨tag, htag⟩ T).map (taggedAffine tag a m') := by
  ext x
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  have h := (taggedAffine_expect A hA htag hcard T ha m (fun y => if y = x then 1 else 0)).trans
    (taggedAffine_expect A hA htag hcard T ha m' (fun y => if y = x then 1 else 0)).symm
  simpa only [PMF.map_apply_toReal, mul_ite, mul_one, mul_zero, eq_comm] using h

/-- Complementary sources partition the entire key alphabet. -/
theorem card_keys_add_compl (A : Finset B) (T : Finset I) :
    (keys A T).card + (keys A (univ \ T)).card = Fintype.card B * Fintype.card I := by
  have hc : keys A (univ \ T) = (keys A T)ᶜ := by
    ext k
    grind [mem_keys, mem_compl]
  rw [hc, card_add_card_compl, card_key]

private theorem odd_signed_sum (A : Finset B) (hodd : Odd (Fintype.card B))
    (e : B → Bool) :
    1 ≤ |(∑ b ∈ A, BitString.signVal (e b)) - ∑ b ∈ univ \ A, BitString.signVal (e b)| := by
  obtain ⟨k, hk⟩ := hodd
  let P := univ.filter fun b => (b ∈ A) ≠ (e b = true)
  have h1 : (1 : ℝ) ≤ |((2 * P.card - Fintype.card B : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs (by omega : (2 * P.card - Fintype.card B : ℤ) ≠ 0)
  refine h1.trans_eq (congrArg abs ?_)
  have hsum : ((2 * P.card - Fintype.card B : ℤ) : ℝ) =
      ∑ b : B, if (b ∈ A) ≠ (e b = true) then (1 : ℝ) else -1 := by
    have hc : (P.card : ℝ) + (univ.filter fun b => ¬((b ∈ A) ≠ (e b = true))).card =
        Fintype.card B := by
      exact_mod_cast card_filter_add_card_filter_not (s := univ)
        fun b : B => (b ∈ A) ≠ (e b = true)
    simp only [sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg, P]
    push_cast
    linarith
  rw [hsum, ← sum_sdiff (subset_univ A), add_comm, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1 <;> refine sum_congr rfl fun b hb => ?_ <;> cases e b <;> simp_all [BitString.signVal]

/-- Full odd-parity obstruction, independent of the sizes of the two branch classes.
This is the common argument of [Aggarwal2026STOC], Lemmas 4.4 and 5.4. -/
theorem exists_signed_imbalance (A : Finset B) (hodd : Odd (Fintype.card B))
    (ext : Key B I → Bool) :
    ∃ T : Finset I, (keys A T).card / (Fintype.card B : ℝ) ≤
      |∑ k ∈ keys A T, BitString.signVal (ext k)| := by
  let v (i : I) : ℝ := (∑ b ∈ A, BitString.signVal (ext ⟨b, i⟩)) -
    ∑ b ∈ univ \ A, BitString.signVal (ext ⟨b, i⟩)
  let T := univ.filter fun i => 0 < v i
  let H (S : Finset I) : ℝ := ∑ k ∈ keys A S, BitString.signVal (ext k)
  have hdiff : H T - H (univ \ T) = ∑ i, |v i| := by
    dsimp only [H]
    rw [sum_keys, sum_keys, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [T, mem_sdiff, mem_filter, mem_univ, true_and]
    split_ifs with hi
    · exact (abs_of_pos hi).symm
    · rw [abs_of_nonpos (le_of_not_gt hi), neg_sub]
  have hlower : (Fintype.card I : ℝ) ≤ H T - H (univ \ T) := by
    rw [hdiff]
    simpa [v] using sum_le_sum fun i (_ : i ∈ univ) => odd_signed_sum A hodd fun b => ext ⟨b, i⟩
  have hcards : ((keys A T).card : ℝ) + (keys A (univ \ T)).card =
      Fintype.card B * Fintype.card I := by exact_mod_cast card_keys_add_compl A T
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast hodd.pos
  by_cases hT : (keys A T).card / (Fintype.card B : ℝ) ≤ |H T|
  · exact ⟨T, hT⟩
  · refine ⟨univ \ T, (div_le_iff₀ hB).mpr ?_⟩
    nlinarith [(div_le_iff₀ hB).not.mp hT, le_abs_self (H T), neg_abs_le (H (univ \ T))]

/-- Every bit extractor fails on an actual source, with error at least `1/(2*|B|)`.
Only odd branch cardinality and nonempty complementary classes are required. -/
theorem no_bit_extractor [Nonempty I] (A : Finset B) (hA : A.Nonempty)
    (hAc : (univ \ A).Nonempty) (hodd : Odd (Fintype.card B))
    (ext : Key B I → Bool) :
    ∃ T : Finset I, (1 : ℝ) / (2 * Fintype.card B) ≤
      dist ((source A hA hAc T).map ext) (PMF.uniformOfFintype Bool) := by
  obtain ⟨T, hT⟩ := exists_signed_imbalance A hodd ext
  have hcard : (0 : ℝ) < (keys A T).card := by exact_mod_cast (keys_nonempty A hA hAc T).card_pos
  have hB : (0 : ℝ) < Fintype.card B := by exact_mod_cast hodd.pos
  refine ⟨T, ?_⟩
  rw [dist_map_uniformOfFintype_bool, source_expect, abs_div, abs_of_pos hcard, div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [(div_le_iff₀ hB).mp hT]

/-- The obstruction holds for every positive literal output length, by projecting a bit. -/
theorem no_string_extractor [Nonempty I] (A : Finset B) (hA : A.Nonempty)
    (hAc : (univ \ A).Nonempty) (hodd : Odd (Fintype.card B))
    (ℓ : ℕ) (hℓ : 0 < ℓ) (ext : Key B I → (Fin ℓ → Bool)) :
    ∃ T : Finset I, (1 : ℝ) / (2 * Fintype.card B) ≤
      dist ((source A hA hAc T).map ext) (PMF.uniformOfFintype (Fin ℓ → Bool)) := by
  obtain ⟨T, hT⟩ := no_bit_extractor A hA hAc hodd fun k => ext k ⟨0, hℓ⟩
  refine ⟨T, hT.trans ?_⟩
  simpa [PMF.uniformOfFintype_pi_map_eval (π := fun _ => Bool) (⟨0, hℓ⟩ : Fin ℓ), PMF.map_comp,
    Function.comp_def] using
    PMF.dist_map_le ((source A hA hAc T).map ext) (PMF.uniformOfFintype (Fin ℓ → Bool))
      fun w => w ⟨0, hℓ⟩

/-- Number of source keys whose index lies in `S`. -/
@[expose] def indexCount (A : Finset B) (T S : Finset I) : ℕ :=
  ∑ i ∈ S, if i ∈ T then A.card else (univ \ A).card

/-- The index counts of any partition add to the full support size. -/
private theorem indexCount_add_compl (A : Finset B) (T S : Finset I) :
    indexCount A T S + indexCount A T (univ \ S) = (keys A T).card := by
  rw [add_comm, indexCount, indexCount, sum_sdiff (subset_univ S)]
  simpa using (sum_keys A T fun _ => (1 : ℕ)).symm

/-- Boolean index extractors have probability equal to a normalized index count. -/
theorem source_index_probability [Nonempty I] (A : Finset B) (hA : A.Nonempty)
    (hAc : (univ \ A).Nonempty) (T S : Finset I) :
    (((source A hA hAc T).map (fun k => decide (k.index ∈ S))) true).toReal =
      (indexCount A T S : ℝ) / (keys A T).card := by
  calc
    _ = ∑ k, (source A hA hAc T k).toReal * if k.index ∈ S then 1 else 0 := by
      rw [PMF.map_apply_toReal]
      exact sum_congr rfl fun k _ => by split_ifs <;> simp_all
    _ = _ := by
      rw [source_expect, sum_keys, indexCount, Nat.cast_sum, ← univ_inter S,
        ← filter_mem_eq_inter, sum_filter]
      congr 1
      exact sum_congr rfl fun i _ => by split_ifs <;> simp_all

omit [Fintype I] in
/-- Bounds on the count of source keys at a set of indices. -/
private theorem indexCount_bounds (A : Finset B) (T S : Finset I) (a : ℕ)
    (hclasses : (A.card = a ∧ (univ \ A).card = a + 1) ∨
      (A.card = a + 1 ∧ (univ \ A).card = a)) :
    (a : ℝ) * S.card ≤ indexCount A T S ∧ (indexCount A T S : ℝ) ≤ (a + 1) * S.card := by
  exact_mod_cast (⟨by simpa [indexCount, mul_comm] using sum_le_sum (s := S) fun i _ =>
      (by split_ifs <;> omega : a ≤ if i ∈ T then A.card else (univ \ A).card),
    by simpa [indexCount, mul_comm] using sum_le_sum (s := S) fun i _ =>
      (by split_ifs <;> omega : (if i ∈ T then A.card else (univ \ A).card) ≤ a + 1)⟩ :
    a * S.card ≤ indexCount A T S ∧ indexCount A T S ≤ (a + 1) * S.card)

/-- A balanced index bit attains the matching upper bound when the branch class sizes
are `a` and `a+1`, in either orientation. -/
theorem balanced_index_upper [Nonempty I] (A : Finset B) (hA : A.Nonempty)
    (hAc : (univ \ A).Nonempty) (a : ℕ)
    (hclasses : (A.card = a ∧ (univ \ A).card = a + 1) ∨
      (A.card = a + 1 ∧ (univ \ A).card = a))
    (S : Finset I) (hS : S.card = (univ \ S).card) (T : Finset I) :
    dist ((source A hA hAc T).map (fun k => decide (k.index ∈ S)))
      (PMF.uniformOfFintype Bool) ≤ (1 : ℝ) / (2 * Fintype.card B) := by
  have hb : (Fintype.card B : ℝ) = 2 * a + 1 := by
    exact_mod_cast (by
      have := card_sdiff_add_card_eq_card (subset_univ A)
      grind [card_univ] : Fintype.card B = 2 * a + 1)
  have hx := indexCount_bounds A T S a hclasses
  have hy := hS ▸ indexCount_bounds A T (univ \ S) a hclasses
  have hxy : (indexCount A T S : ℝ) + indexCount A T (univ \ S) = (keys A T).card := by
    exact_mod_cast indexCount_add_compl A T S
  have hd : (0 : ℝ) < (keys A T).card := by exact_mod_cast (keys_nonempty A hA hAc T).card_pos
  have hB : (0 : ℝ) < Fintype.card B := by linarith
  rw [PMF.dist_uniformOfFintype_bool, source_index_probability, abs_le]
  constructor <;> field_simp <;> nlinarith

/-- On every even nonempty index space, an actual balanced index extractor has error
at most `1/(2*|B|)` on every source and exactly this error on some source.
Together with `no_string_extractor`, this is the tightness assertion of
[Aggarwal2026STOC], Lemmas 4.4 and 5.4, for either orientation of the two classes. -/
theorem exists_tight_index_extractor [Nonempty I] (A : Finset B) (hA : A.Nonempty)
    (hAc : (univ \ A).Nonempty) (a : ℕ)
    (hclasses : (A.card = a ∧ (univ \ A).card = a + 1) ∨
      (A.card = a + 1 ∧ (univ \ A).card = a))
    (heven : Even (Fintype.card I)) :
    ∃ g : I → Bool,
      (univ.filter fun i => g i = true).card = (univ.filter fun i => g i = false).card ∧
      (∀ T, dist ((source A hA hAc T).map (fun k => g k.index))
        (PMF.uniformOfFintype Bool) ≤ (1 : ℝ) / (2 * Fintype.card B)) ∧
      (∃ T, dist ((source A hA hAc T).map (fun k => g k.index))
        (PMF.uniformOfFintype Bool) = (1 : ℝ) / (2 * Fintype.card B)) := by
  obtain ⟨h, hh⟩ := heven
  obtain ⟨S, _, hcard⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := h)
    (by grind [card_univ])
  have hS : S.card = (univ \ S).card := by
    grind [card_sdiff_of_subset (subset_univ S), card_univ]
  have hodd : Odd (Fintype.card B) :=
    ⟨a, by grind [card_sdiff_add_card_eq_card (subset_univ A), card_univ]⟩
  have hup := balanced_index_upper A hA hAc a hclasses S hS
  obtain ⟨T, hT⟩ := no_bit_extractor A hA hAc hodd fun k => decide (k.index ∈ S)
  refine ⟨fun i => decide (i ∈ S), ?_, hup, T, le_antisymm (hup T) hT⟩
  simpa [filter_mem_eq_inter, sdiff_eq_filter] using hS

/-- Exact support of each source: these bounds concern the actual PMF. -/
theorem support_source [Nonempty I] (A : Finset B) (hA : A.Nonempty)
    (hAc : (univ \ A).Nonempty) (T : Finset I) :
    (source A hA hAc T).support = (keys A T : Set (Key B I)) :=
  Set.ext fun _ => PMF.mem_support_uniformOfFinset_iff _ _

/-- The source's exact min-entropy is the logarithm of its support size. -/
theorem minEntropy_source [Nonempty I] (A : Finset B) (hA : A.Nonempty)
    (hAc : (univ \ A).Nonempty) (T : Finset I) :
    PMF.minEntropy (source A hA hAc T) = Real.logb 2 (keys A T).card :=
  PMF.minEntropy_uniformOfFinset _ _

/-- Theorem 1.2's key-relative entropy bound for the actual complementary sources.
The two branch classes have consecutive positive sizes, so every support contains at
least one third of the ambient keys. This concerns the unpadded threshold key alphabet. -/
theorem log_key_sub_log_three_le_minEntropy [Nonempty I] (A : Finset B)
    (hA : A.Nonempty) (hAc : (univ \ A).Nonempty) (a : ℕ)
    (hclasses : (A.card = a ∧ (univ \ A).card = a + 1) ∨
      (A.card = a + 1 ∧ (univ \ A).card = a)) (T : Finset I) :
    Real.logb 2 (Fintype.card (Key B I)) - Real.logb 2 3 ≤
      PMF.minEntropy (source A hA hAc T) := by
  have hpos : 0 < (keys A T).card := (keys_nonempty A hA hAc T).card_pos
  have htotal : Fintype.card (Key B I) ≤ (keys A T).card * 3 := by
    have hAB : (univ \ A).card + A.card = Fintype.card B := by
      simpa [card_univ] using card_sdiff_add_card_eq_card (subset_univ A)
    have ha : 1 ≤ a := by
      have := hA.card_pos
      have := hAc.card_pos
      rcases hclasses with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    rw [card_key, card_keys]
    zify [card_le_univ A, card_le_univ T] at hAB ha hclasses ⊢
    rcases hclasses with ⟨_, _⟩ | ⟨_, _⟩ <;>
      nlinarith [Nat.cast_le (α := ℤ).mpr (card_le_univ T), Nat.cast_nonneg (α := ℤ) T.card]
  rw [minEntropy_source, sub_le_iff_le_add,
    ← Real.logb_mul (by exact_mod_cast hpos.ne') (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num)
    (by exact_mod_cast lt_of_lt_of_le hpos (card_le_univ _)) (by exact_mod_cast htotal)

end Cslib.Crypto.Protocols.SecretSharing.ImperfectRandomness.OddSources
