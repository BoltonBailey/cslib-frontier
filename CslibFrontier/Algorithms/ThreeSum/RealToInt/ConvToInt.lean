/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Supporting Components for Real Convolution 3SUM to Integer 3SUM (§5.2–§5.6)

This module formalizes supporting combinatorial, hashing, counting, and algebraic
exponent-inequality steps for Sections 5.2–5.6 of [FischerPolakSchmidt2026] (pp. 24–34;
computational model §1.1, p. 3; input conventions §2.2, p. 9), linking symmetric Real Convolution
3SUM (`HasSymmRealConv`, bridged to `Cslib.Query.ThreeSum.HasRealConvolution` in `RealToConv.lean`)
with canonical three-set Integer 3SUM (`Cslib.Algorithms.ThreeSum.HasThreeSetSolution`). It does
not formalize a comparison-addition or Word-RAM machine decider or certified running time:

1. **Indexed sequences and additive-structure embedding (§5.2, pp. 25–26):**
   `embedVal W a i = i * W + a[i]` embeds a partial sequence `a : ℤ → Option ℝ` on `[-n, n]`
   into a `(2 * Δ)`-spaced set `indexedSet n W a` preserving 3-sums, additive quadruples, and
   5-tuples identically (`embed_threeSum_iff`, `embed_quad_iff`, `embed_fiveTuple_iff`).
2. **Approximation threshold & `P ⊔ Q ⊔ U` decomposition (combinatorial steps of Lemmas 5.3-5.4,
   Corollary 5.5, Lemma 5.6, §5.3, pp. 26-28; sampling algorithm omitted):**
   * `exists_approx_threshold` establishes the exact combinatorial trichotomy
     (`#(convIdxTriples n) ≤ K * #(approxConvTriples n a 0)`,
     `K * #(validConvTriples n a) < #(convIdxTriples n)`, or `Δ > 0` with
     `K * #(approxConvTriples n a Δ) < #(convIdxTriples n) ≤ K * #(approxConvTriples n a (2 * Δ))`).
   * `exists_conv_PQU_decomp` partitions `activeDom n a = P ⊔ Q ⊔ U` with popular/quasi-popular
     representation lower bounds and unpopular energy upper bounds.
   * `conv_four_type_cover`, `card_nonPop_approxConv_le`, and `popular_card_lower_bound` prove the
     4-type cover and `2 * K * (#P) ^ 2 ≥ (n + 1) ^ 2` (`#P = Ω(n / √K)`).
3. **Type 1 & Type 2 hashing steps (a step of Lemmas 5.7-5.8, §5.4, pp. 29-31):**
   `conv_pop_hash_to_int_listing`, `type1_to_int_listing`, and `type2_to_int_listing` reuse
   `ComposedPopHash` (from `RealToConv.lean`) while retaining the explicit Lemma 3.9
   `convPopHashBound` inner-hash bound and Bertrand-bounded seed cardinality, achieving
   `1 / (2 * 27 * 25 ^ 3)` simultaneous completeness and zero false positives outside `±Δ`, and
   bounding hashed preimage zero-sum triples by `K * #preimages < #(convIdxTriples n)` (Type 1)
   and `L * (#preimages) ^ 2 ≤ 9 * (2 * n + 1) ^ 4` (Type 2).
4. **Type 3 Fredman's trick for convolutions (a step of Lemmas 5.9–5.10, §5.5, pp. 31–33):**
   `card_fiveTuples_slice_sq_le` and `card_fiveTuples_le` bound 5-tuples by
   `3 * (2 * n + 1) ^ 4 / √M`, `type3_fredman_completeness` proves `4 * L * hitCount ≥ (#P) ^ 2`,
   and `type3_fredman_expected_work` proves average work `≤ 3 * (2 * n + 1) ^ 2 / √M`.
5. **Single peeling round, round-count bound & exponent inequalities (steps of Theorem 5.1,
   §5.6, pp. 24, 33–34):** `peeling_rounds_sq_le` proves `I ^ 2 ≤ 8 * K` peeling rounds,
   `conv3Sum_peeling_round` packages one peeling round, and `convToInt_exponent_transfer` proves
   the numerical `2 - ε ↦ 2 - ε ^ 2 / (80 * D)` inequalities on the chosen work terms (with
   `M = L ^ 2 * K ^ 4` reflecting Lemma 5.6's factor-`K` lower bound).

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.idxDom`,
  `Cslib.Algorithms.ThreeSum.RealToInt.activeDom`,
  `Cslib.Algorithms.ThreeSum.RealToInt.embedVal`,
  `Cslib.Algorithms.ThreeSum.RealToInt.indexedSet`: §5.2 indexed-sequence embedding.
* `Cslib.Algorithms.ThreeSum.RealToInt.ConvPQUDecomp`: Corollary 5.5 `P ⊔ Q ⊔ U` partition.
* `Cslib.Algorithms.ThreeSum.RealToInt.convPopHashBound`: explicit Lemma 3.9 integer-hash bound
  at `C = 200, t = 1`.
* `Cslib.Algorithms.ThreeSum.RealToInt.fredmanCandidates`: §5.5 Type-3 Fredman filter.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.exists_approx_threshold`: combinatorial trichotomy step of
  Lemma 5.3 (sampling algorithm omitted).
* `Cslib.Algorithms.ThreeSum.RealToInt.exists_conv_PQU_decomp`: Lemma 5.4 & Corollary 5.5.
* `Cslib.Algorithms.ThreeSum.RealToInt.card_nonPop_approxConv_le`,
  `Cslib.Algorithms.ThreeSum.RealToInt.popular_card_lower_bound`: Lemma 5.6.
* `Cslib.Algorithms.ThreeSum.RealToInt.type1_to_int_listing`,
  `Cslib.Algorithms.ThreeSum.RealToInt.type2_to_int_listing`: Lemmas 5.7 & 5.8.
* `Cslib.Algorithms.ThreeSum.RealToInt.card_fiveTuples_slice_sq_le`,
  `Cslib.Algorithms.ThreeSum.RealToInt.card_fiveTuples_le`,
  `Cslib.Algorithms.ThreeSum.RealToInt.type3_fredman_completeness`,
  `Cslib.Algorithms.ThreeSum.RealToInt.type3_fredman_expected_work`: Lemmas 5.9 & 5.10.
* `Cslib.Algorithms.ThreeSum.RealToInt.peeling_rounds_sq_le`,
  `Cslib.Algorithms.ThreeSum.RealToInt.conv3Sum_peeling_round`,
  `Cslib.Algorithms.ThreeSum.RealToInt.convToInt_exponent_transfer`: supporting steps for
  Theorem 5.1 (pp. 24, 33–34).

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], §1.1 (p. 3), §2.2 (p. 9), and §5.2–§5.6 (Theorem 5.1,
  Lemmas 5.3–5.10, Corollary 5.5, pp. 24–34).
-/

public section

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset Cslib.Algorithms.ThreeSum

/-! ### Section 5.2: Indexed Sequences and the Embedding `ι_a(i) = i * W + a[i]` -/

/-- Symmetric index interval `[-n, n]` for convolution sequences. -/
@[expose] def idxDom (n : ℕ) : Finset ℤ := Finset.Icc (-(n : ℤ)) n

/-- Active (non-`⊥`) indices of a partial sequence `a : ℤ → Option ℝ` on `[-n, n]`. -/
@[expose] def activeDom (n : ℕ) (a : ℤ → Option ℝ) : Finset ℤ :=
  (idxDom n).filter fun i => (a i).isSome

/-- Separation multiplier `W = 20 * (1 + max Δ 0 + ∑ |a[i]|)` ensuring exact additive
equivalence between `a` and `indexedSet n W a` for 3-sums, 4-tuples, and 5-tuples. -/
@[expose] def seqEmbedScale (n : ℕ) (a : ℤ → Option ℝ) (Δ : ℝ) : ℝ :=
  20 * (1 + max Δ 0 + ∑ i ∈ idxDom n, (a i).elim 0 (fun x => |x|))

/-- Embedding `ι_a(i) = i * W + a[i]` (§5.2 of [FischerPolakSchmidt2026], p. 25). -/
@[expose] def embedVal (W : ℝ) (a : ℤ → Option ℝ) (i : ℤ) : ℝ :=
  (i : ℝ) * W + (a i).getD 0

open Classical in
/-- Indexed real set `I_a = {ι_a(i) | i ∈ activeDom n a}`. -/
@[expose] noncomputable def indexedSet (n : ℕ) (W : ℝ) (a : ℤ → Option ℝ) : Finset ℝ :=
  (activeDom n a).image (embedVal W a)

private theorem card_idxDom (n : ℕ) : #(idxDom n) = 2 * n + 1 := by
  unfold idxDom; rw [Int.card_Icc]; omega

private theorem card_activeDom_le (n : ℕ) (a : ℤ → Option ℝ) : #(activeDom n a) ≤ 2 * n + 1 :=
  (card_filter_le _ _).trans_eq (card_idxDom n)

private theorem abs_getD_lt_div20 {n : ℕ} {a : ℤ → Option ℝ} {Δ : ℝ} {i : ℤ}
    (hi : i ∈ idxDom n) : |(a i).getD 0| < seqEmbedScale n a Δ / 20 - max Δ 0 := by
  have hterm : ∀ j, 0 ≤ (a j).elim 0 (fun x => |x|) := fun j => by cases a j <;> simp [abs_nonneg]
  have hle := Finset.single_le_sum (fun j _ => hterm j) hi
  have hget : |(a i).getD 0| = (a i).elim 0 (fun x => |x|) := by cases a i <;> simp
  unfold seqEmbedScale
  linarith

private theorem seqEmbedScale_pos (n : ℕ) (a : ℤ → Option ℝ) (Δ : ℝ) : 0 < seqEmbedScale n a Δ := by
  unfold seqEmbedScale
  have h1 : 0 ≤ max Δ 0 := le_max_right Δ 0
  have h2 : 0 ≤ ∑ i ∈ idxDom n, (a i).elim 0 (fun x => |x|) :=
    Finset.sum_nonneg fun j _ => by cases a j <;> simp [abs_nonneg]
  linarith

/-- Key separation lemma: if `|k * W + r| ≤ 2 * Δ` with `|r| < W / 2 - 2 * Δ` and
`W ≥ seqEmbedScale`, then the integer coefficient `k` must vanish. -/
private theorem int_coeff_zero_of_embed_bound {n : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) {k : ℤ} {r : ℝ}
    (hr : |r| < 5 * (seqEmbedScale n a Δ / 20 - max Δ 0))
    (hbound : |(k : ℝ) * W + r| ≤ 2 * Δ) : k = 0 := by
  have hWpos : 0 < seqEmbedScale n a Δ := seqEmbedScale_pos n a Δ
  have hmax : max Δ 0 = Δ := max_eq_left hΔ
  rw [hmax] at hr
  by_contra hk
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hmul : W ≤ |(k : ℝ) * W| := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < W)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 (by linarith : 0 ≤ W)
  have htri2 : |(k : ℝ) * W| - |r| ≤ |(k : ℝ) * W + r| := by
    have := abs_sub_abs_le_abs_sub ((k : ℝ) * W) (-r)
    simp only [sub_neg_eq_add, abs_neg] at this
    exact this
  linarith

/-- Shared injectivity/spacing step: two active indices whose embedded values lie within `2 * Δ`
must coincide. -/
private theorem eq_of_embedVal_sub_le {n : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) {i j : ℤ}
    (hi : i ∈ activeDom n a) (hj : j ∈ activeDom n a)
    (hdist : |embedVal W a i - embedVal W a j| ≤ 2 * Δ) : i = j := by
  have h1 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hi).1
  have h2 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hj).1
  have hr : |(a i).getD 0 - (a j).getD 0| < 5 * (seqEmbedScale n a Δ / 20 - max Δ 0) := by
    have := abs_sub ((a i).getD 0) ((a j).getD 0)
    linarith [abs_nonneg ((a i).getD 0), abs_nonneg ((a j).getD 0)]
  have hbd : |((i - j : ℤ) : ℝ) * W + ((a i).getD 0 - (a j).getD 0)| ≤ 2 * Δ := by
    have : ((i - j : ℤ) : ℝ) * W + ((a i).getD 0 - (a j).getD 0) =
        embedVal W a i - embedVal W a j := by
      unfold embedVal; push_cast; ring
    rwa [this]
  have hk0 := int_coeff_zero_of_embed_bound hΔ hW hr hbd
  omega

private theorem embedVal_injOn {n : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) :
    Set.InjOn (embedVal W a) (activeDom n a) := fun _ hi _ hj heq =>
  eq_of_embedVal_sub_le hΔ hW hi hj (by rw [heq, sub_self, abs_zero]; linarith)

private theorem indexedSet_isSpaced {n : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) :
    IsSpaced (2 * Δ) (indexedSet n W a) := by
  classical
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  have hsub : {y ∈ indexedSet n W a | |embedVal W a i - y| ≤ 2 * Δ} ⊆ {embedVal W a i} := by
    intro y hy
    obtain ⟨hyI, hdist⟩ := mem_filter.mp hy
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hyI
    exact mem_singleton.mpr (by rw [eq_of_embedVal_sub_le hΔ hW hi hj hdist])
  exact (card_le_card hsub).trans_eq (card_singleton _)

theorem embed_threeSum_iff {n : ℕ} {a : ℤ → Option ℝ} {Δ W δ : ℝ}
    (hΔ : 0 ≤ Δ) (hδ : δ ≤ 2 * Δ) (hW : seqEmbedScale n a Δ ≤ W)
    {i j k : ℤ} (hi : i ∈ activeDom n a) (hj : j ∈ activeDom n a) (hk : k ∈ activeDom n a) :
    |embedVal W a i + embedVal W a j + embedVal W a k| ≤ δ ↔
      i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ δ := by
  have h1 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hi).1
  have h2 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hj).1
  have h3 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hk).1
  have hrew : embedVal W a i + embedVal W a j + embedVal W a k =
      ((i + j + k : ℤ) : ℝ) * W + ((a i).getD 0 + (a j).getD 0 + (a k).getD 0) := by
    unfold embedVal; push_cast; ring
  constructor
  · intro hle
    have hr : |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| <
        5 * (seqEmbedScale n a Δ / 20 - max Δ 0) := by
      have := abs_add_three ((a i).getD 0) ((a j).getD 0) ((a k).getD 0)
      linarith [abs_nonneg ((a i).getD 0)]
    have h0 := int_coeff_zero_of_embed_bound hΔ hW hr (by rw [← hrew]; linarith)
    refine ⟨h0, ?_⟩
    rw [hrew, h0, Int.cast_zero, zero_mul, zero_add] at hle
    exact hle
  · rintro ⟨h0, hle⟩
    rw [hrew, h0, Int.cast_zero, zero_mul, zero_add]
    exact hle

theorem embed_quad_iff {n : ℕ} {a : ℤ → Option ℝ} {Δ W δ : ℝ}
    (hΔ : 0 ≤ Δ) (hδ : δ ≤ 2 * Δ) (hW : seqEmbedScale n a Δ ≤ W)
    {i j k l : ℤ} (hi : i ∈ activeDom n a) (hj : j ∈ activeDom n a)
    (hk : k ∈ activeDom n a) (hl : l ∈ activeDom n a) :
    |embedVal W a i + embedVal W a j - (embedVal W a k + embedVal W a l)| ≤ δ ↔
      i + j = k + l ∧ |(a i).getD 0 + (a j).getD 0 - ((a k).getD 0 + (a l).getD 0)| ≤ δ := by
  have h1 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hi).1
  have h2 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hj).1
  have h3 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hk).1
  have h4 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hl).1
  have hrew : embedVal W a i + embedVal W a j - (embedVal W a k + embedVal W a l) =
      ((i + j - (k + l) : ℤ) : ℝ) * W +
        ((a i).getD 0 + (a j).getD 0 - ((a k).getD 0 + (a l).getD 0)) := by
    unfold embedVal; push_cast; ring
  constructor
  · intro hle
    have hr : |(a i).getD 0 + (a j).getD 0 - ((a k).getD 0 + (a l).getD 0)| <
        5 * (seqEmbedScale n a Δ / 20 - max Δ 0) := by
      have t1 := abs_sub ((a i).getD 0 + (a j).getD 0) ((a k).getD 0 + (a l).getD 0)
      have t2 := abs_add_le ((a i).getD 0) ((a j).getD 0)
      have t3 := abs_add_le ((a k).getD 0) ((a l).getD 0)
      linarith [abs_nonneg ((a i).getD 0)]
    have h0 := int_coeff_zero_of_embed_bound hΔ hW hr (by rw [← hrew]; linarith)
    refine ⟨by omega, ?_⟩
    rw [hrew, h0, Int.cast_zero, zero_mul, zero_add] at hle
    exact hle
  · rintro ⟨heq, hle⟩
    have h0 : i + j - (k + l) = 0 := by omega
    rw [hrew, h0, Int.cast_zero, zero_mul, zero_add]
    exact hle

theorem embed_fiveTuple_iff {n : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W)
    {j k p q r : ℤ} (hj : j ∈ activeDom n a) (hk : k ∈ activeDom n a)
    (hp : p ∈ activeDom n a) (hq : q ∈ activeDom n a) (hr : r ∈ activeDom n a) :
    |embedVal W a j + embedVal W a k + embedVal W a p + embedVal W a q - embedVal W a r| ≤ 2 * Δ ↔
      j + k + p + q = r ∧
      |(a j).getD 0 + (a k).getD 0 + (a p).getD 0 + (a q).getD 0 - (a r).getD 0| ≤ 2 * Δ := by
  have h1 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hj).1
  have h2 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hk).1
  have h3 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hp).1
  have h4 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hq).1
  have h5 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hr).1
  have hrew : embedVal W a j + embedVal W a k + embedVal W a p + embedVal W a q - embedVal W a r =
      ((j + k + p + q - r : ℤ) : ℝ) * W +
        ((a j).getD 0 + (a k).getD 0 + (a p).getD 0 + (a q).getD 0 - (a r).getD 0) := by
    unfold embedVal; push_cast; ring
  constructor
  · intro hle
    have hrb : |(a j).getD 0 + (a k).getD 0 + (a p).getD 0 + (a q).getD 0 - (a r).getD 0| <
        5 * (seqEmbedScale n a Δ / 20 - max Δ 0) := by
      have t1 := abs_sub ((a j).getD 0 + (a k).getD 0 + (a p).getD 0 + (a q).getD 0) ((a r).getD 0)
      have t2 := abs_add_le ((a j).getD 0 + (a k).getD 0 + (a p).getD 0) ((a q).getD 0)
      have t3 := abs_add_three ((a j).getD 0) ((a k).getD 0) ((a p).getD 0)
      linarith
    have h0 := int_coeff_zero_of_embed_bound hΔ hW hrb (by rwa [← hrew])
    refine ⟨by omega, ?_⟩
    rw [hrew, h0, Int.cast_zero, zero_mul, zero_add] at hle
    exact hle
  · rintro ⟨heq, hle⟩
    have h0 : j + k + p + q - r = 0 := by omega
    rw [hrew, h0, Int.cast_zero, zero_mul, zero_add]
    exact hle

/-! ### Section 5.3: Approximation Threshold, `P ⊔ Q ⊔ U` Decomposition, and `|P| = Ω(n / √K)` -/

/-- All index triples `(i, j, k) ∈ [-n, n] ^ 3` satisfying `i + j + k = 0`. -/
@[expose] def convIdxTriples (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (idxDom n ×ˢ idxDom n ×ˢ idxDom n).filter fun (i, j, k) => i + j + k = 0

/-- All active (non-`⊥`) convolution triples for `a` on `[-n, n]`. -/
@[expose] def validConvTriples (n : ℕ) (a : ℤ → Option ℝ) : Finset (ℤ × ℤ × ℤ) :=
  (activeDom n a ×ˢ activeDom n a ×ˢ activeDom n a).filter fun (i, j, k) => i + j + k = 0

open Classical in
/-- All `Δ`-approximate convolution triples for `a` on `[-n, n]`. -/
@[expose] noncomputable def approxConvTriples (n : ℕ) (a : ℤ → Option ℝ) (Δ : ℝ) :
    Finset (ℤ × ℤ × ℤ) :=
  (validConvTriples n a).filter fun (i, j, k) => |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ Δ

private theorem card_convIdxTriples_bounds (n : ℕ) :
    (n + 1) ^ 2 ≤ #(convIdxTriples n) ∧ #(convIdxTriples n) ≤ (2 * n + 1) ^ 2 := by
  constructor
  · have hc1 : #(Finset.Icc (0 : ℤ) n) = n + 1 := by rw [Int.card_Icc]; omega
    have hc2 : #(Finset.Icc (-(n : ℤ)) 0) = n + 1 := by rw [Int.card_Icc]; omega
    have hcard : #(Finset.Icc (0 : ℤ) n ×ˢ Finset.Icc (-(n : ℤ)) 0) = (n + 1) ^ 2 := by
      rw [card_product, hc1, hc2, sq]
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun (i, j) => (i, j, -(i + j))) ?_ ?_
    · rintro ⟨i, j⟩ hij
      have hi := mem_Icc.mp (mem_product.mp hij).1
      have hj := mem_Icc.mp (mem_product.mp hij).2
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr (show -(n : ℤ) ≤ i ∧ i ≤ n by omega),
         mem_product.mpr ⟨mem_Icc.mpr (show -(n : ℤ) ≤ j ∧ j ≤ n by omega),
           mem_Icc.mpr (show -(n : ℤ) ≤ -(i + j) ∧ -(i + j) ≤ n by omega)⟩⟩, by ring⟩
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1
  · refine (Finset.card_le_card_of_injOn (fun (i, j, _) => (i, j))
      (fun t ht => mem_product.mpr ⟨(mem_product.mp (mem_filter.mp ht).1).1,
        (mem_product.mp (mem_product.mp (mem_filter.mp ht).1).2).1⟩) ?_).trans
      (by rw [card_product, card_idxDom, sq])
    rintro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hs1 : i₁ + j₁ + k₁ = 0 := (mem_filter.mp h₁).2
    have hs2 : i₁ + j₁ + k₂ = 0 := (mem_filter.mp h₂).2
    have hk : k₁ = k₂ := by omega
    exact Prod.ext rfl (Prod.ext rfl hk)

/-- Sorted-list prefix count bounds for Lemma 5.3: if `L` is a nodup list sorted by `key`,
`r ≥ 1`, and `v = key L[r - 1]`, then at least `r` elements satisfy `key t ≤ v`, and whenever
`0 < v`, strictly fewer than `r` elements satisfy `key t ≤ v / 2`. -/
private theorem approxConv_sorted_prefix_bounds {n r : ℕ} {a : ℤ → Option ℝ}
    {L : List (ℤ × ℤ × ℤ)} (hr : 1 ≤ r) (hrL : r ≤ L.length) (hnd : L.Nodup)
    (hmemL : ∀ t, t ∈ L ↔ t ∈ validConvTriples n a)
    (hsort : L.Pairwise (fun u v =>
      |(a u.1).getD 0 + (a u.2.1).getD 0 + (a u.2.2).getD 0| ≤
      |(a v.1).getD 0 + (a v.2.1).getD 0 + (a v.2.2).getD 0|)) :
    let v := |(a (L[r - 1]'(by omega)).1).getD 0 + (a (L[r - 1]'(by omega)).2.1).getD 0 +
      (a (L[r - 1]'(by omega)).2.2).getD 0|
    r ≤ #(approxConvTriples n a v) ∧ (0 < v → #(approxConvTriples n a (v / 2)) ≤ r - 1) := by
  classical
  dsimp only
  have hrm1_lt : r - 1 < L.length := by omega
  set piv := L[r - 1]'hrm1_lt
  set v := |(a piv.1).getD 0 + (a piv.2.1).getD 0 + (a piv.2.2).getD 0|
  constructor
  · have hsub : (L.take r).toFinset ⊆ approxConvTriples n a v := by
      intro t ht
      obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp ht)
      rw [List.length_take] at hidx_lt
      rw [List.getElem_take] at hget
      have htV : t ∈ validConvTriples n a := (hmemL t).mp (hget ▸ List.getElem_mem (by omega))
      refine mem_filter.mpr ⟨htV, ?_⟩
      rw [← hget]
      rcases eq_or_lt_of_le (show idx ≤ r - 1 by omega) with rfl | hlt
      · exact le_refl _
      · exact List.pairwise_iff_getElem.mp hsort idx (r - 1) (by omega) hrm1_lt hlt
    have hcard_take : #(L.take r).toFinset = r := by
      rw [List.toFinset_card_of_nodup hnd.take, List.length_take]
      omega
    exact hcard_take ▸ card_le_card hsub
  · intro hv_pos
    have hsub : approxConvTriples n a (v / 2) ⊆ (L.take (r - 1)).toFinset := by
      intro t ht
      obtain ⟨htV, hkey⟩ := mem_filter.mp ht
      have htL : t ∈ L := (hmemL t).mpr htV
      have hidx_lt : L.idxOf t < L.length := List.idxOf_lt_length_iff.mpr htL
      have hidx_lt_rm1 : L.idxOf t < r - 1 := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have htp : t = piv := by
            rw [← List.getElem_idxOf hidx_lt]
            simp only [piv, heq]
          rw [htp] at hkey
          dsimp only [v] at hkey
          linarith
        · have hle := List.pairwise_iff_getElem.mp hsort (r - 1) (L.idxOf t) hrm1_lt hidx_lt hgt
          rw [List.getElem_idxOf hidx_lt] at hle
          dsimp only [piv, v] at hle hkey
          linarith
      refine List.mem_toFinset.mpr ?_
      have hget : (L.take (r - 1))[L.idxOf t]'(by rw [List.length_take]; omega) = t := by
        rw [List.getElem_take, List.getElem_idxOf]
      exact hget ▸ List.getElem_mem _
    exact (card_le_card hsub).trans
      ((List.toFinset_card_le _).trans (by rw [List.length_take]; omega))

/-- **Combinatorial Approximation Threshold Trichotomy** (combinatorial trichotomy step of
[FischerPolakSchmidt2026], Lemma 5.3, p. 26; sampling algorithm omitted): for any sequence `a` on
`[-n, n]` and parameter `K ≥ 1`, either:
1. at least a `1 / K` fraction of index triples are exact zero-sums
   (`#(convIdxTriples n) ≤ K * #(approxConvTriples n a 0)`), OR
2. `K * #(validConvTriples n a) < #(convIdxTriples n)`, OR
3. there exists `Δ > 0` with `K * #(approxConvTriples n a Δ) < #(convIdxTriples n)` and
   `#(convIdxTriples n) ≤ K * #(approxConvTriples n a (2 * Δ))`. -/
theorem exists_approx_threshold (n : ℕ) (a : ℤ → Option ℝ) {K : ℕ} (hK : 1 ≤ K) :
    #(convIdxTriples n) ≤ K * #(approxConvTriples n a 0) ∨
    K * #(validConvTriples n a) < #(convIdxTriples n) ∨
    ∃ Δ : ℝ, 0 < Δ ∧
      K * #(approxConvTriples n a Δ) < #(convIdxTriples n) ∧
      #(convIdxTriples n) ≤ K * #(approxConvTriples n a (2 * Δ)) := by
  classical
  set N := #(convIdxTriples n)
  have hN_pos : 1 ≤ N :=
    le_trans (Nat.one_le_pow 2 (n + 1) (Nat.succ_pos n)) (card_convIdxTriples_bounds n).1
  set r := (N + K - 1) / K
  have hr_pos : 1 ≤ r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hKr_ge : N ≤ K * r := by
    have h1 := Nat.div_add_mod (N + K - 1) K
    have h2 := Nat.mod_lt (N + K - 1) (by omega : 0 < K)
    change N ≤ K * ((N + K - 1) / K)
    omega
  have hKr_pred : K * (r - 1) < N := by
    have h1 : K * r ≤ N + K - 1 := Nat.mul_div_le (N + K - 1) K
    have hrew : K * r = K * (r - 1) + K := by rw [← mul_add_one, Nat.sub_add_cancel hr_pos]
    omega
  by_cases hfew : #(validConvTriples n a) < r
  · exact Or.inr (Or.inl ((Nat.mul_le_mul_left K
      (by omega : #(validConvTriples n a) ≤ r - 1)).trans_lt hKr_pred))
  · have hr_le : r ≤ #(validConvTriples n a) := Nat.le_of_not_lt hfew
    let key (t : ℤ × ℤ × ℤ) : ℝ := |(a t.1).getD 0 + (a t.2.1).getD 0 + (a t.2.2).getD 0|
    let leKey : (ℤ × ℤ × ℤ) → (ℤ × ℤ × ℤ) → Bool := fun u v => decide (key u ≤ key v)
    set L := (validConvTriples n a).toList.mergeSort leKey
    have hperm : L.Perm (validConvTriples n a).toList := List.mergeSort_perm _ _
    have hlen : L.length = #(validConvTriples n a) := by
      rw [hperm.length_eq, Finset.length_toList]
    have hnd : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
    have hmemL : ∀ t, t ∈ L ↔ t ∈ validConvTriples n a := fun t => by
      rw [hperm.mem_iff, Finset.mem_toList]
    have hsort : L.Pairwise (fun u v => key u ≤ key v) := by
      have hp := List.pairwise_mergeSort (le := leKey) (l := (validConvTriples n a).toList)
        (fun _ _ _ hxy hyz => by simp only [leKey, decide_eq_true_eq] at *; exact hxy.trans hyz)
        (fun _ _ => by simp only [leKey, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
      exact hp.imp fun h => decide_eq_true_eq.mp h
    have hrm1_lt : r - 1 < L.length := by omega
    set piv := L[r - 1]'hrm1_lt
    set v := key piv
    obtain ⟨hge_r, hle_rm1_of_pos⟩ :=
      approxConv_sorted_prefix_bounds hr_pos (by omega) hnd hmemL hsort
    by_cases hv0 : v = 0
    · exact Or.inl (hKr_ge.trans (Nat.mul_le_mul_left K (hv0 ▸ hge_r)))
    · right
      right
      have hv_pos : 0 < v := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hv0)
      refine ⟨v / 2, by linarith,
        (Nat.mul_le_mul_left K (hle_rm1_of_pos hv_pos)).trans_lt hKr_pred, ?_⟩
      rw [show 2 * (v / 2) = v by ring]
      exact hKr_ge.trans (Nat.mul_le_mul_left K hge_r)

/-- Pullback of `exists_popular_unpopular_decomp` through `embedVal W a` on any active subset `S`
([FischerPolakSchmidt2026], Lemma 5.4, p. 27). -/
private theorem exists_conv_popular_unpopular {n K : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) {S : Finset ℤ} (hS : S ⊆ activeDom n a) :
    ∃ P ⊆ S,
      (∀ i ∈ P, (#S) ^ 2 ≤
        4 * K * approxRepTriple (2 * Δ) (P.image (embedVal W a)) (embedVal W a i)) ∧
      K * approxEnergy (2 * Δ) (S.image (embedVal W a)) ((S \ P).image (embedVal W a)) ≤
        (#S) ^ 3 := by
  classical
  set emb := S.image (embedVal W a)
  have hinj : Set.InjOn (embedVal W a) S := (embedVal_injOn hΔ hW).mono hS
  have hemb_card : #emb = #S := card_image_of_injOn hinj
  obtain ⟨Phat, hPhat_sub, hpop, hE, _⟩ := exists_popular_unpopular_decomp (2 * Δ) emb K
  set P := S.filter fun i => embedVal W a i ∈ Phat
  have hP_sub : P ⊆ S := filter_subset _ _
  have hP_img : P.image (embedVal W a) = Phat := by
    ext x
    simp only [mem_image, mem_filter, P]
    constructor
    · rintro ⟨i, ⟨_, hx⟩, rfl⟩; exact hx
    · intro hx
      obtain ⟨i, hiS, rfl⟩ := mem_image.mp (hPhat_sub hx)
      exact ⟨i, ⟨hiS, hx⟩, rfl⟩
  have hU_img : (S \ P).image (embedVal W a) = emb \ Phat := by
    ext x
    simp only [mem_image, mem_sdiff, mem_filter, P, emb]
    constructor
    · rintro ⟨i, ⟨hiS, hi_not⟩, rfl⟩
      exact ⟨⟨i, hiS, rfl⟩, fun h => hi_not ⟨hiS, h⟩⟩
    · rintro ⟨⟨i, hiS, rfl⟩, hxnot⟩
      exact ⟨i, ⟨hiS, fun h => hxnot h.2⟩, rfl⟩
  refine ⟨P, hP_sub, ?_, ?_⟩
  · intro i hi
    have hx := hpop (embedVal W a i) (mem_filter.mp hi).2
    rwa [hemb_card, ← hP_img] at hx
  · rw [hU_img, ← hemb_card]
    exact hE

/-- Bundled `P ⊔ Q ⊔ U` partition of `activeDom n a` ([FischerPolakSchmidt2026], Corollary 5.5,
p. 27). -/
structure ConvPQUDecomp (n L M : ℕ) (a : ℤ → Option ℝ) (Δ W : ℝ) where
  /-- Popular indices `P`. -/
  P : Finset ℤ
  /-- Quasi-popular indices `Q`. -/
  Q : Finset ℤ
  /-- Unpopular indices `U`. -/
  U : Finset ℤ
  /-- `P` and `Q` are disjoint. -/
  disj_PQ : Disjoint P Q
  /-- `P ∪ Q` and `U` are disjoint. -/
  disj_PQU : Disjoint (P ∪ Q) U
  /-- `P ∪ Q ∪ U = activeDom n a`. -/
  union_eq : P ∪ Q ∪ U = activeDom n a
  /-- Popularity of `P`: `|P|^2 ≤ 4 * L * approxRepTriple (2Δ) ι(P) (ι i)`. -/
  pop_P : ∀ i ∈ P,
    (#P) ^ 2 ≤ 4 * L * approxRepTriple (2 * Δ) (P.image (embedVal W a)) (embedVal W a i)
  /-- Popularity of `P ∪ Q`: `|P ∪ Q|^2 ≤ 4 * M * approxRepTriple (2Δ) ι(P ∪ Q) (ι i)`. -/
  pop_PQ : ∀ i ∈ P ∪ Q,
    (#(P ∪ Q)) ^ 2 ≤ 4 * M * approxRepTriple (2 * Δ) ((P ∪ Q).image (embedVal W a)) (embedVal W a i)
  /-- Quasi-popular energy bound on `P ∪ Q`: `L * E^{±2Δ}(ι(P ∪ Q), ι(Q)) ≤ |activeDom|^3`. -/
  energy_Q : L * approxEnergy (2 * Δ) ((P ∪ Q).image (embedVal W a)) (Q.image (embedVal W a)) ≤
    (#(activeDom n a)) ^ 3
  /-- Unpopular energy bound on `activeDom`: `M * E^{±2Δ}(I_a, ι(U)) ≤ |activeDom|^3`. -/
  energy_U : M * approxEnergy (2 * Δ) (indexedSet n W a) (U.image (embedVal W a)) ≤
    (#(activeDom n a)) ^ 3

/-- **Popular / Quasi-Popular / Unpopular Decomposition** ([FischerPolakSchmidt2026],
Corollary 5.5, p. 27). -/
theorem exists_conv_PQU_decomp {n L M : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) :
    Nonempty (ConvPQUDecomp n L M a Δ W) := by
  classical
  obtain ⟨S, hS_sub, hS_pop, hS_E⟩ :=
    exists_conv_popular_unpopular (K := M) hΔ hW (Subset.rfl : activeDom n a ⊆ activeDom n a)
  obtain ⟨P, hP_sub, hP_pop, hP_E⟩ := exists_conv_popular_unpopular (K := L) hΔ hW hS_sub
  set Q := S \ P; set U := activeDom n a \ S
  have hPQ_eq : P ∪ Q = S := Finset.union_sdiff_of_subset hP_sub
  have hPQU_eq : P ∪ Q ∪ U = activeDom n a := by
    rw [hPQ_eq]; exact Finset.union_sdiff_of_subset hS_sub
  refine ⟨{
    P := P, Q := Q, U := U
    disj_PQ := disjoint_sdiff_self_right
    disj_PQU := by rw [hPQ_eq]; exact disjoint_sdiff_self_right
    union_eq := hPQU_eq
    pop_P := fun i hi => (Nat.pow_le_pow_left (card_le_card hP_sub) 2).trans (hP_pop i hi)
    pop_PQ := fun i hi => by
      rw [hPQ_eq] at hi ⊢
      exact (Nat.pow_le_pow_left (card_le_card hS_sub) 2).trans (hS_pop i hi)
    energy_Q := by
      rw [hPQ_eq]
      exact hP_E.trans (Nat.pow_le_pow_left (card_le_card hS_sub) 3)
    energy_U := hS_E
  }⟩

/-- **4-Type Solution Partition** ([FischerPolakSchmidt2026], §5.3, p. 27):
every active triple `(i, j, k) ∈ (activeDom n a) ^ 3` lies in Type 1 (`P ^ 3`),
Type 2 (at least one in `P`, one in `Q`, none in `U`), Type 3 (at least one in `P`, one in `U`),
or Type 4 (`(Q ∪ U) ^ 3`). -/
theorem conv_four_type_cover {n L M : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (d : ConvPQUDecomp n L M a Δ W) {i j k : ℤ}
    (hi : i ∈ activeDom n a) (hj : j ∈ activeDom n a) (hk : k ∈ activeDom n a) :
    (i ∈ d.P ∧ j ∈ d.P ∧ k ∈ d.P) ∨
    ((i ∈ d.P ∨ j ∈ d.P ∨ k ∈ d.P) ∧ (i ∈ d.Q ∨ j ∈ d.Q ∨ k ∈ d.Q) ∧
      i ∉ d.U ∧ j ∉ d.U ∧ k ∉ d.U) ∨
    ((i ∈ d.P ∨ j ∈ d.P ∨ k ∈ d.P) ∧ (i ∈ d.U ∨ j ∈ d.U ∨ k ∈ d.U)) ∨
    (i ∈ d.Q ∪ d.U ∧ j ∈ d.Q ∪ d.U ∧ k ∈ d.Q ∪ d.U) := by
  have hmem : ∀ x ∈ activeDom n a, x ∈ d.P ∨ x ∈ d.Q ∨ x ∈ d.U := fun x hx => by
    rw [← d.union_eq] at hx
    rcases mem_union.mp hx with hPQ | hU
    · rcases mem_union.mp hPQ with hP | hQ
      · exact Or.inl hP
      · exact Or.inr (Or.inl hQ)
    · exact Or.inr (Or.inr hU)
  by_cases hP : i ∈ d.P ∨ j ∈ d.P ∨ k ∈ d.P
  · by_cases hU : i ∈ d.U ∨ j ∈ d.U ∨ k ∈ d.U
    · exact Or.inr (Or.inr (Or.inl ⟨hP, hU⟩))
    · push Not at hU
      by_cases hQ : i ∈ d.Q ∨ j ∈ d.Q ∨ k ∈ d.Q
      · exact Or.inr (Or.inl ⟨hP, hQ, hU.1, hU.2.1, hU.2.2⟩)
      · push Not at hQ
        have inP : ∀ x ∈ activeDom n a, x ∉ d.Q → x ∉ d.U → x ∈ d.P := fun x hx hnq hnu => by
          rcases hmem x hx with h | h | h
          · exact h
          · exact absurd h hnq
          · exact absurd h hnu
        exact Or.inl ⟨inP i hi hQ.1 hU.1, inP j hj hQ.2.1 hU.2.1, inP k hk hQ.2.2 hU.2.2⟩
  · push Not at hP
    have inQU : ∀ x ∈ activeDom n a, x ∉ d.P → x ∈ d.Q ∪ d.U := fun x hx hnp => by
      rcases hmem x hx with h | h | h
      · exact absurd h hnp
      · exact mem_union_left _ h
      · exact mem_union_right _ h
    exact Or.inr (Or.inr (Or.inr ⟨inQU i hi hP.1, inQU j hj hP.2.1, inQU k hk hP.2.2⟩))

/-- Helper: count `2Δ`-approximate convolution triples inside `A₁ × A₂ × A₃` via
`approxThreeSumCount_sq_le_energy`. -/
private theorem card_approxConv_box_sq_le {n : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) {S₁ S₂ S₃ : Finset ℤ}
    (h1 : S₁ ⊆ activeDom n a) (h2 : S₂ ⊆ activeDom n a) (h3 : S₃ ⊆ activeDom n a) :
    (#((S₁ ×ˢ S₂ ×ˢ S₃).filter fun (i, j, k) =>
      i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ)) ^ 2 ≤
      9 * (#S₃) * approxEnergy (2 * Δ) (S₁.image (embedVal W a)) (S₂.image (embedVal W a)) := by
  classical
  have hinj := embedVal_injOn hΔ hW
  set T := (S₁ ×ˢ S₂ ×ˢ S₃).filter fun (i, j, k) =>
    i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ
  have hcard_le : #T ≤ approxThreeSumCount (2 * Δ)
      (S₁.image (embedVal W a)) (S₂.image (embedVal W a)) (S₃.image (embedVal W a)) := by
    refine Finset.card_le_card_of_injOn
      (fun (i, j, k) => (embedVal W a i, embedVal W a j, embedVal W a k)) ?_ ?_
    · rintro ⟨i, j, k⟩ ht
      obtain ⟨hp, hijk, habs⟩ := mem_filter.mp ht
      obtain ⟨hi, hjk⟩ := mem_product.mp hp; obtain ⟨hj, hk⟩ := mem_product.mp hjk
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hi,
        mem_product.mpr ⟨mem_image_of_mem _ hj, mem_image_of_mem _ hk⟩⟩, ?_⟩
      exact (embed_threeSum_iff hΔ (le_refl _) hW (h1 hi) (h2 hj) (h3 hk)).mpr ⟨hijk, habs⟩
    · rintro ⟨i₁, j₁, k₁⟩ ht₁ ⟨i₂, j₂, k₂⟩ ht₂ heq
      obtain ⟨hi1, hjk1⟩ := mem_product.mp (mem_filter.mp ht₁).1
      obtain ⟨hj1, hk1⟩ := mem_product.mp hjk1
      obtain ⟨hi2, hjk2⟩ := mem_product.mp (mem_filter.mp ht₂).1
      obtain ⟨hj2, hk2⟩ := mem_product.mp hjk2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (hinj (h1 hi1) (h1 hi2) heq.1)
        (Prod.ext (hinj (h2 hj1) (h2 hj2) heq.2.1) (hinj (h3 hk1) (h3 hk2) heq.2.2))
  have hsp3 : IsSpaced (2 * Δ) (S₃.image (embedVal W a)) :=
    (indexedSet_isSpaced hΔ hW).mono_subset (image_subset_image h3)
  have hsq := approxThreeSumCount_sq_le_energy (by linarith : 0 ≤ 2 * Δ) hsp3
    (A := S₁.image (embedVal W a)) (B := S₂.image (embedVal W a))
  have hc3 : #(S₃.image (embedVal W a)) = #S₃ := card_image_of_injOn (hinj.mono h3)
  rw [hc3, mul_one] at hsq
  exact (Nat.pow_le_pow_left hcard_le 2).trans hsq

/-- Non-Type-1 `2Δ`-approximate convolution triples split by coordinate symmetry into at most
3 copies touching `d.U` and 3 copies inside `d.P ∪ d.Q` touching `d.Q`. -/
theorem card_nonPop_approxConv_le {n L M : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (d : ConvPQUDecomp n L M a Δ W) :
    #((approxConvTriples n a (2 * Δ)).filter fun (i, j, k) => ¬(i ∈ d.P ∧ j ∈ d.P ∧ k ∈ d.P)) ≤
      3 * #((activeDom n a ×ˢ d.U ×ˢ activeDom n a).filter fun (i, j, k) =>
        i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ) +
      3 * #(((d.P ∪ d.Q) ×ˢ d.Q ×ˢ (d.P ∪ d.Q)).filter fun (i, j, k) =>
        i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ) := by
  classical
  set TU := (activeDom n a ×ˢ d.U ×ˢ activeDom n a).filter fun (i, j, k) =>
    i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ
  set TQ := ((d.P ∪ d.Q) ×ˢ d.Q ×ˢ (d.P ∪ d.Q)).filter fun (i, j, k) =>
    i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ
  let rot1 (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (t.2.1, t.1, t.2.2)
  let rot2 (t : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ := (t.1, t.2.2, t.2.1)
  have rot_cover : ∀ (D E : Finset ℤ) {i j k : ℤ}, i ∈ D → j ∈ D → k ∈ D →
      i + j + k = 0 → |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ →
      (i ∈ E ∨ j ∈ E ∨ k ∈ E) →
      let T := (D ×ˢ E ×ˢ D).filter fun (u, v, w) =>
        u + v + w = 0 ∧ |(a u).getD 0 + (a v).getD 0 + (a w).getD 0| ≤ 2 * Δ
      (i, j, k) ∈ T ∪ T.image rot1 ∪ T.image rot2 := by
    intro D E i j k hi hj hk hijk habs hE
    dsimp only
    rcases hE with hiE | hjE | hkE
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(j, i, k),
        mem_filter.mpr ⟨mem_product.mpr ⟨hj, mem_product.mpr ⟨hiE, hk⟩⟩, by dsimp only; omega, by
          dsimp only; simpa only [show (a j).getD 0 + (a i).getD 0 + (a k).getD 0 =
            (a i).getD 0 + (a j).getD 0 + (a k).getD 0 by ring] using habs⟩, rfl⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hjE, hk⟩⟩, hijk, habs⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(i, k, j),
        mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hkE, hj⟩⟩, by dsimp only; omega, by
          dsimp only; simpa only [show (a i).getD 0 + (a k).getD 0 + (a j).getD 0 =
            (a i).getD 0 + (a j).getD 0 + (a k).getD 0 by ring] using habs⟩, rfl⟩)
  have hsub : ((approxConvTriples n a (2 * Δ)).filter fun (i, j, k) =>
      ¬(i ∈ d.P ∧ j ∈ d.P ∧ k ∈ d.P)) ⊆
      TU ∪ TU.image rot1 ∪ TU.image rot2 ∪ (TQ ∪ TQ.image rot1 ∪ TQ.image rot2) := by
    rintro ⟨i, j, k⟩ ht
    obtain ⟨happrox, hnotP⟩ := mem_filter.mp ht
    obtain ⟨hvalid, habs⟩ := mem_filter.mp happrox
    obtain ⟨hp, hijk⟩ := mem_filter.mp hvalid
    obtain ⟨hi, hjk⟩ := mem_product.mp hp; obtain ⟨hj, hk⟩ := mem_product.mp hjk
    by_cases hU : i ∈ d.U ∨ j ∈ d.U ∨ k ∈ d.U
    · exact mem_union_left _ (rot_cover (activeDom n a) d.U hi hj hk hijk habs hU)
    · push Not at hU
      have inS : ∀ x ∈ activeDom n a, x ∉ d.U → x ∈ d.P ∪ d.Q := fun x hx hnu => by
        rw [← d.union_eq] at hx
        exact (mem_union.mp hx).elim id (fun hu => absurd hu hnu)
      have hiS := inS i hi hU.1; have hjS := inS j hj hU.2.1; have hkS := inS k hk hU.2.2
      have hQ : i ∈ d.Q ∨ j ∈ d.Q ∨ k ∈ d.Q := by
        by_contra hnq; push Not at hnq
        exact hnotP ⟨(mem_union.mp hiS).elim id (fun h => absurd h hnq.1),
          (mem_union.mp hjS).elim id (fun h => absurd h hnq.2.1),
          (mem_union.mp hkS).elim id (fun h => absurd h hnq.2.2)⟩
      exact mem_union_right _ (rot_cover (d.P ∪ d.Q) d.Q hiS hjS hkS hijk habs hQ)
  set Trest := (approxConvTriples n a (2 * Δ)).filter fun (i, j, k) =>
    ¬(i ∈ d.P ∧ j ∈ d.P ∧ k ∈ d.P)
  set U3 := TU ∪ TU.image rot1 ∪ TU.image rot2
  set Q3 := TQ ∪ TQ.image rot1 ∪ TQ.image rot2
  have hu0 : #Trest ≤ #U3 + #Q3 := by finset_card [Trest, U3, Q3]
  have hu1 : #U3 ≤ #TU + #(TU.image rot1) + #(TU.image rot2) := by
    dsimp only [U3]; finset_card [TU, TU.image rot1, TU.image rot2]
  have hu2 : #Q3 ≤ #TQ + #(TQ.image rot1) + #(TQ.image rot2) := by
    dsimp only [Q3]; finset_card [TQ, TQ.image rot1, TQ.image rot2]
  have h1 : #(TU.image rot1) ≤ #TU := card_image_le
  have h2 : #(TU.image rot2) ≤ #TU := card_image_le
  have h3 : #(TQ.image rot1) ≤ #TQ := card_image_le
  have h4 : #(TQ.image rot2) ≤ #TQ := card_image_le
  omega

/-- **Popular Set Size Lower Bound** ([FischerPolakSchmidt2026], Lemma 5.6, p. 28):
when `L ≤ M`, `20736 * K ^ 2 ≤ L`, and `#(convIdxTriples n) ≤ K * #(approxConvTriples n a (2 * Δ))`,
the non-Type-1 `2Δ`-approximate solutions number at most `18 * (2 * n + 1) ^ 2 / √L`, forcing
`2 * K * (#d.P) ^ 2 ≥ (n + 1) ^ 2` (i.e., `#d.P = Ω(n / √K)`). -/
theorem popular_card_lower_bound {n K L M : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) (hLM : L ≤ M)
    (hLK : 20736 * K ^ 2 ≤ L)
    (h2Δ : #(convIdxTriples n) ≤ K * #(approxConvTriples n a (2 * Δ)))
    (d : ConvPQUDecomp n L M a Δ W) :
    (n + 1) ^ 2 ≤ 2 * K * (#d.P) ^ 2 := by
  classical
  set A := activeDom n a
  set S := d.P ∪ d.Q
  have hS_sub : S ⊆ A := by
    dsimp only [A, S]
    rw [← d.union_eq]
    exact subset_union_left
  have hQ_sub : d.Q ⊆ A := (subset_union_right : d.Q ⊆ S).trans hS_sub
  have hU_sub : d.U ⊆ A := by
    dsimp only [A]
    rw [← d.union_eq]
    exact subset_union_right
  have hA_card : #A ≤ 2 * n + 1 := card_activeDom_le n a
  have hE_U : L * approxEnergy (2 * Δ) (A.image (embedVal W a)) (d.U.image (embedVal W a)) ≤
      (#A) ^ 3 :=
    (Nat.mul_le_mul_right _ hLM).trans d.energy_U
  set TU := (A ×ˢ d.U ×ˢ A).filter fun (i, j, k) =>
    i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ
  set TQ := (S ×ˢ d.Q ×ˢ S).filter fun (i, j, k) =>
    i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ
  have box_sq_le : ∀ {D E : Finset ℤ} (_hD : D ⊆ A) (_hE : E ⊆ A),
      L * approxEnergy (2 * Δ) (D.image (embedVal W a)) (E.image (embedVal W a)) ≤ (#A) ^ 3 →
      L * (#((D ×ˢ E ×ˢ D).filter fun (i, j, k) =>
        i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ)) ^ 2 ≤
        9 * (2 * n + 1) ^ 4 := fun {D E} hD hE hEn => by
    have h1 := card_approxConv_box_sq_le hΔ hW hD hE hD
    have hD_le : #D ≤ 2 * n + 1 := (card_le_card hD).trans hA_card
    calc L * _ ≤ 9 * #D * (L * approxEnergy (2 * Δ) (D.image (embedVal W a))
            (E.image (embedVal W a))) := by
          have := Nat.mul_le_mul_left L h1
          linarith
      _ ≤ 9 * #D * (#A) ^ 3 := Nat.mul_le_mul_left _ hEn
      _ ≤ 9 * (2 * n + 1) * (2 * n + 1) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 9 hD_le) (Nat.pow_le_pow_left hA_card 3)
      _ = 9 * (2 * n + 1) ^ 4 := by ring
  have hTU_sq : L * (#TU) ^ 2 ≤ 9 * (2 * n + 1) ^ 4 := box_sq_le Subset.rfl hU_sub hE_U
  have hTQ_sq : L * (#TQ) ^ 2 ≤ 9 * (2 * n + 1) ^ 4 := box_sq_le hS_sub hQ_sub d.energy_Q
  set T1 := (approxConvTriples n a (2 * Δ)).filter fun (i, j, k) => i ∈ d.P ∧ j ∈ d.P ∧ k ∈ d.P
  set Trest := (approxConvTriples n a (2 * Δ)).filter fun (i, j, k) =>
    ¬(i ∈ d.P ∧ j ∈ d.P ∧ k ∈ d.P)
  have hTrest_le : #Trest ≤ 3 * #TU + 3 * #TQ := card_nonPop_approxConv_le d
  have hTrest_sq : L * (#Trest) ^ 2 ≤ 324 * (2 * n + 1) ^ 4 := by
    have hcs : (#Trest) ^ 2 ≤ 18 * (#TU) ^ 2 + 18 * (#TQ) ^ 2 := by
      have hdiff : (0 : ℤ) ≤ ((#TU : ℤ) - #TQ) ^ 2 := sq_nonneg _
      zify at hTrest_le ⊢
      nlinarith
    calc L * (#Trest) ^ 2 ≤ 18 * (L * (#TU) ^ 2) + 18 * (L * (#TQ) ^ 2) := by nlinarith
      _ ≤ 18 * (9 * (2 * n + 1) ^ 4) + 18 * (9 * (2 * n + 1) ^ 4) := by nlinarith
      _ = 324 * (2 * n + 1) ^ 4 := by ring
  have hTrest_small : 2 * K * #Trest ≤ (n + 1) ^ 2 := by
    have h2n : 2 * n + 1 ≤ 2 * (n + 1) := by omega
    have hsq : (2 * K * #Trest) ^ 2 ≤ ((n + 1) ^ 2) ^ 2 := by
      have h1 : 4 * K ^ 2 * (#Trest) ^ 2 * 5184 ≤ L * (#Trest) ^ 2 := by
        have : 4 * K ^ 2 * 5184 = 20736 * K ^ 2 := by ring
        nlinarith
      have h2 : 324 * (2 * n + 1) ^ 4 ≤ 5184 * (n + 1) ^ 4 :=
        calc 324 * (2 * n + 1) ^ 4 ≤ 324 * (2 * (n + 1)) ^ 4 :=
              Nat.mul_le_mul_left 324 (Nat.pow_le_pow_left h2n 4)
          _ = 5184 * (n + 1) ^ 4 := by ring
      have h3 : 5184 * (2 * K * #Trest) ^ 2 ≤ 5184 * ((n + 1) ^ 2) ^ 2 := by
        have hL : 5184 * (2 * K * #Trest) ^ 2 = 4 * K ^ 2 * (#Trest) ^ 2 * 5184 := by ring
        have hR : 5184 * ((n + 1) ^ 2) ^ 2 = 5184 * (n + 1) ^ 4 := by ring
        linarith
      exact Nat.le_of_mul_le_mul_left h3 (by decide)
    nlinarith
  have hT1_le_P2 : #T1 ≤ (#d.P) ^ 2 := by
    refine (Finset.card_le_card_of_injOn (fun (i, j, _) => (i, j))
      (fun t ht => mem_product.mpr ⟨(mem_filter.mp ht).2.1, (mem_filter.mp ht).2.2.1⟩) ?_).trans
      (by rw [card_product, sq])
    rintro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hs1 : i₁ + j₁ + k₁ = 0 := (mem_filter.mp (mem_filter.mp (mem_filter.mp h₁).1).1).2
    have hs2 : i₁ + j₁ + k₂ = 0 := (mem_filter.mp (mem_filter.mp (mem_filter.mp h₂).1).1).2
    have hk : k₁ = k₂ := by omega
    exact Prod.ext rfl (Prod.ext rfl hk)
  have hsplit_card : #T1 + #Trest = #(approxConvTriples n a (2 * Δ)) :=
    Finset.card_filter_add_card_filter_not _
  have hN_ge : (n + 1) ^ 2 ≤ #(convIdxTriples n) := (card_convIdxTriples_bounds n).1
  nlinarith

/-! ### Section 5.4: Type 1 and Type 2 Reduction to Integer 3SUM Listing (Lemmas 5.7 & 5.8) -/

/-- Explicit Lemma 3.9 (`exists_popularIntHash`) integer-hash magnitude bound at `C = 200`,
spacing `t = 1`, popularity parameter `R`, and subset cardinality `sCard`. -/
@[expose] def convPopHashBound (R sCard : ℕ) : ℕ :=
  let t' := (2 * 200 + 1) * 1
  let dMax := 4 * t' * R +
    2 * (4 * t' * R * (Nat.log 2 sCard + 1) ^ 2 + 1) * (Nat.log 2 sCard + 1) +
    2 * (Nat.log 2 200 + 1)
  10 * dMax * 2 ^ (5 * ((dMax + 1) * 14) ^ 3) + 2

/-- Monotonicity of `convPopHashBound` in both the popularity parameter `R` and subset size
`sCard`. -/
theorem convPopHashBound_mono {R₁ R₂ s₁ s₂ : ℕ} (hR : R₁ ≤ R₂) (hs : s₁ ≤ s₂) :
    convPopHashBound R₁ s₁ ≤ convPopHashBound R₂ s₂ := by
  unfold convPopHashBound
  dsimp only
  have hlog : Nat.log 2 s₁ ≤ Nat.log 2 s₂ := Nat.log_mono_right hs
  have hd : 4 * ((2 * 200 + 1) * 1) * R₁ +
      2 * (4 * ((2 * 200 + 1) * 1) * R₁ * (Nat.log 2 s₁ + 1) ^ 2 + 1) * (Nat.log 2 s₁ + 1) +
      2 * (Nat.log 2 200 + 1) ≤
      4 * ((2 * 200 + 1) * 1) * R₂ +
      2 * (4 * ((2 * 200 + 1) * 1) * R₂ * (Nat.log 2 s₂ + 1) ^ 2 + 1) * (Nat.log 2 s₂ + 1) +
      2 * (Nat.log 2 200 + 1) := by
    gcongr
  gcongr

private theorem conv_seed_card_le {Δ : ℝ} {m R : ℕ} {S : Finset ℝ}
    (H : ComposedPopHash Δ 1 m S) (hbound : H.popHash.bound ≤ convPopHashBound R #S) :
    Fintype.card H.Seed ≤ 75 ^ #S * (2 * max (4 * convPopHashBound R #S + 1) m) ^ 2 := by
  have : NeZero H.linFam.prime := H.linFam.instNeZero
  have hp_le : H.linFam.prime ≤ 2 * max (4 * convPopHashBound R #S + 1) m :=
    H.linFam.prime_le.trans (by gcongr)
  have h25 : (#(shiftSet3 m)) ^ #S ≤ 25 ^ #S := Nat.pow_le_pow_left (card_shiftSet3_le m) #S
  calc Fintype.card H.Seed
      = 3 ^ #S * H.linFam.prime ^ 2 * (#(shiftSet3 m)) ^ #S := by
        simp only [ComposedPopHash.Seed, Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, ZMod.card, sq]
        ring
    _ ≤ 3 ^ #S * (2 * max (4 * convPopHashBound R #S + 1) m) ^ 2 * 25 ^ #S := by gcongr
    _ = 75 ^ #S * (2 * max (4 * convPopHashBound R #S + 1) m) ^ 2 := by
        rw [show (75 : ℕ) ^ #S = 3 ^ #S * 25 ^ #S by rw [← Nat.mul_pow]]
        ring

/-- Unified hashing step for popular subsets `S ⊆ activeDom n a` (a step of
[FischerPolakSchmidt2026], Lemmas 5.7-5.8, pp. 29-31): reuses `ComposedPopHash` at threshold
`Δ / 100` (`C = 200`) and range `m ≥ 2 * (27 * 25 ^ 3) * 50 * (#S) ^ 3 + 1` to obtain a seed family
retaining the explicit Lemma 3.9 `convPopHashBound R #S` inner-hash bound and Bertrand-bounded seed
cardinality, where for every exact convolution triple `(i, j, k) ∈ S ^ 3`, at least a
`1 / (2 * 27 * 25 ^ 3)` fraction of seeds simultaneously preserve `(i, j, k)` as an integer
zero-sum AND introduce ZERO false positives outside `±Δ`. -/
theorem conv_pop_hash_to_int_listing {n R m : ℕ}
    {a : ℤ → Option ℝ} {Δ W : ℝ} (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W)
    {S : Finset ℤ} (hS_sub : S ⊆ activeDom n a)
    (hm : 2 * (27 * 25 ^ 3) * 50 * (#S) ^ 3 + 1 ≤ m)
    (hPop : ∀ i ∈ S, (#S) ^ 2 ≤
      R * approxRepTriple (2 * Δ) (S.image (embedVal W a)) (embedVal W a i)) :
    ∃ (H : ComposedPopHash (Δ / 100) 1 m (S.image (embedVal W a))),
      H.popHash.bound ≤ convPopHashBound R #S ∧
      Fintype.card H.Seed ≤ 75 ^ #S * (2 * max (4 * convPopHashBound R #S + 1) m) ^ 2 ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S,
        i + j + k = 0 → (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 →
        Fintype.card H.Seed ≤ (2 * 27 * 25 ^ 3) *
          #(Finset.univ.filter fun ω : H.Seed =>
            H.eval ω (embedVal W a i) + H.eval ω (embedVal W a j) + H.eval ω (embedVal W a k) = 0 ∧
            ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
              H.eval ω (embedVal W a u) + H.eval ω (embedVal W a v) +
                H.eval ω (embedVal W a w) = 0 →
              u + v + w = 0 ∧ |(a u).getD 0 + (a v).getD 0 + (a w).getD 0| ≤ Δ) := by
  classical
  set Shat := S.image (embedVal W a)
  have hShat_sp : IsSpaced (Δ / 100) Shat := by
    have h2 : IsSpaced (2 * Δ) Shat :=
      (indexedSet_isSpaced hΔ hW).mono_subset (image_subset_image hS_sub)
    intro x hx
    exact (card_le_card fun y hy => mem_filter.mpr
      ⟨(mem_filter.mp hy).1, by linarith [(mem_filter.mp hy).2]⟩).trans (h2 x hx)
  have hShat_card : #Shat = #S := card_image_of_injOn ((embedVal_injOn hΔ hW).mono hS_sub)
  have hCeq : ((200 : ℕ) : ℝ) * (Δ / 100) = 2 * Δ := by push_cast; ring
  obtain ⟨h₁, hh₁_bound⟩ := exists_popularIntHash (Δ := Δ / 100) (by linarith) (C := 200) (t := 1)
    (K := R) (by decide) hShat_sp (fun x hx => by
      obtain ⟨i, hiS, rfl⟩ := mem_image.mp hx
      rw [hShat_card, hCeq]; exact hPop i hiS)
  obtain ⟨F⟩ := exists_linearHashFamily h₁.bound m
  let H : ComposedPopHash (Δ / 100) 1 m Shat := ⟨h₁, F⟩
  have hH_bound : H.popHash.bound ≤ convPopHashBound R #S := by
    simpa only [H, convPopHashBound, hShat_card] using hh₁_bound
  have hH_seed : Fintype.card H.Seed ≤
      75 ^ #S * (2 * max (4 * convPopHashBound R #S + 1) m) ^ 2 := by
    simpa only [hShat_card] using conv_seed_card_le H (hShat_card.symm ▸ hH_bound)
  refine ⟨H, hH_bound, hH_seed, fun i hi j hj k hk hijk habs0 => ?_⟩
  have hcomp : Fintype.card H.Seed ≤ (27 * 25 ^ 3) *
      #(Finset.univ.filter fun ω : H.Seed =>
        H.eval ω (embedVal W a i) + H.eval ω (embedVal W a j) + H.eval ω (embedVal W a k) = 0) :=
    H.completeness (mem_image_of_mem _ hi) (mem_image_of_mem _ hj) (mem_image_of_mem _ hk) (by
      have h0 := (embed_threeSum_iff hΔ (by linarith : (0 : ℝ) ≤ 2 * Δ) hW
        (hS_sub hi) (hS_sub hj) (hS_sub hk)).mpr ⟨hijk, by rw [habs0, abs_zero]⟩
      linarith)
  set Far := (S ×ˢ S ×ˢ S).filter fun (u, v, w) =>
    100 * (Δ / 100) < |embedVal W a u + embedVal W a v + embedVal W a w|
  set BadSeeds := Far.biUnion fun (u, v, w) =>
    Finset.univ.filter fun ω : H.Seed =>
      H.eval ω (embedVal W a u) + H.eval ω (embedVal W a v) + H.eval ω (embedVal W a w) = 0
  have hbad_mul : m * #BadSeeds ≤ 50 * (#S) ^ 3 * Fintype.card H.Seed := by
    calc m * #BadSeeds
        ≤ m * ∑ t ∈ Far, #(Finset.univ.filter fun ω : H.Seed =>
            H.eval ω (embedVal W a t.1) + H.eval ω (embedVal W a t.2.1) +
            H.eval ω (embedVal W a t.2.2) = 0) := Nat.mul_le_mul_left m card_biUnion_le
      _ = ∑ t ∈ Far, m * #(Finset.univ.filter fun ω : H.Seed =>
            H.eval ω (embedVal W a t.1) + H.eval ω (embedVal W a t.2.1) +
            H.eval ω (embedVal W a t.2.2) = 0) := Finset.mul_sum _ _ _
      _ ≤ ∑ _t ∈ Far, 50 * Fintype.card H.Seed := Finset.sum_le_sum fun t ht => by
            obtain ⟨hp, hfar⟩ := mem_filter.mp ht
            obtain ⟨hu, hvw⟩ := mem_product.mp hp; obtain ⟨hv, hw⟩ := mem_product.mp hvw
            exact H.falsePositive_count_le (by omega) (mem_image_of_mem _ hu)
              (mem_image_of_mem _ hv) (mem_image_of_mem _ hw) hfar
      _ = #Far * (50 * Fintype.card H.Seed) := by simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ (#S) ^ 3 * (50 * Fintype.card H.Seed) := Nat.mul_le_mul_right _ (by
            have := card_filter_le (S ×ˢ S ×ˢ S) (fun (u, v, w) =>
              100 * (Δ / 100) < |embedVal W a u + embedVal W a v + embedVal W a w|)
            rw [card_product, card_product] at this; convert this using 1; ring)
      _ = 50 * (#S) ^ 3 * Fintype.card H.Seed := by ring
  have hbad_small : 2 * (27 * 25 ^ 3) * #BadSeeds ≤ Fintype.card H.Seed := by
    by_cases hS0 : #S = 0
    · have hfar0 : Far = ∅ := by
        rw [Finset.card_eq_zero] at hS0; subst hS0; simp [Far]
      simp [BadSeeds, hfar0]
    · have hpos : 0 < 50 * (#S) ^ 3 := by positivity
      have hm_le : 50 * (#S) ^ 3 * (2 * (27 * 25 ^ 3) * #BadSeeds) ≤
          50 * (#S) ^ 3 * Fintype.card H.Seed := by
        calc 50 * (#S) ^ 3 * (2 * (27 * 25 ^ 3) * #BadSeeds)
            = (2 * (27 * 25 ^ 3) * 50 * (#S) ^ 3) * #BadSeeds := by ring
          _ ≤ m * #BadSeeds := Nat.mul_le_mul_right _ (by omega)
          _ ≤ 50 * (#S) ^ 3 * Fintype.card H.Seed := hbad_mul
      exact Nat.le_of_mul_le_mul_left hm_le hpos
  set Hit := Finset.univ.filter fun ω : H.Seed =>
    H.eval ω (embedVal W a i) + H.eval ω (embedVal W a j) + H.eval ω (embedVal W a k) = 0
  set Good := Finset.univ.filter fun ω : H.Seed =>
    H.eval ω (embedVal W a i) + H.eval ω (embedVal W a j) + H.eval ω (embedVal W a k) = 0 ∧
    ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S,
      H.eval ω (embedVal W a u) + H.eval ω (embedVal W a v) + H.eval ω (embedVal W a w) = 0 →
      u + v + w = 0 ∧ |(a u).getD 0 + (a v).getD 0 + (a w).getD 0| ≤ Δ
  have hsub : Hit ⊆ Good ∪ BadSeeds := fun ω hω => by
    by_cases hnot : ω ∈ BadSeeds
    · exact mem_union_right _ hnot
    · refine mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2,
        fun u hu v hv w hw hzero => ?_⟩)
      have hleΔ : |embedVal W a u + embedVal W a v + embedVal W a w| ≤ Δ := by
        by_contra hgt
        push Not at hgt
        apply hnot
        refine mem_biUnion.mpr ⟨(u, v, w), mem_filter.mpr
          ⟨mem_product.mpr ⟨hu, mem_product.mpr ⟨hv, hw⟩⟩, by linarith⟩,
          mem_filter.mpr ⟨mem_univ _, hzero⟩⟩
      exact (embed_threeSum_iff hΔ (by linarith) hW (hS_sub hu) (hS_sub hv) (hS_sub hw)).mp hleΔ
  have hcard_le := (card_le_card hsub).trans (card_union_le Good BadSeeds)
  nlinarith

/-- **Type-1 Hashing Step** (a step of [FischerPolakSchmidt2026], Lemma 5.7, pp. 29-30):
instantiating `conv_pop_hash_to_int_listing` on `d.P` with `R = 4 * L` yields a hash family
preserving `H.popHash.bound ≤ convPopHashBound (4 * L) #d.P` and the Bertrand seed-cardinality
bound, whose zero-false-positive seeds satisfy `K * #preimages < #(convIdxTriples n)` for hashed
zero-sum triples in `d.P ^ 3`. -/
theorem type1_to_int_listing {n K L M m : ℕ}
    {a : ℤ → Option ℝ} {Δ W : ℝ} (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W)
    (hΔ_lt : K * #(approxConvTriples n a Δ) < #(convIdxTriples n))
    (d : ConvPQUDecomp n L M a Δ W)
    (hm : 2 * (27 * 25 ^ 3) * 50 * (#d.P) ^ 3 + 1 ≤ m) :
    ∃ (H : ComposedPopHash (Δ / 100) 1 m (d.P.image (embedVal W a))),
      H.popHash.bound ≤ convPopHashBound (4 * L) #d.P ∧
      Fintype.card H.Seed ≤
        75 ^ #d.P * (2 * max (4 * convPopHashBound (4 * L) #d.P + 1) m) ^ 2 ∧
      ∀ i ∈ d.P, ∀ j ∈ d.P, ∀ k ∈ d.P,
        i + j + k = 0 → (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 →
        Fintype.card H.Seed ≤ (2 * 27 * 25 ^ 3) *
          #(Finset.univ.filter fun ω : H.Seed =>
            H.eval ω (embedVal W a i) + H.eval ω (embedVal W a j) + H.eval ω (embedVal W a k) = 0 ∧
            K * #((d.P ×ˢ d.P ×ˢ d.P).filter fun (u, v, w) =>
              H.eval ω (embedVal W a u) + H.eval ω (embedVal W a v) +
              H.eval ω (embedVal W a w) = 0) < #(convIdxTriples n)) := by
  classical
  have hP_sub : d.P ⊆ activeDom n a :=
    (subset_union_left.trans subset_union_left).trans d.union_eq.subset
  obtain ⟨H, hbound, hseed, hH⟩ :=
    conv_pop_hash_to_int_listing (R := 4 * L) hΔ hW hP_sub hm d.pop_P
  refine ⟨H, hbound, hseed, fun i hi j hj k hk hijk h0 => (hH i hi j hj k hk hijk h0).trans
    (Nat.mul_le_mul_left _ (card_le_card fun ω hω => ?_))⟩
  obtain ⟨-, hhit, hsound⟩ := mem_filter.mp hω
  refine mem_filter.mpr ⟨mem_univ _, hhit, ?_⟩
  have hsub : ((d.P ×ˢ d.P ×ˢ d.P).filter fun (u, v, w) =>
      H.eval ω (embedVal W a u) + H.eval ω (embedVal W a v) + H.eval ω (embedVal W a w) = 0) ⊆
      approxConvTriples n a Δ := by
    rintro ⟨u, v, w⟩ ht
    obtain ⟨hp, hz⟩ := mem_filter.mp ht
    obtain ⟨hu, hvw⟩ := mem_product.mp hp; obtain ⟨hv, hw⟩ := mem_product.mp hvw
    obtain ⟨huvw, habs⟩ := hsound u hu v hv w hw hz
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨hP_sub hu, mem_product.mpr ⟨hP_sub hv, hP_sub hw⟩⟩, huvw⟩, habs⟩
  exact (Nat.mul_le_mul_left K (card_le_card hsub)).trans_lt hΔ_lt

/-- **Type-2 Hashing Step** (a step of [FischerPolakSchmidt2026], Lemma 5.8, pp. 30-31):
instantiating `conv_pop_hash_to_int_listing` on `S = d.P ∪ d.Q` with `R = 4 * M` yields a hash
family preserving `H.popHash.bound ≤ convPopHashBound (4 * M) #(d.P ∪ d.Q)` and the Bertrand
seed-cardinality bound, whose zero-false-positive seeds satisfy
`L * (#preimages) ^ 2 ≤ 9 * (2 * n + 1) ^ 4` for hashed zero-sum triples in `S × Q × S`. -/
theorem type2_to_int_listing {n L M m : ℕ}
    {a : ℤ → Option ℝ} {Δ W : ℝ} (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W)
    (d : ConvPQUDecomp n L M a Δ W)
    (hm : 2 * (27 * 25 ^ 3) * 50 * (#(d.P ∪ d.Q)) ^ 3 + 1 ≤ m) :
    ∃ (H : ComposedPopHash (Δ / 100) 1 m ((d.P ∪ d.Q).image (embedVal W a))),
      H.popHash.bound ≤ convPopHashBound (4 * M) #(d.P ∪ d.Q) ∧
      Fintype.card H.Seed ≤
        75 ^ #(d.P ∪ d.Q) * (2 * max (4 * convPopHashBound (4 * M) #(d.P ∪ d.Q) + 1) m) ^ 2 ∧
      ∀ i ∈ d.P ∪ d.Q, ∀ j ∈ d.Q, ∀ k ∈ d.P ∪ d.Q,
        i + j + k = 0 → (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 →
        Fintype.card H.Seed ≤ (2 * 27 * 25 ^ 3) *
          #(Finset.univ.filter fun ω : H.Seed =>
            H.eval ω (embedVal W a i) + H.eval ω (embedVal W a j) + H.eval ω (embedVal W a k) = 0 ∧
            L * (#(((d.P ∪ d.Q) ×ˢ d.Q ×ˢ (d.P ∪ d.Q)).filter fun (u, v, w) =>
              H.eval ω (embedVal W a u) + H.eval ω (embedVal W a v) +
              H.eval ω (embedVal W a w) = 0)) ^ 2 ≤ 9 * (2 * n + 1) ^ 4) := by
  classical
  set S := d.P ∪ d.Q
  have hS_sub : S ⊆ activeDom n a := d.union_eq ▸ subset_union_left
  have hQ_sub : d.Q ⊆ S := subset_union_right
  obtain ⟨H, hbound, hseed, hH⟩ :=
    conv_pop_hash_to_int_listing (R := 4 * M) hΔ hW hS_sub hm d.pop_PQ
  refine ⟨H, hbound, hseed, fun i hi j hj k hk hijk h0 =>
    (hH i hi j (hQ_sub hj) k hk hijk h0).trans
      (Nat.mul_le_mul_left _ (card_le_card fun ω hω => ?_))⟩
  obtain ⟨-, hhit, hsound⟩ := mem_filter.mp hω
  refine mem_filter.mpr ⟨mem_univ _, hhit, ?_⟩
  have hsub : ((S ×ˢ d.Q ×ˢ S).filter fun (u, v, w) =>
      H.eval ω (embedVal W a u) + H.eval ω (embedVal W a v) + H.eval ω (embedVal W a w) = 0) ⊆
      ((S ×ˢ d.Q ×ˢ S).filter fun (u, v, w) =>
        u + v + w = 0 ∧ |(a u).getD 0 + (a v).getD 0 + (a w).getD 0| ≤ 2 * Δ) := by
    rintro ⟨u, v, w⟩ ht
    obtain ⟨hp, hz⟩ := mem_filter.mp ht
    obtain ⟨hu, hvw⟩ := mem_product.mp hp; obtain ⟨hv, hw⟩ := mem_product.mp hvw
    obtain ⟨huvw, habs⟩ := hsound u hu v (hQ_sub hv) w hw hz
    exact mem_filter.mpr ⟨hp, huvw, by linarith⟩
  have hbox := card_approxConv_box_sq_le hΔ hW hS_sub (hQ_sub.trans hS_sub) hS_sub
  have hle1 := Nat.mul_le_mul_left L ((Nat.pow_le_pow_left (card_le_card hsub) 2).trans hbox)
  have hA_le : #(activeDom n a) ≤ 2 * n + 1 := card_activeDom_le n a
  have hS_le : #S ≤ 2 * n + 1 := (card_le_card hS_sub).trans hA_le
  calc L * (#((S ×ˢ d.Q ×ˢ S).filter fun (u, v, w) =>
        H.eval ω (embedVal W a u) + H.eval ω (embedVal W a v) +
        H.eval ω (embedVal W a w) = 0)) ^ 2
      ≤ 9 * #S * (L * approxEnergy (2 * Δ) (S.image (embedVal W a))
          (d.Q.image (embedVal W a))) := by
        linarith
    _ ≤ 9 * #S * (#(activeDom n a)) ^ 3 := Nat.mul_le_mul_left _ d.energy_Q
    _ ≤ 9 * (2 * n + 1) * (2 * n + 1) ^ 3 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 9 hS_le) (Nat.pow_le_pow_left hA_le 3)
    _ = 9 * (2 * n + 1) ^ 4 := by ring

/-! ### Section 5.5: Type 3 Fredman's Trick for Convolutions (Lemmas 5.9 & 5.10) -/

open Classical in
/-- Five-tuple count from Lemma 5.9:
`{(j, k, p, q, r) ∈ U × A^4 | j + k + p + q = r ∧ |a[j]+a[k]+a[p]+a[q]-a[r]| ≤ 2Δ}`. -/
@[expose] noncomputable def fiveTuples (n : ℕ) (a : ℤ → Option ℝ) (U : Finset ℤ) (Δ : ℝ) :
    Finset ((ℤ × ℤ) × (ℤ × ℤ × ℤ)) :=
  ((U ×ˢ activeDom n a) ×ˢ (activeDom n a ×ˢ activeDom n a ×ˢ activeDom n a)).filter
    fun ((j, k), (p, q, r)) =>
      j + k + p + q = r ∧
      |(a j).getD 0 + (a k).getD 0 + (a p).getD 0 + (a q).getD 0 - (a r).getD 0| ≤ 2 * Δ

private theorem approxEnergy_comm (Δ : ℝ) (A B : Finset ℝ) :
    approxEnergy Δ A B = approxEnergy Δ B A := by
  classical
  refine Finset.card_bij (fun (p, q) _ => (q, p)) ?_ ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    obtain ⟨hp, habs⟩ := mem_filter.mp hq
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, ?_⟩
    simpa only [show b₁ + a₁ - (b₂ + a₂) = a₁ + b₁ - (a₂ + b₂) by ring] using habs
  · rintro ⟨_, _⟩ _ ⟨_, _⟩ _ h
    simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  · rintro ⟨⟨b₁, b₂⟩, ⟨a₁, a₂⟩⟩ hq
    obtain ⟨hp, habs⟩ := mem_filter.mp hq
    obtain ⟨hb, ha⟩ := mem_product.mp hp
    exact ⟨((a₁, a₂), (b₁, b₂)), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, by
      simpa only [show a₁ + b₁ - (a₂ + b₂) = b₁ + a₁ - (b₂ + a₂) by ring] using habs⟩, rfl⟩

/-- Fixed-`(p, q)` slice bound for Lemma 5.9: the number of 5-tuples in `fiveTuples n a d.U Δ`
with fixed `(p, q) ∈ (activeDom n a) ^ 2` squares to at most
`9 * #(activeDom n a) * approxEnergy (2 * Δ) (indexedSet n W a) (d.U.image (embedVal W a))`. -/
theorem card_fiveTuples_slice_sq_le {n L M : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) (d : ConvPQUDecomp n L M a Δ W)
    {p q : ℤ} (hp : p ∈ activeDom n a) (hq : q ∈ activeDom n a) :
    (#((fiveTuples n a d.U Δ).filter fun (_, (p', q', _)) => p' = p ∧ q' = q)) ^ 2 ≤
      9 * #(activeDom n a) *
        approxEnergy (2 * Δ) (indexedSet n W a) (d.U.image (embedVal W a)) := by
  classical
  set A := activeDom n a
  set Ahat := indexedSet n W a
  set Uhat := d.U.image (embedVal W a)
  have hU_sub : d.U ⊆ A := by
    dsimp only [A]
    rw [← d.union_eq]
    exact subset_union_right
  have hinj := embedVal_injOn hΔ hW
  set Cpq := Ahat.image fun e => embedVal W a p + embedVal W a q - e
  have hCpq_sp : IsSpaced (2 * Δ) Cpq := by
    have hsp := indexedSet_isSpaced hΔ hW
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    have hsub : {y ∈ Cpq | |embedVal W a p + embedVal W a q - e - y| ≤ 2 * Δ} ⊆
        {embedVal W a p + embedVal W a q - e} := by
      intro y hy
      obtain ⟨hyC, hd⟩ := mem_filter.mp hy
      obtain ⟨e', he', rfl⟩ := mem_image.mp hyC
      have hd' : |e - e'| ≤ 2 * Δ := by
        rw [abs_sub_comm]
        simpa only [show embedVal W a p + embedVal W a q - e -
          (embedVal W a p + embedVal W a q - e') = e' - e by ring] using hd
      have heq := hsp.eq_of_abs_sub_le he he' hd'
      exact mem_singleton.mpr (by rw [heq])
    exact (card_le_card hsub).trans_eq (card_singleton _)
  have hcard_le : #((fiveTuples n a d.U Δ).filter fun (_, (p', q', _)) => p' = p ∧ q' = q) ≤
      approxThreeSumCount (2 * Δ) Uhat Ahat Cpq := by
    refine Finset.card_le_card_of_injOn
      (fun ((j, k), (_, _, r)) =>
        (embedVal W a j, embedVal W a k, embedVal W a p + embedVal W a q - embedVal W a r)) ?_ ?_
    · rintro ⟨⟨j, k⟩, ⟨p', q', r⟩⟩ h
      obtain ⟨h5, hp', hq'⟩ := mem_filter.mp h
      subst hp'
      subst hq'
      obtain ⟨hprod, heq, habs⟩ := mem_filter.mp h5
      obtain ⟨hjk, hpqr⟩ := mem_product.mp hprod
      obtain ⟨hj, hk⟩ := mem_product.mp hjk
      obtain ⟨_, hqr⟩ := mem_product.mp hpqr
      obtain ⟨_, hr⟩ := mem_product.mp hqr
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hj,
        mem_product.mpr ⟨mem_image_of_mem _ hk, mem_image_of_mem _ (mem_image_of_mem _ hr)⟩⟩, ?_⟩
      have hemb := (embed_fiveTuple_iff hΔ hW (hU_sub hj) hk hp hq hr).mpr ⟨heq, habs⟩
      simpa only [show embedVal W a j + embedVal W a k +
        (embedVal W a p' + embedVal W a q' - embedVal W a r) =
        embedVal W a j + embedVal W a k + embedVal W a p' + embedVal W a q' -
          embedVal W a r by ring] using hemb
    · rintro ⟨⟨j₁, k₁⟩, ⟨p₁, q₁, r₁⟩⟩ h₁ ⟨⟨j₂, k₂⟩, ⟨p₂, q₂, r₂⟩⟩ h₂ heq
      obtain ⟨h51, hp1, hq1⟩ := mem_filter.mp h₁
      obtain ⟨h52, hp2, hq2⟩ := mem_filter.mp h₂
      obtain ⟨hj1, hk1⟩ := mem_product.mp (mem_product.mp (mem_filter.mp h51).1).1
      obtain ⟨hj2, hk2⟩ := mem_product.mp (mem_product.mp (mem_filter.mp h52).1).1
      have hr1 := (mem_product.mp (mem_product.mp (mem_product.mp (mem_filter.mp h51).1).2).2).2
      have hr2 := (mem_product.mp (mem_product.mp (mem_product.mp (mem_filter.mp h52).1).2).2).2
      simp only [Prod.mk.injEq] at heq
      have hj_eq := hinj (hU_sub hj1) (hU_sub hj2) heq.1
      have hk_eq := hinj hk1 hk2 heq.2.1
      have hr_eq := hinj hr1 hr2 (by linarith [heq.2.2])
      exact Prod.ext (Prod.ext hj_eq hk_eq)
        (Prod.ext (hp1.trans hp2.symm) (Prod.ext (hq1.trans hq2.symm) hr_eq))
  have hsq := approxThreeSumCount_sq_le_energy (by linarith : 0 ≤ 2 * Δ) hCpq_sp
    (A := Uhat) (B := Ahat)
  have hCpq_le : #Cpq ≤ #A := card_image_le.trans card_image_le
  rw [approxEnergy_comm (2 * Δ) Uhat Ahat, mul_one] at hsq
  exact ((Nat.pow_le_pow_left hcard_le 2).trans hsq).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 hCpq_le))

/-- **Unpopular 5-Tuple Bound** ([FischerPolakSchmidt2026], Lemma 5.9, pp. 31–32):
`M * (#(fiveTuples n a d.U Δ)) ^ 2 ≤ 9 * (2 * n + 1) ^ 8` (i.e., `≤ 3 * (2n + 1)^4 / √M`). -/
theorem card_fiveTuples_le {n L M : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) (d : ConvPQUDecomp n L M a Δ W) :
    M * (#(fiveTuples n a d.U Δ)) ^ 2 ≤ 9 * (2 * n + 1) ^ 8 := by
  classical
  set A := activeDom n a
  have hA_le : #A ≤ 2 * n + 1 := card_activeDom_le n a
  have hfib : #(fiveTuples n a d.U Δ) = ∑ pq ∈ A ×ˢ A,
      #((fiveTuples n a d.U Δ).filter fun (_, (p', q', _)) => p' = pq.1 ∧ q' = pq.2) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := fiveTuples n a d.U Δ) (t := A ×ˢ A)
      (f := fun (_, (p', q', _)) => (p', q')) fun t ht => by
        have h2 := (mem_product.mp (mem_filter.mp ht).1).2
        exact mem_product.mpr ⟨(mem_product.mp h2).1, (mem_product.mp (mem_product.mp h2).2).1⟩
    rw [h1]
    exact Finset.sum_congr rfl fun pq _ => congrArg Finset.card (by
      ext ⟨⟨_, _⟩, ⟨p', q', _⟩⟩
      simp only [mem_filter, Prod.ext_iff])
  have hcs : (#(fiveTuples n a d.U Δ)) ^ 2 ≤ #(A ×ˢ A) * ∑ pq ∈ A ×ˢ A,
      (#((fiveTuples n a d.U Δ).filter fun (_, (p', q', _)) => p' = pq.1 ∧ q' = pq.2)) ^ 2 := by
    rw [hfib]
    have h := sq_sum_le_card_mul_sum_sq (s := A ×ˢ A)
      (f := fun pq : ℤ × ℤ => (#((fiveTuples n a d.U Δ).filter fun (_, (p', q', _)) =>
        p' = pq.1 ∧ q' = pq.2) : ℝ))
    exact_mod_cast h
  calc M * (#(fiveTuples n a d.U Δ)) ^ 2
      ≤ M * (#(A ×ˢ A) * ∑ pq ∈ A ×ˢ A,
          (#((fiveTuples n a d.U Δ).filter fun (_, (p', q', _)) => p' = pq.1 ∧ q' = pq.2)) ^ 2) :=
        Nat.mul_le_mul_left M hcs
    _ = #(A ×ˢ A) * ∑ pq ∈ A ×ˢ A, M *
          (#((fiveTuples n a d.U Δ).filter fun (_, (p', q', _)) => p' = pq.1 ∧ q' = pq.2)) ^ 2 := by
        rw [← mul_assoc, mul_comm M, mul_assoc, Finset.mul_sum]
    _ ≤ #(A ×ˢ A) * ∑ _pq ∈ A ×ˢ A, (9 * #A * (#A) ^ 3) :=
        Nat.mul_le_mul_left _ (Finset.sum_le_sum fun pq hpq => by
          have hs := Nat.mul_le_mul_left M
            (card_fiveTuples_slice_sq_le hΔ hW d (mem_product.mp hpq).1 (mem_product.mp hpq).2)
          have hE := d.energy_U
          calc M * _ ≤ 9 * #A * (M * approxEnergy (2 * Δ) (indexedSet n W a)
                  (d.U.image (embedVal W a))) := by linarith
            _ ≤ 9 * #A * (#A) ^ 3 := Nat.mul_le_mul_left _ hE)
    _ = 9 * (#A) ^ 8 := by
        simp only [Finset.sum_const, card_product, smul_eq_mul]
        ring
    _ ≤ 9 * (2 * n + 1) ^ 8 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hA_le 8)

open Classical in
/-- Candidate pairs `(j, k) ∈ U × activeDom n a` enumerated in one Type-3 Fredman iteration at
shift pair `(g, h)` ([FischerPolakSchmidt2026], Lemma 5.10, eq. (2), p. 32). -/
@[expose] noncomputable def fredmanCandidates (n : ℕ) (a : ℤ → Option ℝ) (U : Finset ℤ)
    (Δ : ℝ) (g h : ℤ) : Finset (ℤ × ℤ) :=
  (U ×ˢ activeDom n a).filter fun (j, k) =>
    g - j ∈ activeDom n a ∧ h - k ∈ activeDom n a ∧ g + h ∈ activeDom n a ∧
    |(a j).getD 0 + (a (g - j)).getD 0 + (a k).getD 0 + (a (h - k)).getD 0 -
      (a (g + h)).getD 0| ≤ 2 * Δ

/-- **Type-3 Fredman Completeness** (a step of [FischerPolakSchmidt2026], Lemma 5.10, eq. (3),
pp. 32–33): every Type-3 exact solution `(i, j, k) ∈ d.P × d.U × activeDom n a` is detected on at
least `(#d.P) ^ 2 / (4 * L)` shift pairs `(g, h) ∈ [-2n, 2n] ^ 2`. -/
theorem type3_fredman_completeness {n L M : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) (d : ConvPQUDecomp n L M a Δ W)
    {i j k : ℤ} (hi : i ∈ d.P) (hj : j ∈ d.U) (hk : k ∈ activeDom n a)
    (hijk : i + j + k = 0) (hsum : (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0) :
    (#d.P) ^ 2 ≤ 4 * L *
      #((idxDom (2 * n) ×ˢ idxDom (2 * n)).filter fun (g, h) =>
        (j, k) ∈ fredmanCandidates n a d.U Δ g h) := by
  classical
  have hP_sub : d.P ⊆ activeDom n a :=
    (subset_union_left.trans subset_union_left).trans d.union_eq.subset
  have hU_sub : d.U ⊆ activeDom n a := d.union_eq ▸ subset_union_right
  have hinj := embedVal_injOn hΔ hW
  set Q := (d.P ×ˢ d.P ×ˢ d.P).filter fun (i₃, i₄, i₂) =>
    i + i₂ = i₃ + i₄ ∧
    |(a i).getD 0 + (a i₂).getD 0 - ((a i₃).getD 0 + (a i₄).getD 0)| ≤ 2 * Δ
  have hQ_ge : approxRepTriple (2 * Δ) (d.P.image (embedVal W a)) (embedVal W a i) ≤ #Q := by
    refine Finset.card_le_card_of_injOn
      (fun (x, y, z) =>
        (if hx : ∃ u ∈ d.P, embedVal W a u = x then Classical.choose hx else 0,
         if hy : ∃ v ∈ d.P, embedVal W a v = y then Classical.choose hy else 0,
         if hz : ∃ w ∈ d.P, embedVal W a w = z then Classical.choose hz else 0)) ?_ ?_
    · rintro ⟨x, y, z⟩ ht
      obtain ⟨hp, habs⟩ := mem_filter.mp ht
      obtain ⟨hx, hyz⟩ := mem_product.mp hp; obtain ⟨hy, hz⟩ := mem_product.mp hyz
      have hex : ∃ u ∈ d.P, embedVal W a u = x := mem_image.mp hx
      have hey : ∃ v ∈ d.P, embedVal W a v = y := mem_image.mp hy
      have hez : ∃ w ∈ d.P, embedVal W a w = z := mem_image.mp hz
      obtain ⟨huP, huE⟩ := Classical.choose_spec hex
      obtain ⟨hvP, hvE⟩ := Classical.choose_spec hey
      obtain ⟨hwP, hwE⟩ := Classical.choose_spec hez
      simp only [hex, hey, hez, ↓reduceDIte]
      refine mem_filter.mpr ⟨mem_product.mpr ⟨huP, mem_product.mpr ⟨hvP, hwP⟩⟩, ?_⟩
      have hq := (embed_quad_iff hΔ (le_refl _) hW
        (hP_sub hi) (hP_sub hwP) (hP_sub huP) (hP_sub hvP)).mp (by
          rw [huE, hvE, hwE, abs_sub_comm]
          simpa only [show x + y - z - embedVal W a i = x + y - (embedVal W a i + z) by ring]
            using habs)
      exact hq
    · rintro ⟨x₁, y₁, z₁⟩ ht₁ ⟨x₂, y₂, z₂⟩ ht₂ heq
      obtain ⟨hx1, hyz1⟩ := mem_product.mp (mem_filter.mp ht₁).1
      obtain ⟨hy1, hz1⟩ := mem_product.mp hyz1
      obtain ⟨hx2, hyz2⟩ := mem_product.mp (mem_filter.mp ht₂).1
      obtain ⟨hy2, hz2⟩ := mem_product.mp hyz2
      have ex1 := mem_image.mp hx1; have ey1 := mem_image.mp hy1; have ez1 := mem_image.mp hz1
      have ex2 := mem_image.mp hx2; have ey2 := mem_image.mp hy2; have ez2 := mem_image.mp hz2
      simp only [ex1, ey1, ez1, ex2, ey2, ez2, ↓reduceDIte, Prod.mk.injEq] at heq
      exact Prod.ext
        (by rw [← (Classical.choose_spec ex1).2, ← (Classical.choose_spec ex2).2, heq.1])
        (Prod.ext
          (by rw [← (Classical.choose_spec ey1).2, ← (Classical.choose_spec ey2).2, heq.2.1])
          (by rw [← (Classical.choose_spec ez1).2, ← (Classical.choose_spec ez2).2, heq.2.2]))
  have hQ_to_gh : #Q ≤ #((idxDom (2 * n) ×ˢ idxDom (2 * n)).filter fun (g, h) =>
      (j, k) ∈ fredmanCandidates n a d.U Δ g h) := by
    refine Finset.card_le_card_of_injOn (fun (i₃, i₄, _) => (j + i₃, k + i₄)) ?_ ?_
    · rintro ⟨i₃, i₄, i₂⟩ hq
      obtain ⟨hp, heq, habs⟩ := mem_filter.mp hq
      change i + i₂ = i₃ + i₄ at heq
      obtain ⟨hi3, hi42⟩ := mem_product.mp hp; obtain ⟨hi4, hi2⟩ := mem_product.mp hi42
      have hjb : -(n : ℤ) ≤ j ∧ j ≤ n := mem_Icc.mp (mem_filter.mp (hU_sub hj)).1
      have hkb : -(n : ℤ) ≤ k ∧ k ≤ n := mem_Icc.mp (mem_filter.mp hk).1
      have h3b : -(n : ℤ) ≤ i₃ ∧ i₃ ≤ n := mem_Icc.mp (mem_filter.mp (hP_sub hi3)).1
      have h4b : -(n : ℤ) ≤ i₄ ∧ i₄ ≤ n := mem_Icc.mp (mem_filter.mp (hP_sub hi4)).1
      have hgh : j + i₃ + (k + i₄) = i₂ := by omega
      refine mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr (show -((2 * n : ℕ) : ℤ) ≤ j + i₃ ∧ j + i₃ ≤ (2 * n : ℕ) by omega),
         mem_Icc.mpr (show -((2 * n : ℕ) : ℤ) ≤ k + i₄ ∧ k + i₄ ≤ (2 * n : ℕ) by omega)⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨hj, hk⟩,
          by simpa only [add_sub_cancel_left] using hP_sub hi3,
          by simpa only [add_sub_cancel_left] using hP_sub hi4, hgh ▸ hP_sub hi2, ?_⟩⟩
      simp only [add_sub_cancel_left, hgh]
      have hrew : (a j).getD 0 + (a i₃).getD 0 + (a k).getD 0 + (a i₄).getD 0 - (a i₂).getD 0 =
          -((a i).getD 0 + (a i₂).getD 0 - ((a i₃).getD 0 + (a i₄).getD 0)) := by linarith
      rw [hrew, abs_neg]; exact habs
    · rintro ⟨a₃, a₄, a₂⟩ h₁ ⟨b₃, b₄, b₂⟩ h₂ heq
      simp only [Prod.mk.injEq] at heq
      have h3 : a₃ = b₃ := by omega
      have h4 : a₄ = b₄ := by omega
      have h1e : i + a₂ = a₃ + a₄ := (mem_filter.mp h₁).2.1
      have h2e : i + b₂ = b₃ + b₄ := (mem_filter.mp h₂).2.1
      have h2 : a₂ = b₂ := by omega
      exact Prod.ext h3 (Prod.ext h4 h2)
  exact (d.pop_P i hi).trans (Nat.mul_le_mul_left (4 * L) (hQ_ge.trans hQ_to_gh))

/-- **Type-3 Fredman Expected Work Bound** (a step of [FischerPolakSchmidt2026], Lemma 5.10,
eq. (4), pp. 32–33): the total number of Fredman candidate pairs summed over `(g, h) ∈ [-2n, 2n]^2`
equals `#(fiveTuples n a d.U Δ)` and therefore satisfies
`M * (∑ (g, h) ∈ [-2n, 2n] ^ 2, #(fredmanCandidates n a d.U Δ g h)) ^ 2 ≤ 9 * (2 * n + 1) ^ 8`. -/
theorem type3_fredman_expected_work {n L M : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) (d : ConvPQUDecomp n L M a Δ W) :
    M * (∑ gh ∈ idxDom (2 * n) ×ˢ idxDom (2 * n),
      #(fredmanCandidates n a d.U Δ gh.1 gh.2)) ^ 2 ≤ 9 * (2 * n + 1) ^ 8 := by
  classical
  have hsum_le : ∑ gh ∈ idxDom (2 * n) ×ˢ idxDom (2 * n),
      #(fredmanCandidates n a d.U Δ gh.1 gh.2) ≤ #(fiveTuples n a d.U Δ) := by
    have hsigma : ∑ gh ∈ idxDom (2 * n) ×ˢ idxDom (2 * n),
        #(fredmanCandidates n a d.U Δ gh.1 gh.2) =
      #((idxDom (2 * n) ×ˢ idxDom (2 * n)).sigma fun gh =>
        fredmanCandidates n a d.U Δ gh.1 gh.2) := (Finset.card_sigma _ _).symm
    rw [hsigma]
    refine Finset.card_le_card_of_injOn
      (fun x => ((x.2.1, x.2.2), (x.1.1 - x.2.1, x.1.2 - x.2.2, x.1.1 + x.1.2))) ?_ ?_
    · rintro ⟨⟨g, h⟩, ⟨j, k⟩⟩ hx
      have hc := (mem_sigma.mp hx).2
      obtain ⟨hp, hgj, hhk, hgh, habs⟩ := mem_filter.mp hc
      obtain ⟨hj, hk⟩ := mem_product.mp hp
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hj, hk⟩,
        mem_product.mpr ⟨hgj, mem_product.mpr ⟨hhk, hgh⟩⟩⟩, by ring, ?_⟩
      simpa only [show (a j).getD 0 + (a k).getD 0 + (a (g - j)).getD 0 +
        (a (h - k)).getD 0 - (a (g + h)).getD 0 =
        (a j).getD 0 + (a (g - j)).getD 0 + (a k).getD 0 +
        (a (h - k)).getD 0 - (a (g + h)).getD 0 by ring] using habs
    · rintro ⟨⟨g₁, h₁⟩, ⟨j₁, k₁⟩⟩ _ ⟨⟨g₂, h₂⟩, ⟨j₂, k₂⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      have hj : j₁ = j₂ := heq.1.1
      have hk : k₁ = k₂ := heq.1.2
      have hg : g₁ = g₂ := by omega
      have hh : h₁ = h₂ := by omega
      exact Sigma.ext (Prod.ext hg hh) (heq_of_eq (Prod.ext hj hk))
  exact (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hsum_le 2)).trans (card_fiveTuples_le hΔ hW d)

/-! ### Section 5.6: Peeling Round Bound, Single Round, and Exponent Inequalities (pp. 33–34) -/

/-- **Peeling round count bound** (a step of [FischerPolakSchmidt2026], §5.6, p. 34):
any list of `I` pairwise-disjoint subsets `P_1, ..., P_I ⊆ idxDom n`, each satisfying
`(n + 1) ^ 2 ≤ 2 * K * (#P_r) ^ 2`, has length `I` bounded by `I ^ 2 ≤ 8 * K`. -/
theorem peeling_rounds_sq_le {n K : ℕ} {rounds : List (Finset ℤ)}
    (hsub : ∀ P ∈ rounds, P ⊆ idxDom n)
    (hpw : rounds.Pairwise Disjoint)
    (hlb : ∀ P ∈ rounds, (n + 1) ^ 2 ≤ 2 * K * (#P) ^ 2) :
    rounds.length ^ 2 ≤ 8 * K := by
  have hsum_le : (rounds.map Finset.card).sum ≤ 2 * n + 1 := by
    rw [← Cslib.ForMathlib.Finset.card_foldr_union_of_pairwise hpw, ← card_idxDom n]
    exact card_le_card (Cslib.ForMathlib.Finset.foldr_union_subset hsub)
  have hreal_lb : ∀ P ∈ rounds, ((n + 1 : ℝ)) ≤ Real.sqrt (2 * (K : ℝ)) * (#P : ℝ) := fun P hP => by
    have h1 : ((n + 1 : ℝ)) ^ 2 ≤ (Real.sqrt (2 * (K : ℝ)) * (#P : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact_mod_cast hlb P hP
    exact le_of_sq_le_sq h1 (by positivity)
  have hsum_real : (rounds.length : ℝ) * (n + 1 : ℝ) ≤
      Real.sqrt (2 * (K : ℝ)) * (2 * n + 1 : ℝ) := by
    have hfold_r : ∀ (l : List (Finset ℤ)),
        (∀ P ∈ l, (n + 1 : ℝ) ≤ Real.sqrt (2 * (K : ℝ)) * (#P : ℝ)) →
        (l.length : ℝ) * (n + 1 : ℝ) ≤ Real.sqrt (2 * (K : ℝ)) * ((l.map Finset.card).sum : ℝ) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hl
        have h1 := hl hd List.mem_cons_self
        have h2 := ih fun P hP => hl P (List.mem_cons_of_mem _ hP)
        simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        linarith
    have hle_cast : ((rounds.map Finset.card).sum : ℝ) ≤ (2 * n + 1 : ℝ) := by
      exact_mod_cast hsum_le
    exact (hfold_r rounds hreal_lb).trans
      (mul_le_mul_of_nonneg_left hle_cast (Real.sqrt_nonneg _))
  have hsq_real : ((rounds.length : ℝ) * (n + 1 : ℝ)) ^ 2 ≤
      (Real.sqrt (2 * (K : ℝ)) * (2 * n + 1 : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsum_real 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq_real
  have h2n : (2 * n + 1 : ℝ) ≤ 2 * (n + 1 : ℝ) := by linarith
  have h4 : (2 * n + 1 : ℝ) ^ 2 ≤ 4 * (n + 1 : ℝ) ^ 2 := by nlinarith
  have hpos : (0 : ℝ) < (n + 1 : ℝ) ^ 2 := by positivity
  have hfin : (rounds.length : ℝ) ^ 2 ≤ 8 * (K : ℝ) := by nlinarith
  exact_mod_cast hfin

/-- **Supporting Single Stage-2 Peeling Round** (a step of [FischerPolakSchmidt2026], §5.3-§5.6,
Theorem 5.1, pp. 24, 26-34; single combinatorial peeling round, not a full comparison-addition
runtime reduction): given a sequence `a` on `[-n, n]` and threshold `Δ > 0` satisfying Lemma 5.3's
bracket with `L ≤ M` and `20736 * K ^ 2 ≤ L`, constructs a `ConvPQUDecomp` `d`, Type-1 and Type-2
`ComposedPopHash` families `H₁, H₂` (retaining explicit `convPopHashBound` inner-hash and
Bertrand seed-cardinality bounds), and the peeled remainder `a_rem` deleting `d.P` such that:
1. **Progress (Lemma 5.6):** `(n + 1) ^ 2 ≤ 2 * K * (#d.P) ^ 2` (bounding peeling rounds via
   `peeling_rounds_sq_le`).
2. **Soundness of peeling:** `HasSymmRealConv n a_rem → HasSymmRealConv n a`.
3. **Type-3 expected work (Lemma 5.9):** `M * (∑ gh, #fredmanCandidates)^2 ≤ 9 * (2n + 1)^8`.
4. **Complete 4-type cover:** if `HasSymmRealConv n a` holds, some exact solution `(i, j, k)` is
   captured by Type 1 (`H₁` integer 3SUM listing with `K * #preimages < #(convIdxTriples n)` on at
   least a `1 / (2 * 27 * 25 ^ 3)` fraction of seeds), Type 2 (`H₂` integer 3SUM listing with
   `L * (#preimages) ^ 2 ≤ 9 * (2n + 1) ^ 4` on at least a `1 / (2 * 27 * 25 ^ 3)` fraction of
   seeds), Type 3 (`fredmanCandidates` on `≥ (#d.P) ^ 2 / (4L)` shifts), or Type 4
   (`HasSymmRealConv n a_rem` on `d.Q ∪ d.U`, disjoint from `d.P`). -/
theorem conv3Sum_peeling_round {n K L M : ℕ} {a : ℤ → Option ℝ} {Δ : ℝ}
    (hΔ : 0 ≤ Δ) (hLM : L ≤ M) (hLK : 20736 * K ^ 2 ≤ L)
    (hΔ_lt : K * #(approxConvTriples n a Δ) < #(convIdxTriples n))
    (h2Δ : #(convIdxTriples n) ≤ K * #(approxConvTriples n a (2 * Δ))) :
    let W := seqEmbedScale n a Δ
    let m := 2 * (27 * 25 ^ 3) * 50 * (2 * n + 1) ^ 3 + 1
    ∃ (d : ConvPQUDecomp n L M a Δ W)
      (H₁ : ComposedPopHash (Δ / 100) 1 m (d.P.image (embedVal W a)))
      (H₂ : ComposedPopHash (Δ / 100) 1 m ((d.P ∪ d.Q).image (embedVal W a))),
      let a_rem : ℤ → Option ℝ := fun i => if i ∈ d.P then none else a i
      H₁.popHash.bound ≤ convPopHashBound (4 * L) #d.P ∧
      Fintype.card H₁.Seed ≤
        75 ^ #d.P * (2 * max (4 * convPopHashBound (4 * L) #d.P + 1) m) ^ 2 ∧
      H₂.popHash.bound ≤ convPopHashBound (4 * M) #(d.P ∪ d.Q) ∧
      Fintype.card H₂.Seed ≤
        75 ^ #(d.P ∪ d.Q) * (2 * max (4 * convPopHashBound (4 * M) #(d.P ∪ d.Q) + 1) m) ^ 2 ∧
      (n + 1) ^ 2 ≤ 2 * K * (#d.P) ^ 2 ∧
      Disjoint d.P (activeDom n a_rem) ∧
      (HasSymmRealConv n a_rem → HasSymmRealConv n a) ∧
      M * (∑ gh ∈ idxDom (2 * n) ×ˢ idxDom (2 * n),
        #(fredmanCandidates n a d.U Δ gh.1 gh.2)) ^ 2 ≤ 9 * (2 * n + 1) ^ 8 ∧
      (HasSymmRealConv n a →
        (∃ i ∈ d.P, ∃ j ∈ d.P, ∃ k ∈ d.P,
          i + j + k = 0 ∧ (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 ∧
          Fintype.card H₁.Seed ≤ (2 * 27 * 25 ^ 3) *
            #(Finset.univ.filter fun ω : H₁.Seed =>
              H₁.eval ω (embedVal W a i) + H₁.eval ω (embedVal W a j) +
                H₁.eval ω (embedVal W a k) = 0 ∧
              K * #((d.P ×ˢ d.P ×ˢ d.P).filter fun (u, v, w) =>
                H₁.eval ω (embedVal W a u) + H₁.eval ω (embedVal W a v) +
                  H₁.eval ω (embedVal W a w) = 0) < #(convIdxTriples n))) ∨
        (∃ i ∈ d.P ∪ d.Q, ∃ j ∈ d.Q, ∃ k ∈ d.P ∪ d.Q,
          i + j + k = 0 ∧ (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 ∧
          Fintype.card H₂.Seed ≤ (2 * 27 * 25 ^ 3) *
            #(Finset.univ.filter fun ω : H₂.Seed =>
              H₂.eval ω (embedVal W a i) + H₂.eval ω (embedVal W a j) +
                H₂.eval ω (embedVal W a k) = 0 ∧
              L * (#(((d.P ∪ d.Q) ×ˢ d.Q ×ˢ (d.P ∪ d.Q)).filter fun (u, v, w) =>
                H₂.eval ω (embedVal W a u) + H₂.eval ω (embedVal W a v) +
                  H₂.eval ω (embedVal W a w) = 0)) ^ 2 ≤ 9 * (2 * n + 1) ^ 4)) ∨
        (∃ i ∈ d.P, ∃ j ∈ d.U, ∃ k ∈ activeDom n a,
          i + j + k = 0 ∧ (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 ∧
          (#d.P) ^ 2 ≤ 4 * L *
            #((idxDom (2 * n) ×ˢ idxDom (2 * n)).filter fun (g, h) =>
              (j, k) ∈ fredmanCandidates n a d.U Δ g h)) ∨
        HasSymmRealConv n a_rem) := by
  classical
  set W := seqEmbedScale n a Δ
  set m := 2 * (27 * 25 ^ 3) * 50 * (2 * n + 1) ^ 3 + 1
  obtain ⟨d⟩ := exists_conv_PQU_decomp (L := L) (M := M) hΔ (le_refl W)
  have hP_sub : d.P ⊆ activeDom n a :=
    (subset_union_left.trans subset_union_left).trans d.union_eq.subset
  have hPQ_sub : d.P ∪ d.Q ⊆ activeDom n a := d.union_eq ▸ subset_union_left
  have hA_le : #(activeDom n a) ≤ 2 * n + 1 := card_activeDom_le n a
  have hm1 : 2 * (27 * 25 ^ 3) * 50 * (#d.P) ^ 3 + 1 ≤ m :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left ((card_le_card hP_sub).trans hA_le) 3)) 1
  have hm2 : 2 * (27 * 25 ^ 3) * 50 * (#(d.P ∪ d.Q)) ^ 3 + 1 ≤ m :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left ((card_le_card hPQ_sub).trans hA_le) 3)) 1
  obtain ⟨H₁, hH₁_bound, hH₁_seed, hH₁⟩ := type1_to_int_listing hΔ (le_refl W) hΔ_lt d hm1
  obtain ⟨H₂, hH₂_bound, hH₂_seed, hH₂⟩ := type2_to_int_listing hΔ (le_refl W) d hm2
  refine ⟨d, H₁, H₂, hH₁_bound, hH₁_seed, hH₂_bound, hH₂_seed,
    popular_card_lower_bound hΔ (le_refl W) hLM hLK h2Δ d, ?_, ?_,
    type3_fredman_expected_work hΔ (le_refl W) d, ?_⟩
  · rw [Finset.disjoint_left]
    intro i hiP hiR
    have hne := (mem_filter.mp hiR).2
    simp only [hiP, ↓reduceIte, Option.isSome_none] at hne
    exact Bool.false_ne_true hne
  · rintro ⟨i, hi, j, hj, k, hk, hijk, vi, vj, vk, hvi, hvj, hvk, hv⟩
    have pull : ∀ {u : ℤ} {v : ℝ}, (if u ∈ d.P then none else a u) = some v → a u = some v := by
      intro u v h; split_ifs at h; exact h
    exact ⟨i, hi, j, hj, k, hk, hijk, vi, vj, vk, pull hvi, pull hvj, pull hvk, hv⟩
  · rintro ⟨i, hi, j, hj, k, hk, hijk, vi, vj, vk, hvi, hvj, hvk, hv⟩
    have hiA : i ∈ activeDom n a := mem_filter.mpr ⟨hi, by simp [hvi]⟩
    have hjA : j ∈ activeDom n a := mem_filter.mpr ⟨hj, by simp [hvj]⟩
    have hkA : k ∈ activeDom n a := mem_filter.mpr ⟨hk, by simp [hvk]⟩
    have hget : (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 := by
      simp only [hvi, hvj, hvk, Option.getD_some]; exact hv
    have inPQ : ∀ x ∈ activeDom n a, x ∉ d.U → x ∈ d.P ∪ d.Q := fun x hx hnu => by
      rw [← d.union_eq] at hx; exact (mem_union.mp hx).elim id (fun h => absurd h hnu)
    rcases conv_four_type_cover d hiA hjA hkA with
      ⟨hiP, hjP, hkP⟩ | ⟨_, hQ, hiU, hjU, hkU⟩ | ⟨hP, hU⟩ | ⟨hiQU, hjQU, hkQU⟩
    · exact Or.inl ⟨i, hiP, j, hjP, k, hkP, hijk, hget, hH₁ i hiP j hjP k hkP hijk hget⟩
    · have hiS := inPQ i hiA hiU; have hjS := inPQ j hjA hjU; have hkS := inPQ k hkA hkU
      refine Or.inr (Or.inl ?_)
      rcases hQ with hiQ | hjQ | hkQ
      · exact ⟨j, hjS, i, hiQ, k, hkS, by omega, by linarith,
          hH₂ j hjS i hiQ k hkS (by omega) (by linarith)⟩
      · exact ⟨i, hiS, j, hjQ, k, hkS, hijk, hget, hH₂ i hiS j hjQ k hkS hijk hget⟩
      · exact ⟨i, hiS, k, hkQ, j, hjS, by omega, by linarith,
          hH₂ i hiS k hkQ j hjS (by omega) (by linarith)⟩
    · have disjPU : ∀ x, x ∈ d.P → x ∈ d.U → False := fun x hxP hxU =>
        Finset.disjoint_left.mp d.disj_PQU (mem_union_left _ hxP) hxU
      refine Or.inr (Or.inr (Or.inl ?_))
      rcases hP with hiP | hjP | hkP <;> rcases hU with hiU | hjU | hkU
      · exact (disjPU i hiP hiU).elim
      · exact ⟨i, hiP, j, hjU, k, hkA, hijk, hget,
          type3_fredman_completeness hΔ (le_refl W) d hiP hjU hkA hijk hget⟩
      · exact ⟨i, hiP, k, hkU, j, hjA, by omega, by linarith,
          type3_fredman_completeness hΔ (le_refl W) d hiP hkU hjA (by omega) (by linarith)⟩
      · exact ⟨j, hjP, i, hiU, k, hkA, by omega, by linarith,
          type3_fredman_completeness hΔ (le_refl W) d hjP hiU hkA (by omega) (by linarith)⟩
      · exact (disjPU j hjP hjU).elim
      · exact ⟨j, hjP, k, hkU, i, hiA, by omega, by linarith,
          type3_fredman_completeness hΔ (le_refl W) d hjP hkU hiA (by omega) (by linarith)⟩
      · exact ⟨k, hkP, i, hiU, j, hjA, by omega, by linarith,
          type3_fredman_completeness hΔ (le_refl W) d hkP hiU hjA (by omega) (by linarith)⟩
      · exact ⟨k, hkP, j, hjU, i, hiA, by omega, by linarith,
          type3_fredman_completeness hΔ (le_refl W) d hkP hjU hiA (by omega) (by linarith)⟩
      · exact (disjPU k hkP hkU).elim
    · have notP : ∀ x ∈ d.Q ∪ d.U, x ∉ d.P := fun x hx hxP => by
        rcases mem_union.mp hx with hxQ | hxU
        · exact Finset.disjoint_left.mp d.disj_PQ hxP hxQ
        · exact Finset.disjoint_left.mp d.disj_PQU (mem_union_left _ hxP) hxU
      exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, k, hk, hijk, vi, vj, vk,
        by simp [notP i hiQU, hvi], by simp [notP j hjQU, hvj], by simp [notP k hkQU, hvk], hv⟩))

/-- Parameter collapse identity for Theorem 5.1:
for `K = n ^ (ε / (40 * D))`, `L = K ^ (4 / ε)`, `M = L ^ 2 * K ^ 4`, we have
`K * L * M = n ^ ((5 + 12 / ε) * (ε / (40 * D)))`. -/
private theorem convToInt_KLM_eq {ε D n : ℝ} (hn : 0 < n) :
    let K : ℝ := n ^ (ε / (40 * D))
    let L : ℝ := K ^ (4 / ε)
    let M : ℝ := L ^ (2 : ℝ) * K ^ (4 : ℝ)
    K * L * M = n ^ ((5 + 12 / ε) * (ε / (40 * D))) := by
  dsimp only
  set K := n ^ (ε / (40 * D))
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hn _
  have hL2 : (K ^ (4 / ε)) ^ (2 : ℝ) = K ^ (8 / ε) := by
    rw [← Real.rpow_mul hK_pos.le]
    congr 1
    ring
  have hM_eq : (K ^ (4 / ε)) ^ (2 : ℝ) * K ^ (4 : ℝ) = K ^ (8 / ε + 4) := by
    rw [hL2, ← Real.rpow_add hK_pos]
  calc K * K ^ (4 / ε) * ((K ^ (4 / ε)) ^ (2 : ℝ) * K ^ (4 : ℝ))
      = K ^ (1 : ℝ) * K ^ (4 / ε) * K ^ (8 / ε + 4) := by rw [Real.rpow_one, hM_eq]
    _ = K ^ (1 + 4 / ε + (8 / ε + 4)) := by rw [← Real.rpow_add hK_pos, ← Real.rpow_add hK_pos]
    _ = K ^ (5 + 12 / ε) := by congr 1; ring
    _ = n ^ ((ε / (40 * D)) * (5 + 12 / ε)) := by
        dsimp only [K]
        rw [← Real.rpow_mul hn.le]
    _ = n ^ ((5 + 12 / ε) * (ε / (40 * D))) := by congr 1; ring

/-- **Supporting algebraic exponent inequalities for Stage 2** (a step of [FischerPolakSchmidt2026],
Theorem 5.1, pp. 24, 33–34; numerical inequalities on chosen work terms, not a comparison-addition
runtime bound): for any real `ε ∈ (0, 1]`, degree `D ≥ 1`, and `n ≥ 1`, setting
`K = n ^ (ε / (40 * D))`, `L = K ^ (4 / ε)`, `M = L ^ 2 * K ^ 4`, and `α = ε ^ 2 / (80 * D)`,
each chosen work term in the peeling schedule is bounded by `n ^ (2 - α)`. -/
theorem convToInt_exponent_transfer {ε D : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hD : 1 ≤ D)
    {n : ℝ} (hn : 1 ≤ n) :
    let K : ℝ := n ^ (ε / (40 * D))
    let L : ℝ := K ^ (4 / ε)
    let M : ℝ := L ^ (2 : ℝ) * K ^ (4 : ℝ)
    let α : ℝ := ε ^ 2 / (80 * D)
    0 < α ∧
    n * (K * L * M) ^ D ≤ n ^ (2 - α) ∧
    n ^ (2 : ℝ) / K ^ (ε / 2) ≤ n ^ (2 - α) ∧
    n ^ (2 : ℝ) * K ^ ((1 : ℝ) / 2) / L ^ (ε / 4) ≤ n ^ (2 - α) ∧
    n ^ (2 : ℝ) * K ^ ((3 : ℝ) / 2) * L / M ^ ((1 : ℝ) / 2) ≤ n ^ (2 - α) := by
  dsimp only
  have hn_pos : 0 < n := by linarith
  have hn0 : 0 ≤ n := hn_pos.le
  have hK_pos : 0 < n ^ (ε / (40 * D)) := Real.rpow_pos_of_pos hn_pos _
  have hK_ge1 : 1 ≤ n ^ (ε / (40 * D)) := Real.one_le_rpow hn (by positivity)
  set K := n ^ (ε / (40 * D))
  set L := K ^ (4 / ε)
  set M := L ^ (2 : ℝ) * K ^ (4 : ℝ)
  set α := ε ^ 2 / (80 * D)
  have hα_pos : 0 < α := by positivity
  have hterm1 : n * (K * L * M) ^ D ≤ n ^ (2 - α) := by
    rw [convToInt_KLM_eq hn_pos, ← Real.rpow_mul hn0]
    have hprod : n * n ^ ((5 + 12 / ε) * (ε / (40 * D)) * D) =
        n ^ (1 + (5 + 12 / ε) * (ε / (40 * D)) * D) := by
      conv_lhs =>
        lhs
        rw [← Real.rpow_one n]
      rw [← Real.rpow_add hn_pos]
    rw [hprod]
    refine Real.rpow_le_rpow_of_exponent_le hn ?_
    have hsimp : (5 + 12 / ε) * (ε / (40 * D)) * D = (5 * ε + 12) / 40 := by field_simp
    rw [hsimp]
    have hα_le : α ≤ 1 / 80 := by
      dsimp only [α]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hK_eps : K ^ (ε / 2) = n ^ α := by
    dsimp only [K, α]
    rw [← Real.rpow_mul hn0]
    congr 1
    field_simp
    ring
  have hterm2 : n ^ (2 : ℝ) / K ^ (ε / 2) ≤ n ^ (2 - α) := by
    rw [hK_eps, ← Real.rpow_sub hn_pos]
  have hL_eps : L ^ (ε / 4) = K := by
    dsimp only [L]
    rw [← Real.rpow_mul hK_pos.le]
    have hmul1 : 4 / ε * (ε / 4) = 1 := by field_simp
    rw [hmul1, Real.rpow_one]
  have hhalf_le : n ^ (2 : ℝ) / K ^ ((1 : ℝ) / 2) ≤ n ^ (2 - α) := by
    have hmono : K ^ (ε / 2) ≤ K ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le hK_ge1 (by linarith)
    exact (div_le_div_of_nonneg_left (Real.rpow_nonneg hn0 _)
      (Real.rpow_pos_of_pos hK_pos _) hmono).trans hterm2
  have hterm3 : n ^ (2 : ℝ) * K ^ ((1 : ℝ) / 2) / L ^ (ε / 4) ≤ n ^ (2 - α) := by
    rw [hL_eps]
    have hK_half : K ^ ((1 : ℝ) / 2) / K = (K ^ ((1 : ℝ) / 2))⁻¹ := by
      conv_lhs =>
        rhs
        rw [← Real.rpow_one K]
      rw [← Real.rpow_sub hK_pos, show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by ring,
        Real.rpow_neg hK_pos.le]
    rw [mul_div_assoc, hK_half, ← div_eq_mul_inv]
    exact hhalf_le
  have hterm4 : n ^ (2 : ℝ) * K ^ ((3 : ℝ) / 2) * L / M ^ ((1 : ℝ) / 2) ≤ n ^ (2 - α) := by
    have hL_pos : 0 < L := Real.rpow_pos_of_pos hK_pos _
    have hL1 : (L ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) = L := by
      rw [← Real.rpow_mul hL_pos.le 2 ((1 : ℝ) / 2),
        show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, Real.rpow_one]
    have hK2 : (K ^ (4 : ℝ)) ^ ((1 : ℝ) / 2) = K ^ (2 : ℝ) := by
      rw [← Real.rpow_mul hK_pos.le 4 ((1 : ℝ) / 2),
        show (4 : ℝ) * ((1 : ℝ) / 2) = 2 by norm_num]
    have hM_sqrt : M ^ ((1 : ℝ) / 2) = L * K ^ (2 : ℝ) := by
      change (L ^ (2 : ℝ) * K ^ (4 : ℝ)) ^ ((1 : ℝ) / 2) = L * K ^ (2 : ℝ)
      rw [Real.mul_rpow (Real.rpow_nonneg hL_pos.le _) (Real.rpow_nonneg hK_pos.le _), hL1, hK2]
    rw [hM_sqrt]
    have hcancel : n ^ (2 : ℝ) * K ^ ((3 : ℝ) / 2) * L / (L * K ^ (2 : ℝ)) =
        n ^ (2 : ℝ) / K ^ ((1 : ℝ) / 2) := by
      have hK2' : K ^ (2 : ℝ) = K ^ ((3 : ℝ) / 2) * K ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_add hK_pos]
        congr 1
        ring
      rw [hK2']
      have hLne : L ≠ 0 := hL_pos.ne'
      have hK32ne : K ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
      field_simp
    rw [hcancel]
    exact hhalf_le
  exact ⟨hα_pos, hterm1, hterm2, hterm3, hterm4⟩

/-! ### Inline Non-Vacuity Example -/

private example : (0 : ℝ) < (1 : ℝ) ^ 2 / (80 * (1 : ℝ)) :=
  (convToInt_exponent_transfer (ε := 1) (D := 1) (n := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

end Cslib.Algorithms.ThreeSum.RealToInt
