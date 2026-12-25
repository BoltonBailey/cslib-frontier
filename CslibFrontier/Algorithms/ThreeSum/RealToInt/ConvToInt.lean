/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ThreeSum.RealToInt.RealToConv
import CslibFrontier.Foundations.Data.List.Finset
import Mathlib.Algebra.Order.Chebyshev

/-!
# Supporting Components for Real Convolution 3SUM to Integer 3SUM (§5.2–§5.6)

This module formalizes supporting combinatorial, hashing, counting, and algebraic
exponent-inequality steps for Sections 5.2–5.6 of [FischerPolakSchmidt2026] (pp. 24–34;
computational model §1.1, pp. 2-3; input conventions §2.2, p. 9), linking symmetric Real Convolution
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
3. **Type 1 & Type 2 hashing steps (a step of Lemmas 5.7-5.8, pp. 29-31, in §5.4, pp. 28-31):**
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
  Reduction*][FischerPolakSchmidt2026], §1.1 (pp. 2-3), §2.2 (p. 9), and §5.2-§5.6 (Theorem 5.1,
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
  rw [idxDom, Int.card_Icc]
  omega

private theorem card_activeDom_le (n : ℕ) (a : ℤ → Option ℝ) : #(activeDom n a) ≤ 2 * n + 1 :=
  (card_filter_le _ _).trans_eq (card_idxDom n)

private theorem abs_getD_lt_div20 {n : ℕ} {a : ℤ → Option ℝ} {Δ : ℝ} {i : ℤ}
    (hi : i ∈ idxDom n) : |(a i).getD 0| < seqEmbedScale n a Δ / 20 - max Δ 0 := by
  have hle := Finset.single_le_sum (f := fun j => (a j).elim 0 (fun x => |x|))
    (fun j _ => by cases a j <;> simp [abs_nonneg]) hi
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
  have hWpos := seqEmbedScale_pos n a Δ
  rw [max_eq_left hΔ] at hr
  by_contra hk
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
  have hmul : W ≤ |(k : ℝ) * W| := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < W)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk1 (by linarith : 0 ≤ W)
  have htri := abs_sub_abs_le_abs_sub ((k : ℝ) * W) (-r)
  simp only [sub_neg_eq_add, abs_neg] at htri
  linarith

/-- Shared equivalence for embedded integer linear forms: when `|r| < 5 * (W/20 - Δ)`,
`|k * W + r| ≤ δ` iff `k = 0 ∧ |r| ≤ δ`. -/
private theorem embed_linear_iff {n : ℕ} {a : ℤ → Option ℝ} {Δ W δ : ℝ}
    (hΔ : 0 ≤ Δ) (hδ : δ ≤ 2 * Δ) (hW : seqEmbedScale n a Δ ≤ W)
    {k : ℤ} {r : ℝ} (hr : |r| < 5 * (seqEmbedScale n a Δ / 20 - max Δ 0)) :
    |(k : ℝ) * W + r| ≤ δ ↔ k = 0 ∧ |r| ≤ δ :=
  ⟨fun hle =>
    have h0 := int_coeff_zero_of_embed_bound hΔ hW hr (hle.trans hδ)
    ⟨h0, by simpa only [h0, Int.cast_zero, zero_mul, zero_add] using hle⟩,
   fun ⟨h0, hle⟩ => by simpa only [h0, Int.cast_zero, zero_mul, zero_add] using hle⟩

/-- Shared injectivity/spacing step: two active indices whose embedded values lie within `2 * Δ`
must coincide. -/
private theorem eq_of_embedVal_sub_le {n : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) {i j : ℤ}
    (hi : i ∈ activeDom n a) (hj : j ∈ activeDom n a)
    (hdist : |embedVal W a i - embedVal W a j| ≤ 2 * Δ) : i = j := by
  have h1 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hi).1
  have h2 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hj).1
  have hr : |(a i).getD 0 - (a j).getD 0| < 5 * (seqEmbedScale n a Δ / 20 - max Δ 0) := by
    linarith [abs_sub ((a i).getD 0) ((a j).getD 0), abs_nonneg ((a i).getD 0),
      abs_nonneg ((a j).getD 0)]
  rw [show embedVal W a i - embedVal W a j =
      ((i - j : ℤ) : ℝ) * W + ((a i).getD 0 - (a j).getD 0) by
    unfold embedVal
    push_cast
    ring] at hdist
  have h0 := ((embed_linear_iff hΔ le_rfl hW hr).mp hdist).1
  omega

private theorem embedVal_injOn {n : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) :
    Set.InjOn (embedVal W a) (activeDom n a) := fun _ hi _ hj heq =>
  eq_of_embedVal_sub_le hΔ hW hi hj
    (by simpa only [heq, sub_self, abs_zero] using mul_nonneg zero_le_two hΔ)

private theorem indexedSet_isSpaced {n : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) :
    IsSpaced (2 * Δ) (indexedSet n W a) := by
  classical
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  refine (card_le_card (t := {embedVal W a i}) fun y hy => ?_).trans_eq (card_singleton _)
  obtain ⟨hyI, hdist⟩ := mem_filter.mp hy
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hyI
  exact mem_singleton.mpr (congrArg _ (eq_of_embedVal_sub_le hΔ hW hi hj hdist).symm)

theorem embed_threeSum_iff {n : ℕ} {a : ℤ → Option ℝ} {Δ W δ : ℝ}
    (hΔ : 0 ≤ Δ) (hδ : δ ≤ 2 * Δ) (hW : seqEmbedScale n a Δ ≤ W)
    {i j k : ℤ} (hi : i ∈ activeDom n a) (hj : j ∈ activeDom n a) (hk : k ∈ activeDom n a) :
    |embedVal W a i + embedVal W a j + embedVal W a k| ≤ δ ↔
      i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ δ := by
  have h1 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hi).1
  have h2 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hj).1
  have h3 := abs_getD_lt_div20 (a := a) (Δ := Δ) (mem_filter.mp hk).1
  rw [show embedVal W a i + embedVal W a j + embedVal W a k =
      ((i + j + k : ℤ) : ℝ) * W + ((a i).getD 0 + (a j).getD 0 + (a k).getD 0) by
    unfold embedVal
    push_cast
    ring]
  exact embed_linear_iff hΔ hδ hW (by
    linarith [abs_add_three ((a i).getD 0) ((a j).getD 0) ((a k).getD 0),
      abs_nonneg ((a i).getD 0)])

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
  rw [show embedVal W a i + embedVal W a j - (embedVal W a k + embedVal W a l) =
      ((i + j - (k + l) : ℤ) : ℝ) * W +
        ((a i).getD 0 + (a j).getD 0 - ((a k).getD 0 + (a l).getD 0)) by
    unfold embedVal
    push_cast
    ring]
  rw [embed_linear_iff hΔ hδ hW (by
    linarith [abs_sub ((a i).getD 0 + (a j).getD 0) ((a k).getD 0 + (a l).getD 0),
      abs_add_le ((a i).getD 0) ((a j).getD 0), abs_add_le ((a k).getD 0) ((a l).getD 0),
      abs_nonneg ((a i).getD 0)]), sub_eq_zero]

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
  rw [show embedVal W a j + embedVal W a k + embedVal W a p + embedVal W a q - embedVal W a r =
      ((j + k + p + q - r : ℤ) : ℝ) * W +
        ((a j).getD 0 + (a k).getD 0 + (a p).getD 0 + (a q).getD 0 - (a r).getD 0) by
    unfold embedVal
    push_cast
    ring]
  rw [embed_linear_iff hΔ le_rfl hW (by
    linarith [abs_sub ((a j).getD 0 + (a k).getD 0 + (a p).getD 0 + (a q).getD 0) ((a r).getD 0),
      abs_add_le ((a j).getD 0 + (a k).getD 0 + (a p).getD 0) ((a q).getD 0),
      abs_add_three ((a j).getD 0) ((a k).getD 0) ((a p).getD 0)]), sub_eq_zero]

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
  refine ⟨?_, ?_⟩
  · refine (show #(Finset.Icc (0 : ℤ) n ×ˢ Finset.Icc (-(n : ℤ)) 0) = (n + 1) ^ 2 by
      rw [card_product, Int.card_Icc, Int.card_Icc, sq]
      congr 1
      omega).symm.trans_le <|
      Finset.card_le_card_of_injOn (fun (i, j) => (i, j, -(i + j))) ?_ ?_
    · rintro ⟨i, j⟩ hij
      have hi := mem_Icc.mp (mem_product.mp hij).1
      have hj := mem_Icc.mp (mem_product.mp hij).2
      dsimp only
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr (by omega),
        mem_product.mpr ⟨mem_Icc.mpr (show -(n : ℤ) ≤ j ∧ j ≤ n by omega),
          mem_Icc.mpr (show -(n : ℤ) ≤ -(i + j) ∧ -(i + j) ≤ n by omega)⟩⟩, by ring⟩
    · rintro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h
      grind
  · refine (Finset.card_le_card_of_injOn (fun (i, j, _) => (i, j))
      (fun _ ht => mem_product.mpr ⟨(mem_product.mp (mem_filter.mp ht).1).1,
        (mem_product.mp (mem_product.mp (mem_filter.mp ht).1).2).1⟩) ?_).trans
      (by rw [card_product, card_idxDom, sq])
    rintro ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ h
    have hs1 : i₁ + j₁ + k₁ = 0 := (mem_filter.mp h₁).2
    have hs2 : i₂ + j₂ + k₂ = 0 := (mem_filter.mp h₂).2
    grind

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
  refine ⟨?_, fun hv_pos => ?_⟩
  · refine (show #(L.take r).toFinset = r by
      rw [List.toFinset_card_of_nodup hnd.take, List.length_take]
      omega).symm.trans_le <| card_le_card fun t ht => ?_
    obtain ⟨idx, hidx_lt, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp ht)
    rw [List.length_take] at hidx_lt
    rw [List.getElem_take] at hget
    refine mem_filter.mpr ⟨(hmemL t).mp (hget ▸ List.getElem_mem (by omega)), ?_⟩
    rw [← hget]
    rcases eq_or_lt_of_le (show idx ≤ r - 1 by omega) with rfl | hlt
    · exact le_refl _
    · exact List.pairwise_iff_getElem.mp hsort idx (r - 1) (by omega) hrm1_lt hlt
  · refine (card_le_card (t := (L.take (r - 1)).toFinset) fun t ht => ?_).trans <|
      (List.toFinset_card_le _).trans (by
        rw [List.length_take]
        omega)
    obtain ⟨htV, hkey⟩ := mem_filter.mp ht
    have hidx_lt : L.idxOf t < L.length := List.idxOf_lt_length_iff.mpr ((hmemL t).mpr htV)
    have hidx_lt_rm1 : L.idxOf t < r - 1 := by_contra fun hge => by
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
    have hlt_take : L.idxOf t < (L.take (r - 1)).length := by
      rw [List.length_take]
      omega
    have hget : (L.take (r - 1))[L.idxOf t]'hlt_take = t := by
      rw [List.getElem_take, List.getElem_idxOf]
    exact List.mem_toFinset.mpr (hget ▸ List.getElem_mem hlt_take)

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
    have := Nat.div_add_mod (N + K - 1) K
    have := Nat.mod_lt (N + K - 1) (by omega : 0 < K)
    change N ≤ K * ((N + K - 1) / K)
    omega
  have hKr_pred : K * (r - 1) < N := by
    have h1 : K * r ≤ N + K - 1 := Nat.mul_div_le (N + K - 1) K
    have : K * r = K * (r - 1) + K := by rw [← mul_add_one, Nat.sub_add_cancel hr_pos]
    omega
  by_cases hfew : #(validConvTriples n a) < r
  · exact Or.inr (Or.inl ((Nat.mul_le_mul_left K (by omega)).trans_lt hKr_pred))
  · let key (t : ℤ × ℤ × ℤ) : ℝ := |(a t.1).getD 0 + (a t.2.1).getD 0 + (a t.2.2).getD 0|
    let leKey (u v : ℤ × ℤ × ℤ) : Bool := decide (key u ≤ key v)
    set L := (validConvTriples n a).toList.mergeSort leKey
    have hperm : L.Perm (validConvTriples n a).toList := List.mergeSort_perm _ _
    have hlen : L.length = #(validConvTriples n a) := hperm.length_eq.trans (Finset.length_toList _)
    have hsort : L.Pairwise (fun u v => key u ≤ key v) :=
      (List.pairwise_mergeSort (le := leKey) (l := (validConvTriples n a).toList)
        (fun _ _ _ hxy hyz => decide_eq_true_eq.mpr
          ((decide_eq_true_eq.mp hxy).trans (decide_eq_true_eq.mp hyz)))
        (fun _ _ => by
          simp only [leKey, Bool.or_eq_true, decide_eq_true_eq]
          exact le_total _ _)).imp fun h => decide_eq_true_eq.mp h
    obtain ⟨hge_r, hle_rm1⟩ := approxConv_sorted_prefix_bounds hr_pos (by omega)
      (hperm.nodup_iff.mpr (Finset.nodup_toList _))
      (fun t => hperm.mem_iff.trans (Finset.mem_toList)) hsort
    set v := key (L[r - 1]'(by omega))
    by_cases hv0 : v = 0
    · exact Or.inl (hKr_ge.trans (Nat.mul_le_mul_left K (hv0 ▸ hge_r)))
    · have hv_pos : 0 < v := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hv0)
      refine Or.inr (Or.inr ⟨v / 2, by linarith,
        (Nat.mul_le_mul_left K (hle_rm1 hv_pos)).trans_lt hKr_pred, ?_⟩)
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
  have hemb_card : #emb = #S := card_image_of_injOn ((embedVal_injOn hΔ hW).mono hS)
  obtain ⟨Phat, hPhat_sub, hpop, hE, _⟩ := exists_popular_unpopular_decomp (2 * Δ) emb K
  set P := S.filter fun i => embedVal W a i ∈ Phat
  have hP_img : P.image (embedVal W a) = Phat := Finset.ext fun x => by
    simp only [mem_image, mem_filter, P]
    exact ⟨fun ⟨_, ⟨_, hx⟩, h⟩ => h ▸ hx, fun hx => by
      obtain ⟨i, hiS, rfl⟩ := mem_image.mp (hPhat_sub hx)
      exact ⟨i, ⟨hiS, hx⟩, rfl⟩⟩
  have hU_img : (S \ P).image (embedVal W a) = emb \ Phat := Finset.ext fun x => by
    simp only [mem_image, mem_sdiff, mem_filter, P, emb]
    exact ⟨fun ⟨i, ⟨hiS, hnot⟩, h⟩ => ⟨⟨i, hiS, h⟩, fun hx => hnot ⟨hiS, h ▸ hx⟩⟩,
      fun ⟨⟨i, hiS, h⟩, hnot⟩ => ⟨i, ⟨hiS, fun hx => hnot (h ▸ hx.2)⟩, h⟩⟩
  refine ⟨P, filter_subset _ _, fun i hi => ?_, by rwa [hU_img, ← hemb_card]⟩
  have hx := hpop (embedVal W a i) (mem_filter.mp hi).2
  rwa [hemb_card, ← hP_img] at hx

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
  set Q := S \ P
  set U := activeDom n a \ S
  have hPQ_eq : P ∪ Q = S := Finset.union_sdiff_of_subset hP_sub
  exact ⟨{
    P := P, Q := Q, U := U
    disj_PQ := disjoint_sdiff_self_right
    disj_PQU := hPQ_eq.symm ▸ disjoint_sdiff_self_right
    union_eq := hPQ_eq.symm ▸ Finset.union_sdiff_of_subset hS_sub
    pop_P := fun i hi => (Nat.pow_le_pow_left (card_le_card hP_sub) 2).trans (hP_pop i hi)
    pop_PQ := fun i hi => by
      rw [hPQ_eq] at hi ⊢
      exact (Nat.pow_le_pow_left (card_le_card hS_sub) 2).trans (hS_pop i hi)
    energy_Q := hPQ_eq.symm ▸ hP_E.trans (Nat.pow_le_pow_left (card_le_card hS_sub) 3)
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
  rw [← d.union_eq] at hi hj hk
  simp only [mem_union] at hi hj hk ⊢
  grind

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
  have hcard_le : #((S₁ ×ˢ S₂ ×ˢ S₃).filter fun (i, j, k) =>
      i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ) ≤
      approxThreeSumCount (2 * Δ)
        (S₁.image (embedVal W a)) (S₂.image (embedVal W a)) (S₃.image (embedVal W a)) := by
    refine Finset.card_le_card_of_injOn
      (fun (i, j, k) => (embedVal W a i, embedVal W a j, embedVal W a k)) ?_ ?_
    · rintro ⟨i, j, k⟩ ht
      obtain ⟨hp, hijk, habs⟩ := mem_filter.mp ht
      obtain ⟨hi, hjk⟩ := mem_product.mp hp
      obtain ⟨hj, hk⟩ := mem_product.mp hjk
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hi,
        mem_product.mpr ⟨mem_image_of_mem _ hj, mem_image_of_mem _ hk⟩⟩,
        (embed_threeSum_iff hΔ le_rfl hW (h1 hi) (h2 hj) (h3 hk)).mpr ⟨hijk, habs⟩⟩
    · rintro ⟨i₁, j₁, k₁⟩ ht₁ ⟨i₂, j₂, k₂⟩ ht₂ heq
      obtain ⟨hi1, hjk1⟩ := mem_product.mp (mem_filter.mp ht₁).1
      obtain ⟨hj1, hk1⟩ := mem_product.mp hjk1
      obtain ⟨hi2, hjk2⟩ := mem_product.mp (mem_filter.mp ht₂).1
      obtain ⟨hj2, hk2⟩ := mem_product.mp hjk2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (hinj (h1 hi1) (h1 hi2) heq.1)
        (Prod.ext (hinj (h2 hj1) (h2 hj2) heq.2.1) (hinj (h3 hk1) (h3 hk2) heq.2.2))
  have hsq := approxThreeSumCount_sq_le_energy (by linarith : 0 ≤ 2 * Δ)
    ((indexedSet_isSpaced hΔ hW).mono_subset (image_subset_image h3))
    (A := S₁.image (embedVal W a)) (B := S₂.image (embedVal W a))
  rw [card_image_of_injOn (hinj.mono h3), mul_one] at hsq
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
  have rot_cover (D E : Finset ℤ) {i j k : ℤ} (hi : i ∈ D) (hj : j ∈ D) (hk : k ∈ D)
      (hijk : i + j + k = 0) (habs : |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ)
      (hE : i ∈ E ∨ j ∈ E ∨ k ∈ E) :
      let T := (D ×ˢ E ×ˢ D).filter fun (u, v, w) =>
        u + v + w = 0 ∧ |(a u).getD 0 + (a v).getD 0 + (a w).getD 0| ≤ 2 * Δ
      (i, j, k) ∈ T ∪ T.image rot1 ∪ T.image rot2 := by
    dsimp only
    rcases hE with hiE | hjE | hkE
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(j, i, k),
        mem_filter.mpr ⟨mem_product.mpr ⟨hj, mem_product.mpr ⟨hiE, hk⟩⟩,
          show j + i + k = 0 by omega,
          by simpa only [add_comm ((a j).getD 0) ((a i).getD 0)] using habs⟩, rfl⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hjE, hk⟩⟩, hijk, habs⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(i, k, j),
        mem_filter.mpr ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hkE, hj⟩⟩,
          show i + k + j = 0 by omega,
          by simpa only [add_assoc, add_comm ((a k).getD 0)] using habs⟩, rfl⟩)
  have hsub : ((approxConvTriples n a (2 * Δ)).filter fun (i, j, k) =>
      ¬(i ∈ d.P ∧ j ∈ d.P ∧ k ∈ d.P)) ⊆
      TU ∪ TU.image rot1 ∪ TU.image rot2 ∪ (TQ ∪ TQ.image rot1 ∪ TQ.image rot2) := by
    rintro ⟨i, j, k⟩ ht
    obtain ⟨happrox, hnotP⟩ := mem_filter.mp ht
    obtain ⟨hvalid, habs⟩ := mem_filter.mp happrox
    obtain ⟨hp, hijk⟩ := mem_filter.mp hvalid
    obtain ⟨hi, hjk⟩ := mem_product.mp hp
    obtain ⟨hj, hk⟩ := mem_product.mp hjk
    by_cases hU : i ∈ d.U ∨ j ∈ d.U ∨ k ∈ d.U
    · exact mem_union_left _ (rot_cover (activeDom n a) d.U hi hj hk hijk habs hU)
    · rw [← d.union_eq] at hi hj hk
      simp only [mem_union] at hi hj hk
      refine mem_union_right _ (rot_cover (d.P ∪ d.Q) d.Q
        (mem_union.mpr (by grind)) (mem_union.mpr (by grind)) (mem_union.mpr (by grind))
        hijk habs (by grind))
  have h3 (T : Finset (ℤ × ℤ × ℤ)) : #(T ∪ T.image rot1 ∪ T.image rot2) ≤ 3 * #T := by
    have := card_union_le (T ∪ T.image rot1) (T.image rot2)
    have := card_union_le T (T.image rot1)
    have := card_image_le (s := T) (f := rot1)
    have := card_image_le (s := T) (f := rot2)
    omega
  exact ((card_le_card hsub).trans (card_union_le _ _)).trans (Nat.add_le_add (h3 TU) (h3 TQ))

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
  have hS_sub : S ⊆ A := (subset_union_left : S ⊆ S ∪ d.U).trans d.union_eq.subset
  have hU_sub : d.U ⊆ A := (subset_union_right : d.U ⊆ S ∪ d.U).trans d.union_eq.subset
  have hA_card : #A ≤ 2 * n + 1 := card_activeDom_le n a
  set TU := (A ×ˢ d.U ×ˢ A).filter fun (i, j, k) =>
    i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ
  set TQ := (S ×ˢ d.Q ×ˢ S).filter fun (i, j, k) =>
    i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ
  have box_sq_le {D E : Finset ℤ} (hD : D ⊆ A) (hE : E ⊆ A)
      (hEn : L * approxEnergy (2 * Δ) (D.image (embedVal W a)) (E.image (embedVal W a)) ≤
        (#A) ^ 3) :
      L * (#((D ×ˢ E ×ˢ D).filter fun (i, j, k) =>
        i + j + k = 0 ∧ |(a i).getD 0 + (a j).getD 0 + (a k).getD 0| ≤ 2 * Δ)) ^ 2 ≤
        9 * (2 * n + 1) ^ 4 :=
    ((Nat.mul_le_mul_left L (card_approxConv_box_sq_le hΔ hW hD hE hD)).trans_eq (by ring)).trans <|
      (Nat.mul_le_mul_left (9 * #D) hEn).trans <|
        (Nat.mul_le_mul (Nat.mul_le_mul_left 9 ((card_le_card hD).trans hA_card))
          (Nat.pow_le_pow_left hA_card 3)).trans_eq (by ring)
  set T1 := (approxConvTriples n a (2 * Δ)).filter fun (i, j, k) => i ∈ d.P ∧ j ∈ d.P ∧ k ∈ d.P
  set Trest := (approxConvTriples n a (2 * Δ)).filter fun (i, j, k) =>
    ¬(i ∈ d.P ∧ j ∈ d.P ∧ k ∈ d.P)
  have hTrest_sq : L * (#Trest) ^ 2 ≤ 324 * (2 * n + 1) ^ 4 :=
    ((Nat.mul_le_mul_left L (show (#Trest) ^ 2 ≤ 18 * (#TU) ^ 2 + 18 * (#TQ) ^ 2 from
      (Nat.pow_le_pow_left (card_nonPop_approxConv_le d) 2).trans <| by
        zify
        linarith [sq_nonneg ((#TU : ℤ) - #TQ),
          show (3 * (#TU : ℤ) + 3 * #TQ) ^ 2 + 9 * ((#TU : ℤ) - #TQ) ^ 2 =
            18 * (#TU : ℤ) ^ 2 + 18 * (#TQ : ℤ) ^ 2 by ring])).trans_eq (by ring)).trans <|
      (Nat.add_le_add
        (Nat.mul_le_mul_left 18 (box_sq_le Subset.rfl hU_sub
          ((Nat.mul_le_mul_right _ hLM).trans d.energy_U)))
        (Nat.mul_le_mul_left 18 (box_sq_le hS_sub (subset_union_right.trans hS_sub)
          d.energy_Q))).trans_eq (by ring)
  have hTrest_small : 2 * K * #Trest ≤ (n + 1) ^ 2 := (Nat.pow_le_pow_iff_left two_ne_zero).mp <|
    Nat.le_of_mul_le_mul_left (calc 5184 * (2 * K * #Trest) ^ 2
        = 20736 * K ^ 2 * (#Trest) ^ 2 := by ring
      _ ≤ L * (#Trest) ^ 2 := Nat.mul_le_mul_right _ hLK
      _ ≤ 324 * (2 * n + 1) ^ 4 := hTrest_sq
      _ ≤ 324 * (2 * (n + 1)) ^ 4 :=
          Nat.mul_le_mul_left 324 (Nat.pow_le_pow_left (by omega) 4)
      _ = 5184 * ((n + 1) ^ 2) ^ 2 := by ring) (by decide)
  have hT1_le_P2 : #T1 ≤ (#d.P) ^ 2 :=
    (Finset.card_le_card_of_injOn (fun (i, j, _) => (i, j))
      (fun _ ht => mem_product.mpr ⟨(mem_filter.mp ht).2.1, (mem_filter.mp ht).2.2.1⟩)
      fun ⟨i₁, j₁, k₁⟩ h₁ ⟨i₂, j₂, k₂⟩ h₂ h => by
        have hs1 : i₁ + j₁ + k₁ = 0 := (mem_filter.mp (mem_filter.mp (mem_filter.mp h₁).1).1).2
        have hs2 : i₂ + j₂ + k₂ = 0 := (mem_filter.mp (mem_filter.mp (mem_filter.mp h₂).1).1).2
        grind).trans (by rw [card_product, sq])
  have h2 := Nat.mul_le_mul_left 2 ((card_convIdxTriples_bounds n).1.trans h2Δ)
  rw [← Finset.card_filter_add_card_filter_not (s := approxConvTriples n a (2 * Δ))
    (p := fun (i, j, k) => i ∈ d.P ∧ j ∈ d.P ∧ k ∈ d.P), mul_add, mul_add, ← mul_assoc,
    ← mul_assoc] at h2
  change 2 * (n + 1) ^ 2 ≤ 2 * K * #T1 + 2 * K * #Trest at h2
  have := Nat.mul_le_mul_left (2 * K) hT1_le_P2
  omega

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
  have := Nat.log_mono_right (b := 2) hs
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
  have hShat_sp : IsSpaced (Δ / 100) Shat := fun x hx =>
    (card_le_card fun _ hy => mem_filter.mpr
      ⟨(mem_filter.mp hy).1, by linarith [(mem_filter.mp hy).2]⟩).trans
      ((indexedSet_isSpaced hΔ hW).mono_subset (image_subset_image hS_sub) x hx)
  have hShat_card : #Shat = #S := card_image_of_injOn ((embedVal_injOn hΔ hW).mono hS_sub)
  have hCeq : ((200 : ℕ) : ℝ) * (Δ / 100) = 2 * Δ := by
    linarith [show ((200 : ℕ) : ℝ) = 200 by norm_num]
  obtain ⟨h₁, hh₁_bound⟩ := exists_popularIntHash (Δ := Δ / 100) (by linarith) (C := 200) (t := 1)
    (K := R) (by decide) hShat_sp fun x hx => by
      obtain ⟨i, hiS, rfl⟩ := mem_image.mp hx
      rw [hShat_card, hCeq]
      exact hPop i hiS
  obtain ⟨F⟩ := exists_linearHashFamily h₁.bound m
  let H : ComposedPopHash (Δ / 100) 1 m Shat := ⟨h₁, F⟩
  have hH_bound : H.popHash.bound ≤ convPopHashBound R #S := by
    simpa only [H, convPopHashBound, hShat_card] using hh₁_bound
  refine ⟨H, hH_bound,
    by simpa only [hShat_card] using conv_seed_card_le H (hShat_card.symm ▸ hH_bound),
    fun i hi j hj k hk hijk habs0 => ?_⟩
  have hcomp := H.completeness (mem_image_of_mem _ hi) (mem_image_of_mem _ hj)
    (mem_image_of_mem _ hk) (by
      have := (embed_threeSum_iff hΔ (by linarith : (0 : ℝ) ≤ 2 * Δ) hW
        (hS_sub hi) (hS_sub hj) (hS_sub hk)).mpr ⟨hijk, by rw [habs0, abs_zero]⟩
      linarith)
  set Far := (S ×ˢ S ×ˢ S).filter fun (u, v, w) =>
    100 * (Δ / 100) < |embedVal W a u + embedVal W a v + embedVal W a w|
  set BadSeeds := Far.biUnion fun (u, v, w) =>
    Finset.univ.filter fun ω : H.Seed =>
      H.eval ω (embedVal W a u) + H.eval ω (embedVal W a v) + H.eval ω (embedVal W a w) = 0
  have hbad_mul : m * #BadSeeds ≤ 50 * (#S) ^ 3 * Fintype.card H.Seed :=
    ((Nat.mul_le_mul_left m card_biUnion_le).trans_eq (Finset.mul_sum _ _ _)).trans <|
      (Finset.sum_le_card_nsmul Far _ (50 * Fintype.card H.Seed) fun ⟨u, v, w⟩ ht => by
        obtain ⟨hp, hfar⟩ := mem_filter.mp ht
        obtain ⟨hu, hv, hw⟩ := And.imp id mem_product.mp (mem_product.mp hp)
        exact H.falsePositive_count_le (by omega) (mem_image_of_mem _ hu)
          (mem_image_of_mem _ hv) (mem_image_of_mem _ hw) hfar).trans <|
      ((smul_eq_mul _ _).trans_le <| Nat.mul_le_mul_right _ <|
        (card_filter_le _ _).trans_eq (by rw [card_product, card_product])).trans_eq (by ring)
  have hbad_small : 2 * 27 * 25 ^ 3 * #BadSeeds ≤ Fintype.card H.Seed :=
    Nat.le_of_mul_le_mul_left (((show 50 * (#S) ^ 3 * (2 * 27 * 25 ^ 3 * #BadSeeds) =
        (2 * (27 * 25 ^ 3) * 50 * (#S) ^ 3) * #BadSeeds by ring).trans_le
      (Nat.mul_le_mul_right _ (by omega))).trans hbad_mul)
      (Nat.mul_pos (by decide) (Nat.pow_pos (card_pos.mpr ⟨i, hi⟩)))
  refine Nat.le_of_add_le_add_right (b := 2 * 27 * 25 ^ 3 * #BadSeeds) <|
    ((Nat.add_le_add_left hbad_small _).trans_eq (two_mul _).symm).trans <|
      ((Nat.mul_le_mul_left 2 hcomp).trans_eq (by ring)).trans <|
        (Nat.mul_le_mul_left (2 * 27 * 25 ^ 3) <|
          (card_le_card fun ω hω => (em (ω ∈ BadSeeds)).elim (mem_union_right _) fun hnot =>
            mem_union_left _ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hω).2,
              fun u hu v hv w hw hzero =>
                (embed_threeSum_iff hΔ (by linarith) hW (hS_sub hu) (hS_sub hv) (hS_sub hw)).mp <|
                  by_contra fun hgt => hnot <| mem_biUnion.mpr ⟨(u, v, w), mem_filter.mpr
                    ⟨mem_product.mpr ⟨hu, mem_product.mpr ⟨hv, hw⟩⟩, by linarith⟩,
                    mem_filter.mpr ⟨mem_univ _, hzero⟩⟩⟩)).trans
            (card_union_le _ _)).trans_eq (mul_add _ _ _)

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
  refine mem_filter.mpr ⟨mem_univ _, hhit, (Nat.mul_le_mul_left K (card_le_card ?_)).trans_lt hΔ_lt⟩
  rintro ⟨u, v, w⟩ ht
  obtain ⟨hp, hz⟩ := mem_filter.mp ht
  obtain ⟨hu, hvw⟩ := mem_product.mp hp
  obtain ⟨hv, hw⟩ := mem_product.mp hvw
  obtain ⟨huvw, habs⟩ := hsound u hu v hv w hw hz
  exact mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨hP_sub hu, mem_product.mpr ⟨hP_sub hv, hP_sub hw⟩⟩, huvw⟩, habs⟩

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
    obtain ⟨hu, hvw⟩ := mem_product.mp hp
    obtain ⟨hv, hw⟩ := mem_product.mp hvw
    obtain ⟨huvw, habs⟩ := hsound u hu v (hQ_sub hv) w hw hz
    exact mem_filter.mpr ⟨hp, huvw, by linarith⟩
  have hA_le : #(activeDom n a) ≤ 2 * n + 1 := card_activeDom_le n a
  exact ((Nat.mul_le_mul_left L ((Nat.pow_le_pow_left (card_le_card hsub) 2).trans
    (card_approxConv_box_sq_le hΔ hW hS_sub (hQ_sub.trans hS_sub) hS_sub))).trans_eq
      (by ring)).trans <|
    (Nat.mul_le_mul_left (9 * #S) d.energy_Q).trans <|
      (Nat.mul_le_mul (Nat.mul_le_mul_left 9 ((card_le_card hS_sub).trans hA_le))
        (Nat.pow_le_pow_left hA_le 3)).trans_eq (by ring)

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
  refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    obtain ⟨hp, habs⟩ := mem_filter.mp (mem_coe.mp hq)
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    dsimp only [Prod.swap]
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩,
      by simpa only [show b₁ + a₁ - (b₂ + a₂) = a₁ + b₁ - (a₂ + b₂) by ring] using habs⟩)
  · rintro ⟨⟨b₁, b₂⟩, ⟨a₁, a₂⟩⟩ hq
    obtain ⟨hp, habs⟩ := mem_filter.mp (mem_coe.mp hq)
    obtain ⟨hb, ha⟩ := mem_product.mp hp
    dsimp only [Prod.swap]
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩,
      by simpa only [show a₁ + b₁ - (a₂ + b₂) = b₁ + a₁ - (b₂ + a₂) by ring] using habs⟩)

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
  have hU_sub : d.U ⊆ A := (subset_union_right : d.U ⊆ (d.P ∪ d.Q) ∪ d.U).trans d.union_eq.subset
  have hinj := embedVal_injOn hΔ hW
  set Cpq := Ahat.image fun e => embedVal W a p + embedVal W a q - e
  have hCpq_sp : IsSpaced (2 * Δ) Cpq := fun x hx => by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    refine (card_le_card (t := {embedVal W a p + embedVal W a q - e}) fun y hy => ?_).trans_eq
      (card_singleton _)
    obtain ⟨hyC, hd⟩ := mem_filter.mp hy
    obtain ⟨e', he', rfl⟩ := mem_image.mp hyC
    have hd' : |e - e'| ≤ 2 * Δ := by
      rw [abs_sub_comm]
      simpa only [show embedVal W a p + embedVal W a q - e -
        (embedVal W a p + embedVal W a q - e') = e' - e by ring] using hd
    exact mem_singleton.mpr
      (congrArg _ ((indexedSet_isSpaced hΔ hW).eq_of_abs_sub_le he he' hd').symm)
  have hcard_le : #((fiveTuples n a d.U Δ).filter fun (_, (p', q', _)) => p' = p ∧ q' = q) ≤
      approxThreeSumCount (2 * Δ) Uhat Ahat Cpq := by
    refine Finset.card_le_card_of_injOn
      (fun ((j, k), (_, _, r)) =>
        (embedVal W a j, embedVal W a k, embedVal W a p + embedVal W a q - embedVal W a r)) ?_ ?_
    · rintro ⟨⟨j, k⟩, ⟨p', q', r⟩⟩ h
      obtain ⟨h5, rfl, rfl⟩ := mem_filter.mp h
      obtain ⟨hprod, heq, habs⟩ := mem_filter.mp h5
      obtain ⟨⟨hj, hk⟩, ⟨_, _, hr⟩⟩ :=
        And.imp mem_product.mp (fun h => And.imp id mem_product.mp (mem_product.mp h))
          (mem_product.mp hprod)
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_image_of_mem _ hj,
        mem_product.mpr ⟨mem_image_of_mem _ hk, mem_image_of_mem _ (mem_image_of_mem _ hr)⟩⟩, ?_⟩
      simpa only [show embedVal W a j + embedVal W a k +
        (embedVal W a p' + embedVal W a q' - embedVal W a r) =
        embedVal W a j + embedVal W a k + embedVal W a p' + embedVal W a q' -
          embedVal W a r by ring] using
        (embed_fiveTuple_iff hΔ hW (hU_sub hj) hk hp hq hr).mpr ⟨heq, habs⟩
    · rintro ⟨⟨j₁, k₁⟩, ⟨p₁, q₁, r₁⟩⟩ h₁ ⟨⟨j₂, k₂⟩, ⟨p₂, q₂, r₂⟩⟩ h₂ heq
      obtain ⟨h51, hp1, hq1⟩ := mem_filter.mp h₁
      obtain ⟨h52, hp2, hq2⟩ := mem_filter.mp h₂
      obtain ⟨hj1, hk1⟩ := mem_product.mp (mem_product.mp (mem_filter.mp h51).1).1
      obtain ⟨hj2, hk2⟩ := mem_product.mp (mem_product.mp (mem_filter.mp h52).1).1
      have hr1 := (mem_product.mp (mem_product.mp (mem_product.mp (mem_filter.mp h51).1).2).2).2
      have hr2 := (mem_product.mp (mem_product.mp (mem_product.mp (mem_filter.mp h52).1).2).2).2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Prod.ext (hinj (hU_sub hj1) (hU_sub hj2) heq.1) (hinj hk1 hk2 heq.2.1))
        (Prod.ext (hp1.trans hp2.symm)
          (Prod.ext (hq1.trans hq2.symm) (hinj hr1 hr2 (by linarith [heq.2.2]))))
  have hsq := approxThreeSumCount_sq_le_energy (by linarith : 0 ≤ 2 * Δ) hCpq_sp
    (A := Uhat) (B := Ahat)
  rw [approxEnergy_comm (2 * Δ) Uhat Ahat, mul_one] at hsq
  exact ((Nat.pow_le_pow_left hcard_le 2).trans hsq).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 9 (card_image_le.trans card_image_le)))

/-- **Unpopular 5-Tuple Bound** ([FischerPolakSchmidt2026], Lemma 5.9, pp. 31–32):
`M * (#(fiveTuples n a d.U Δ)) ^ 2 ≤ 9 * (2 * n + 1) ^ 8` (i.e., `≤ 3 * (2n + 1)^4 / √M`). -/
theorem card_fiveTuples_le {n L M : ℕ} {a : ℤ → Option ℝ} {Δ W : ℝ}
    (hΔ : 0 ≤ Δ) (hW : seqEmbedScale n a Δ ≤ W) (d : ConvPQUDecomp n L M a Δ W) :
    M * (#(fiveTuples n a d.U Δ)) ^ 2 ≤ 9 * (2 * n + 1) ^ 8 := by
  classical
  set A := activeDom n a
  have hfib : #(fiveTuples n a d.U Δ) = ∑ pq ∈ A ×ˢ A,
      #((fiveTuples n a d.U Δ).filter fun (_, (p', q', _)) => p' = pq.1 ∧ q' = pq.2) :=
    (Finset.card_eq_sum_card_fiberwise (s := fiveTuples n a d.U Δ) (t := A ×ˢ A)
      (f := fun (_, (p', q', _)) => (p', q')) fun _ ht =>
        have h2 := (mem_product.mp (mem_filter.mp ht).1).2
        mem_product.mpr ⟨(mem_product.mp h2).1, (mem_product.mp (mem_product.mp h2).2).1⟩).trans <|
      Finset.sum_congr rfl fun _ _ => congrArg Finset.card (Finset.ext fun ⟨⟨_, _⟩, ⟨_, _, _⟩⟩ => by
        simp only [mem_filter, Prod.ext_iff])
  have hcs : (#(fiveTuples n a d.U Δ)) ^ 2 ≤ #(A ×ˢ A) * ∑ pq ∈ A ×ˢ A,
      (#((fiveTuples n a d.U Δ).filter fun (_, (p', q', _)) => p' = pq.1 ∧ q' = pq.2)) ^ 2 := by
    rw [hfib]
    exact_mod_cast sq_sum_le_card_mul_sum_sq (s := A ×ˢ A)
      (f := fun pq : ℤ × ℤ => (#((fiveTuples n a d.U Δ).filter fun (_, (p', q', _)) =>
        p' = pq.1 ∧ q' = pq.2) : ℝ))
  refine ((Nat.mul_le_mul_left M hcs).trans_eq (by
    rw [← mul_assoc, mul_comm M, mul_assoc, Finset.mul_sum])).trans <|
    (Nat.mul_le_mul_left _ (Finset.sum_le_card_nsmul (A ×ˢ A) _ (9 * #A * (#A) ^ 3) fun pq hpq =>
      ((Nat.mul_le_mul_left M (card_fiveTuples_slice_sq_le hΔ hW d
        (mem_product.mp hpq).1 (mem_product.mp hpq).2)).trans_eq (by ring)).trans
        (Nat.mul_le_mul_left _ d.energy_U))).trans <|
      (by
        simp only [card_product, smul_eq_mul]
        ring : #(A ×ˢ A) * (#(A ×ˢ A) • (9 * #A * (#A) ^ 3)) = 9 * (#A) ^ 8).trans_le
        (Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left (card_activeDom_le n a) 8))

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
  set Q := (d.P ×ˢ d.P ×ˢ d.P).filter fun (i₃, i₄, i₂) =>
    i + i₂ = i₃ + i₄ ∧
    |(a i).getD 0 + (a i₂).getD 0 - ((a i₃).getD 0 + (a i₄).getD 0)| ≤ 2 * Δ
  have hQ_ge : approxRepTriple (2 * Δ) (d.P.image (embedVal W a)) (embedVal W a i) ≤ #Q :=
    (card_le_card (t := Q.image fun (u, v, w) =>
        (embedVal W a u, embedVal W a v, embedVal W a w)) fun ⟨x, y, z⟩ ht => by
      obtain ⟨hp, habs⟩ := mem_filter.mp ht
      obtain ⟨hx, hyz⟩ := mem_product.mp hp
      obtain ⟨hy, hz⟩ := mem_product.mp hyz
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hz
      refine mem_image.mpr ⟨(u, v, w), mem_filter.mpr
        ⟨mem_product.mpr ⟨hu, mem_product.mpr ⟨hv, hw⟩⟩, ?_⟩, rfl⟩
      exact (embed_quad_iff hΔ le_rfl hW (hP_sub hi) (hP_sub hw) (hP_sub hu) (hP_sub hv)).mp (by
        rw [abs_sub_comm]
        simpa only [show embedVal W a u + embedVal W a v - embedVal W a w - embedVal W a i =
          embedVal W a u + embedVal W a v - (embedVal W a i + embedVal W a w) by ring] using
          habs)).trans card_image_le
  have hQ_to_gh : #Q ≤ #((idxDom (2 * n) ×ˢ idxDom (2 * n)).filter fun (g, h) =>
      (j, k) ∈ fredmanCandidates n a d.U Δ g h) := by
    refine Finset.card_le_card_of_injOn (fun (i₃, i₄, _) => (j + i₃, k + i₄)) ?_ ?_
    · rintro ⟨i₃, i₄, i₂⟩ hq
      obtain ⟨hp, heq, habs⟩ := mem_filter.mp hq
      change i + i₂ = i₃ + i₄ at heq
      obtain ⟨hi3, hi42⟩ := mem_product.mp hp
      obtain ⟨hi4, hi2⟩ := mem_product.mp hi42
      have hjb := mem_Icc.mp (mem_filter.mp (hU_sub hj)).1
      have hkb := mem_Icc.mp (mem_filter.mp hk).1
      have h3b := mem_Icc.mp (mem_filter.mp (hP_sub hi3)).1
      have h4b : -(n : ℤ) ≤ i₄ ∧ i₄ ≤ n := mem_Icc.mp (mem_filter.mp (hP_sub hi4)).1
      have hgh : j + i₃ + (k + i₄) = i₂ := by omega
      dsimp only
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr (by omega), mem_Icc.mpr (by omega)⟩,
        mem_filter.mpr ⟨mem_product.mpr ⟨hj, hk⟩,
          by simpa only [add_sub_cancel_left] using hP_sub hi3,
          by simpa only [add_sub_cancel_left] using hP_sub hi4, hgh ▸ hP_sub hi2, ?_⟩⟩
      simp only [add_sub_cancel_left, hgh]
      rw [show (a j).getD 0 + (a i₃).getD 0 + (a k).getD 0 + (a i₄).getD 0 - (a i₂).getD 0 =
        -((a i).getD 0 + (a i₂).getD 0 - ((a i₃).getD 0 + (a i₄).getD 0)) by linarith, abs_neg]
      exact habs
    · rintro ⟨a₃, a₄, a₂⟩ h₁ ⟨b₃, b₄, b₂⟩ h₂ heq
      have h1e : i + a₂ = a₃ + a₄ := (mem_filter.mp h₁).2.1
      have h2e : i + b₂ = b₃ + b₄ := (mem_filter.mp h₂).2.1
      grind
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
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn
      (fun x => ((x.2.1, x.2.2), (x.1.1 - x.2.1, x.1.2 - x.2.2, x.1.1 + x.1.2))) ?_ ?_
    · rintro ⟨⟨g, h⟩, ⟨j, k⟩⟩ hx
      obtain ⟨hp, hgj, hhk, hgh, habs⟩ := mem_filter.mp (mem_sigma.mp hx).2
      obtain ⟨hj, hk⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hj, hk⟩,
        mem_product.mpr ⟨hgj, mem_product.mpr ⟨hhk, hgh⟩⟩⟩, by ring,
        by simpa only [show (a j).getD 0 + (a k).getD 0 + (a (g - j)).getD 0 +
          (a (h - k)).getD 0 - (a (g + h)).getD 0 =
          (a j).getD 0 + (a (g - j)).getD 0 + (a k).getD 0 +
          (a (h - k)).getD 0 - (a (g + h)).getD 0 by ring] using habs⟩
    · rintro ⟨⟨g₁, h₁⟩, ⟨j₁, k₁⟩⟩ _ ⟨⟨g₂, h₂⟩, ⟨j₂, k₂⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Sigma.ext (Prod.ext (by grind) (by grind)) (heq_of_eq (Prod.ext heq.1.1 heq.1.2))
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
  classical
  cases rounds with
  | nil => simp only [List.length_nil, zero_pow two_ne_zero, Nat.zero_le]
  | cons P₁ tl =>
    obtain ⟨P₀, hP₀, hP₀_min⟩ := Finset.exists_min_image (P₁ :: tl).toFinset Finset.card
      ⟨P₁, List.mem_toFinset.mpr List.mem_cons_self⟩
    have hlen_mul : (P₁ :: tl).length * #P₀ ≤ ((P₁ :: tl).map Finset.card).sum := by
      have hgen : ∀ l : List (Finset ℤ), (∀ P ∈ l, #P₀ ≤ #P) →
          l.length * #P₀ ≤ (l.map Finset.card).sum := fun l => by
        induction l with
        | nil => exact fun _ => by simp only [List.length_nil, zero_mul, Nat.zero_le]
        | cons h t ih =>
          intro hl
          simp only [List.length_cons, List.map_cons, List.sum_cons, add_mul, one_mul,
            add_comm (t.length * #P₀)]
          exact Nat.add_le_add (hl h List.mem_cons_self)
            (ih fun P hP => hl P (List.mem_cons_of_mem _ hP))
      exact hgen _ fun P hP => hP₀_min P (List.mem_toFinset.mpr hP)
    have hsum_le : ((P₁ :: tl).map Finset.card).sum ≤ 2 * (n + 1) := by
      rw [← Cslib.ForMathlib.Finset.card_foldr_union_of_pairwise hpw]
      have := (card_le_card (Cslib.ForMathlib.Finset.foldr_union_subset hsub)).trans_eq
        (card_idxDom n)
      omega
    exact Nat.le_of_mul_le_mul_right (calc
        (P₁ :: tl).length ^ 2 * (n + 1) ^ 2
          ≤ (P₁ :: tl).length ^ 2 * (2 * K * #P₀ ^ 2) :=
              Nat.mul_le_mul_left _ (hlb P₀ (List.mem_toFinset.mp hP₀))
        _ = 2 * K * ((P₁ :: tl).length * #P₀) ^ 2 := by ring
        _ ≤ 2 * K * (2 * (n + 1)) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hlen_mul.trans hsum_le) 2)
        _ = 8 * K * (n + 1) ^ 2 := by ring) (Nat.pow_pos (Nat.succ_pos n))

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
  have hhm {S : Finset ℤ} (hS : S ⊆ activeDom n a) :
      2 * (27 * 25 ^ 3) * 50 * (#S) ^ 3 + 1 ≤ m := by
    have := (card_le_card hS).trans (card_activeDom_le n a)
    dsimp only [m]
    gcongr
  obtain ⟨H₁, hH₁_bound, hH₁_seed, hH₁⟩ := type1_to_int_listing hΔ (le_refl W) hΔ_lt d
    (hhm ((subset_union_left.trans subset_union_left).trans d.union_eq.subset))
  obtain ⟨H₂, hH₂_bound, hH₂_seed, hH₂⟩ := type2_to_int_listing hΔ (le_refl W) d
    (hhm (d.union_eq ▸ subset_union_left))
  refine ⟨d, H₁, H₂, hH₁_bound, hH₁_seed, hH₂_bound, hH₂_seed,
    popular_card_lower_bound hΔ (le_refl W) hLM hLK h2Δ d,
    Finset.disjoint_left.mpr fun _ hiP hiR => by
      have hne := (mem_filter.mp hiR).2
      simp only [hiP, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hne,
    fun ⟨i, hi, j, hj, k, hk, hijk, vi, vj, vk, hvi, hvj, hvk, hv⟩ =>
      have pull {u : ℤ} {v : ℝ} (h : (if u ∈ d.P then none else a u) = some v) : a u = some v := by
        split_ifs at h
        exact h
      ⟨i, hi, j, hj, k, hk, hijk, vi, vj, vk, pull hvi, pull hvj, pull hvk, hv⟩,
    type3_fredman_expected_work hΔ (le_refl W) d,
    fun ⟨i, hi, j, hj, k, hk, hijk, vi, vj, vk, hvi, hvj, hvk, hv⟩ => ?_⟩
  have mkA {x : ℤ} {v : ℝ} (hx : x ∈ idxDom n) (hv : a x = some v) : x ∈ activeDom n a :=
    mem_filter.mpr ⟨hx, by simp [hv]⟩
  have hget : (a i).getD 0 + (a j).getD 0 + (a k).getD 0 = 0 := by
    simpa only [hvi, hvj, hvk, Option.getD_some] using hv
  have inPQ {x : ℤ} (hx : x ∈ activeDom n a) (hnu : x ∉ d.U) : x ∈ d.P ∪ d.Q :=
    (mem_union.mp (d.union_eq.symm ▸ hx)).elim id fun h => absurd h hnu
  rcases conv_four_type_cover d (mkA hi hvi) (mkA hj hvj) (mkA hk hvk) with
    ⟨hiP, hjP, hkP⟩ | ⟨_, hQ, hiU, hjU, hkU⟩ | ⟨hP, hU⟩ | ⟨hiQU, hjQU, hkQU⟩
  · exact Or.inl ⟨i, hiP, j, hjP, k, hkP, hijk, hget, hH₁ i hiP j hjP k hkP hijk hget⟩
  · suffices ∃ u ∈ d.P ∪ d.Q, ∃ v ∈ d.Q, ∃ w ∈ d.P ∪ d.Q,
        u + v + w = 0 ∧ (a u).getD 0 + (a v).getD 0 + (a w).getD 0 = 0 by
      obtain ⟨u, hu, v, hv', w, hw, h1, h2⟩ := this
      exact Or.inr (Or.inl ⟨u, hu, v, hv', w, hw, h1, h2, hH₂ u hu v hv' w hw h1 h2⟩)
    rcases hQ with hiQ | hjQ | hkQ
    · exact ⟨j, inPQ (mkA hj hvj) hjU, i, hiQ, k, inPQ (mkA hk hvk) hkU, by omega, by linarith⟩
    · exact ⟨i, inPQ (mkA hi hvi) hiU, j, hjQ, k, inPQ (mkA hk hvk) hkU, hijk, hget⟩
    · exact ⟨i, inPQ (mkA hi hvi) hiU, k, hkQ, j, inPQ (mkA hj hvj) hjU, by omega, by linarith⟩
  · suffices ∃ u ∈ d.P, ∃ v ∈ d.U, ∃ w ∈ activeDom n a,
        u + v + w = 0 ∧ (a u).getD 0 + (a v).getD 0 + (a w).getD 0 = 0 by
      obtain ⟨u, hu, v, hv', w, hw, h1, h2⟩ := this
      exact Or.inr (Or.inr (Or.inl ⟨u, hu, v, hv', w, hw, h1, h2,
        type3_fredman_completeness hΔ le_rfl d hu hv' hw h1 h2⟩))
    rcases hP with hiP | hjP | hkP <;> rcases hU with hiU | hjU | hkU <;>
      first
      | exact (Finset.disjoint_left.mp d.disj_PQU (mem_union_left _ ‹_ ∈ d.P›) ‹_ ∈ d.U›).elim
      | exact ⟨_, ‹_ ∈ d.P›, _, ‹_ ∈ d.U›, k, mkA hk hvk, by omega, by linarith⟩
      | exact ⟨_, ‹_ ∈ d.P›, _, ‹_ ∈ d.U›, j, mkA hj hvj, by omega, by linarith⟩
      | exact ⟨_, ‹_ ∈ d.P›, _, ‹_ ∈ d.U›, i, mkA hi hvi, by omega, by linarith⟩
  · have notP {x : ℤ} (hx : x ∈ d.Q ∪ d.U) : x ∉ d.P := fun hxP =>
      (mem_union.mp hx).elim (Finset.disjoint_left.mp d.disj_PQ hxP)
        (Finset.disjoint_left.mp d.disj_PQU (mem_union_left _ hxP))
    exact Or.inr (Or.inr (Or.inr ⟨i, hi, j, hj, k, hk, hijk, vi, vj, vk,
      by simp [notP hiQU, hvi], by simp [notP hjQU, hvj], by simp [notP hkQU, hvk], hv⟩))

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
  rw [← Real.rpow_mul hK_pos.le, ← Real.rpow_add hK_pos, mul_assoc, ← Real.rpow_add hK_pos,
    mul_comm K, ← Real.rpow_add_one hK_pos.ne']
  dsimp only [K]
  rw [← Real.rpow_mul hn.le]
  congr 1
  ring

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
  have hK_pos : 0 < n ^ (ε / (40 * D)) := Real.rpow_pos_of_pos hn_pos _
  set K := n ^ (ε / (40 * D))
  set L := K ^ (4 / ε)
  set M := L ^ (2 : ℝ) * K ^ (4 : ℝ)
  set α := ε ^ 2 / (80 * D)
  have hK_eps : K ^ (ε / 2) = n ^ α := by
    dsimp only [K, α]
    rw [← Real.rpow_mul hn_pos.le]
    congr 1
    field_simp
    ring
  have hterm2 : n ^ (2 : ℝ) / K ^ (ε / 2) ≤ n ^ (2 - α) := by
    rw [hK_eps, ← Real.rpow_sub hn_pos]
  have hhalf_le : n ^ (2 : ℝ) / K ^ ((1 : ℝ) / 2) ≤ n ^ (2 - α) :=
    (div_le_div_of_nonneg_left (Real.rpow_nonneg hn_pos.le _) (Real.rpow_pos_of_pos hK_pos _)
      (Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow hn (by positivity))
        (by linarith))).trans hterm2
  refine ⟨by positivity, ?_, hterm2, ?_, ?_⟩
  · rw [convToInt_KLM_eq hn_pos, ← Real.rpow_mul hn_pos.le, mul_comm n,
      ← Real.rpow_add_one hn_pos.ne']
    refine Real.rpow_le_rpow_of_exponent_le hn ?_
    rw [show (5 + 12 / ε) * (ε / (40 * D)) * D = (5 * ε + 12) / 40 by field_simp]
    have hα_le : α ≤ 1 / 80 := by
      dsimp only [α]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : ε ^ 2 ≤ 1 := by
        rw [sq]
        exact (mul_le_of_le_one_left hε0.le hε1).trans hε1
      linarith
    linarith
  · rw [show L ^ (ε / 4) = K by
        rw [← Real.rpow_mul hK_pos.le, show 4 / ε * (ε / 4) = 1 by field_simp, Real.rpow_one],
      mul_div_assoc, show K ^ ((1 : ℝ) / 2) / K = (K ^ ((1 : ℝ) / 2))⁻¹ from
        eq_inv_of_mul_eq_one_left (by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hK_pos,
            show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, Real.rpow_one, div_self hK_pos.ne']),
      ← div_eq_mul_inv]
    exact hhalf_le
  · have hL_pos : 0 < L := Real.rpow_pos_of_pos hK_pos _
    have hM_sqrt : M ^ ((1 : ℝ) / 2) = L * (K ^ ((3 : ℝ) / 2) * K ^ ((1 : ℝ) / 2)) := by
      rw [show M = L ^ (2 : ℝ) * K ^ (4 : ℝ) from rfl,
        Real.mul_rpow (Real.rpow_nonneg hL_pos.le _) (Real.rpow_nonneg hK_pos.le _),
        ← Real.rpow_mul hL_pos.le 2 ((1 : ℝ) / 2), ← Real.rpow_mul hK_pos.le 4 ((1 : ℝ) / 2),
        ← Real.rpow_add hK_pos]
      norm_num
    rw [hM_sqrt, show n ^ (2 : ℝ) * K ^ ((3 : ℝ) / 2) * L /
        (L * (K ^ ((3 : ℝ) / 2) * K ^ ((1 : ℝ) / 2))) = n ^ (2 : ℝ) / K ^ ((1 : ℝ) / 2) by
      have := hL_pos.ne'
      have := (Real.rpow_pos_of_pos hK_pos ((3 : ℝ) / 2)).ne'
      field_simp]
    exact hhalf_le

/-! ### Inline Non-Vacuity Example -/

private example : (0 : ℝ) < (1 : ℝ) ^ 2 / (80 * (1 : ℝ)) :=
  (convToInt_exponent_transfer (ε := 1) (D := 1) (n := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

end Cslib.Algorithms.ThreeSum.RealToInt
