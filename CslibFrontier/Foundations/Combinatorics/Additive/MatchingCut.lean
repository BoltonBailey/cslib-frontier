/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# GKST Matching-Cut Inequality and `𝔽₂`-Span Bipartite Representation Bound

This module proves the combinatorial hypercube-like matching-cut inequality of Goldreich, Karloff,
Schulman, and Trevisan ([GoldreichKarloffSchulmanTrevisan2006]) and its additive `𝔽₂`-span
dimension corollary:

* `Cslib.Combinatorics.Additive.binary_entropy_ineq`,
  `Cslib.Combinatorics.Additive.entropy_drop_ge_two_mul`: binary entropy inequality
  `s + (1 / 2) * s * log₂ s + (1 / 2) * (N - s) * log₂ (N - s) ≤ (1 / 2) * N * log₂ N` for
  `0 ≤ s ≤ N / 2` and its multi-way partition generalization.
* `Cslib.Combinatorics.Additive.IsSym2Matching`: a finite set of non-diagonal vertex-disjoint
  unordered pairs, together with basic cardinality helpers `IsSym2Matching.subset`,
  `card_le_card_of_isSym2Matching_of_exists_mem`, `two_mul_card_le_of_isSym2Matching`, and
  `card_add_card_le_of_isSym2Matching_not_subset`.
* `Cslib.Combinatorics.Additive.gkst_matching_cut_finset`,
  `Cslib.Combinatorics.Additive.gkst_matching_cut`: if `M_i` are matchings on a finite vertex set
  `V` and `φ_j : V → ZMod 2` satisfy `φ_j u + φ_j v = δ_{i, j}` on every edge `s(u, v) ∈ M_i`,
  then `∑ i, |M_i| ≤ (1 / 2) * |V| * log₂ |V|` (tight for the `k` coordinate matchings of
  `{0, 1}^k`, where each `|M_i| = 2 ^ (k - 1)` and `|V| = 2 ^ k`).
* `Cslib.Combinatorics.Additive.finrank_span_le_of_bipartite_representations`: if `A, B, C` are
  finite subsets of an `𝔽₂`-vector space and every `z ∈ C` has at least `m > 0` additive
  representations `a + b = z` with `(a, b) ∈ E ⊆ A ×ˢ B`, then
  `finrank (ZMod 2) (span (ZMod 2) C) ≤ ((|A| + |B|) / (2 * m)) * log₂ (|A| + |B|)`.

Consumed by `CslibFrontier.Computability.LocallyDecodable.LinearTwoQueryGKST` to prove the
classical `2 ^ (Ω(δ ε k))` exponential blocklength lower bound for 2-query `𝔽₂`-linear locally
decodable codes ([GoldreichKarloffSchulmanTrevisan2006]).

## References

* [O. Goldreich, H. Karloff, L. J. Schulman, and L. Trevisan, *Lower Bounds for Linear Locally
  Decodable Codes and Private Information Retrieval*][GoldreichKarloffSchulmanTrevisan2006]
-/

public section

namespace Cslib.Combinatorics.Additive

/-! ### Binary entropy inequality -/

/-- Binary entropy inequality: for `0 ≤ s ≤ N / 2`,
`s + (1 / 2) * s * log₂ s + (1 / 2) * (N - s) * log₂ (N - s) ≤ (1 / 2) * N * log₂ N`. -/
theorem binary_entropy_ineq (s N : ℝ) (hs0 : 0 ≤ s) (hsN : s ≤ N / 2) :
    s + (1 / 2 : ℝ) * s * Real.logb 2 s + (1 / 2 : ℝ) * (N - s) * Real.logb 2 (N - s) ≤
      (1 / 2 : ℝ) * N * Real.logb 2 N := by
  rcases hs0.eq_or_lt with rfl | hs_pos
  · simp
  · have hN : 0 < N := by linarith
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 := mul_le_mul_of_nonneg_left
      (Real.log_div hN.ne' two_ne_zero ▸ Real.log_le_log hs_pos hsN) hs0
    have h2 := Real.convexOn_mul_log.2 (by norm_num : (1 : ℝ) ∈ Set.Ici 0)
      (by norm_num : (1 / 2 : ℝ) ∈ Set.Ici 0)
      (sub_nonneg.mpr <| (mul_div_assoc' 2 s N).symm ▸ (div_le_one hN).mpr (by linarith))
      (by positivity : 0 ≤ 2 * (s / N)) (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, one_div, Real.log_inv,
      show (1 - 2 * (s / N)) * 1 + 2 * (s / N) * 2⁻¹ = 1 - s / N by ring] at h2
    have h2' := mul_le_mul_of_nonneg_left h2 hN.le
    rw [show 1 - s / N = (N - s) / N by field_simp, Real.log_div (by linarith) hN.ne',
      show N * ((N - s) / N * (Real.log (N - s) - Real.log N)) =
        (N - s) * (Real.log (N - s) - Real.log N) by field_simp,
      show N * (2 * (s / N) * (2⁻¹ * -Real.log 2)) = -s * Real.log 2 by field_simp] at h2'
    rw [← mul_le_mul_iff_right₀ (show 0 < 2 * Real.log 2 by positivity)]
    simp only [Real.logb]
    calc _ = 2 * s * Real.log 2 + s * Real.log s + (N - s) * Real.log (N - s) := by field_simp
      _ ≤ N * Real.log N := by linarith
      _ = _ := by field_simp

/-- Multi-way binary entropy drop: if `0 ≤ a i` for `i ∈ s`, `2 * m ≤ ∑ i ∈ s, a i`, and
`m ≤ (∑ j ∈ s, a j) - a i` for every `i ∈ s`, then
`2 * m + ∑ i ∈ s, a i * log₂ (a i) ≤ (∑ i ∈ s, a i) * log₂ (∑ i ∈ s, a i)`. -/
theorem entropy_drop_ge_two_mul {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) {m : ℝ}
    (hm1 : 2 * m ≤ ∑ i ∈ s, a i) (hm2 : ∀ i ∈ s, m ≤ (∑ j ∈ s, a j) - a i) :
    2 * m + ∑ i ∈ s, a i * Real.logb 2 (a i) ≤ (∑ i ∈ s, a i) * Real.logb 2 (∑ i ∈ s, a i) := by
  classical
  set A : ℝ := ∑ i ∈ s, a i
  rcases (Finset.sum_nonneg ha).eq_or_lt with hA0 | hA_pos
  · have ha0 := (Finset.sum_eq_zero_iff_of_nonneg ha).mp hA0.symm
    rw [Finset.sum_eq_zero fun i hi => by rw [ha0 i hi, zero_mul], show A = 0 from hA0.symm,
      zero_mul, add_zero]
    linarith
  have hs : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hA_pos
    exact lt_irrefl 0 hA_pos
  obtain ⟨i_max, hi_mem, hi_max⟩ := Finset.exists_max_image s a hs
  by_cases hhalf : a i_max ≤ A / 2
  · have hsum_le : ∑ i ∈ s, a i * Real.logb 2 (a i) ≤ ∑ i ∈ s, a i * (Real.logb 2 A - 1) :=
      Finset.sum_le_sum fun i hi => by
        rcases (ha i hi).eq_or_lt with h0 | hpos
        · simp only [← h0, zero_mul, le_refl]
        · refine mul_le_mul_of_nonneg_left ?_ hpos.le
          have hmono : Real.logb 2 (a i) ≤ Real.logb 2 (A / 2) :=
            Real.logb_le_logb_of_le (by norm_num) hpos ((hi_max i hi).trans hhalf)
          rwa [Real.logb_div hA_pos.ne' two_ne_zero, Real.logb_self_eq_one (by norm_num)] at hmono
    rw [← Finset.sum_mul] at hsum_le
    linarith
  · set t : ℝ := A - a i_max
    have ht_eq : t = ∑ i ∈ s.erase i_max, a i := by
      linarith [Finset.sum_erase_add s a hi_mem]
    have hrest : ∑ i ∈ s.erase i_max, a i * Real.logb 2 (a i) ≤ t * Real.logb 2 t := by
      have hterm : ∑ i ∈ s.erase i_max, a i * Real.logb 2 (a i) ≤
          ∑ i ∈ s.erase i_max, a i * Real.logb 2 t :=
        Finset.sum_le_sum fun i hi => by
          rcases (ha i (Finset.mem_of_mem_erase hi)).eq_or_lt with h0 | hpos
          · simp only [← h0, zero_mul, le_refl]
          · exact mul_le_mul_of_nonneg_left
              (Real.logb_le_logb_of_le (by norm_num) hpos
                (ht_eq ▸ Finset.single_le_sum (fun j hj => ha j (Finset.mem_of_mem_erase hj)) hi))
              hpos.le
      rwa [← Finset.sum_mul, ← ht_eq] at hterm
    have hsplit := (Finset.sum_erase_add s (fun i => a i * Real.logb 2 (a i)) hi_mem).symm
    have hbin := binary_entropy_ineq t A
      (ht_eq ▸ Finset.sum_nonneg fun i hi => ha i (Finset.mem_of_mem_erase hi)) (by linarith)
    have hAt : A - t = a i_max := by
      simp only [t]
      ring
    rw [hAt] at hbin
    linarith [hm2 i_max hi_mem]

/-- Nonnegativity of `(1 / 2) * n * log₂ n` for every natural number `n`. -/
private lemma nat_mul_logb_two_nonneg (n : ℕ) :
    0 ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.logb 2 (n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact mul_nonneg (by positivity)
      (Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn))

/-! ### Matchings and `𝔽₂`-cut bound -/

/-- A finite set of unordered pairs `M : Finset (Sym2 V)` is a matching on `V` if every edge is
non-diagonal (connects two distinct vertices) and distinct edges share no vertex. -/
@[expose] def IsSym2Matching {V : Type*} (M : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬ (v ∈ e₁ ∧ v ∈ e₂)

/-- Any subset of a matching is a matching. -/
theorem IsSym2Matching.subset {V : Type*} {M : Finset (Sym2 V)} (M' : Finset (Sym2 V))
    (hM : IsSym2Matching M) (hsub : M' ⊆ M) : IsSym2Matching M' :=
  ⟨fun e he => hM.1 e (hsub he), fun e₁ he₁ e₂ he₂ => hM.2 e₁ (hsub he₁) e₂ (hsub he₂)⟩

/-- If every edge of a matching `M` contains at least one vertex in `T`, then `|M| ≤ |T|`. -/
theorem card_le_card_of_isSym2Matching_of_exists_mem {V : Type*} (M : Finset (Sym2 V))
    (T : Finset V) (hM : IsSym2Matching M) (hT : ∀ e ∈ M, ∃ v ∈ e, v ∈ T) :
    M.card ≤ T.card := by
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
    (fun e : M => (⟨(hT e.val e.property).choose, (hT e.val e.property).choose_spec.2⟩ : T))
    fun e₁ e₂ hf => by
      by_contra hne
      have hv : (hT e₁.val e₁.property).choose = (hT e₂.val e₂.property).choose :=
        congrArg Subtype.val hf
      exact hM.2 e₁.val e₁.property e₂.val e₂.property (Subtype.coe_ne_coe.mpr hne) _
        ⟨(hT e₁.val e₁.property).choose_spec.1, hv.symm ▸ (hT e₂.val e₂.property).choose_spec.1⟩

/-- Every matching `M` supported on a finite vertex set `S` satisfies `2 * |M| ≤ |S|`. -/
theorem two_mul_card_le_of_isSym2Matching {V : Type*} {M : Finset (Sym2 V)} {S : Finset V}
    (hM : IsSym2Matching M) (hMS : ∀ e ∈ M, ∀ v ∈ e, v ∈ S) : 2 * M.card ≤ S.card := by
  classical
  have hdisj : Set.PairwiseDisjoint (M : Set (Sym2 V)) Sym2.toFinset :=
    fun e₁ he₁ e₂ he₂ hne => Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
      hM.2 e₁ he₁ e₂ he₂ hne v ⟨Sym2.mem_toFinset.mp hv₁, Sym2.mem_toFinset.mp hv₂⟩
  have hsub : M.biUnion Sym2.toFinset ⊆ S := fun v hv => by
    rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
    exact hMS e he v (Sym2.mem_toFinset.mp hve)
  have htwo : ∑ e ∈ M, e.toFinset.card = 2 * M.card := by
    rw [Finset.sum_congr rfl fun e he => Sym2.card_toFinset_of_not_isDiag e (hM.1 e he),
      Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← htwo, ← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub

/-- If `M` is a matching supported on `S`, `T ⊆ S`, and no edge of `M` lies wholly inside `T`,
then `|M| + |T| ≤ |S|`. -/
theorem card_add_card_le_of_isSym2Matching_not_subset {V : Type*}
    {M : Finset (Sym2 V)} {S T : Finset V} (hTS : T ⊆ S)
    (hM : IsSym2Matching M) (hMS : ∀ e ∈ M, ∀ v ∈ e, v ∈ S)
    (hno : ∀ e ∈ M, ¬ (∀ v ∈ e, v ∈ T)) : M.card + T.card ≤ S.card := by
  classical
  have hle : M.card ≤ (S \ T).card :=
    card_le_card_of_isSym2Matching_of_exists_mem M (S \ T) hM fun e he => by
      have h1 := hno e he
      push Not at h1
      rcases h1 with ⟨v, hve, hvT⟩
      exact ⟨v, hve, Finset.mem_sdiff.mpr ⟨hMS e he v hve, hvT⟩⟩
  have hcard := Finset.card_sdiff_add_card_eq_card hTS
  omega

/-- A `ZMod 2`-valued function partitions a finite set `S` into its `0`- and `1`-fibers. -/
private lemma cut_partition_card_add {V : Type*} (S : Finset V) (f : V → ZMod 2) :
    (S.filter (fun v => f v = 0)).card + (S.filter (fun v => f v = 1)).card = S.card := by
  rw [Finset.filter_congr (q := fun v => ¬ f v = 0) fun v _ =>
    (by decide : ∀ x : ZMod 2, x = 1 ↔ x ≠ 0) (f v)]
  exact Finset.card_filter_add_card_filter_not (fun v => f v = 0)

/-- An edge in `S` whose endpoints sum to `1` under `f : V → ZMod 2` meets both fibers of `f`. -/
private lemma cut_edge_exists_mem_both {V : Type*} (S : Finset V) (f : V → ZMod 2) (e : Sym2 V)
    (heS : ∀ v ∈ e, v ∈ S) (hcut : ∀ u v, s(u, v) = e → f u + f v = 1) (b : ZMod 2) :
    ∃ v ∈ e, v ∈ S.filter (fun v => f v = b) := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases (by decide : ∀ x y b : ZMod 2, x + y = 1 → x = b ∨ y = b) _ _ b (hcut u v rfl) with
      hu | hv
    · exact ⟨u, Sym2.mem_mk_left u v, Finset.mem_filter.mpr ⟨heS u (Sym2.mem_mk_left u v), hu⟩⟩
    · exact ⟨v, Sym2.mem_mk_right u v, Finset.mem_filter.mpr ⟨heS v (Sym2.mem_mk_right u v), hv⟩⟩

/-- If every edge of `M` lies in `S` and its endpoints sum to `0` under `f : V → ZMod 2`, then
`M` splits disjointly into edges inside the `0`-fiber and edges inside the `1`-fiber. -/
private lemma monochromatic_matching_card_split {V : Type*} [DecidableEq V] (S : Finset V)
    (M : Finset (Sym2 V)) (f : V → ZMod 2)
    (hMS : ∀ e ∈ M, ∀ v ∈ e, v ∈ S)
    (hmono : ∀ u v, s(u, v) ∈ M → f u + f v = 0) :
    M.card =
      (M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 0))).card +
      (M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 1))).card := by
  have hcomp : M.filter (fun e => e.toFinset ⊆ S.filter (fun v => f v = 1)) =
      M.filter (fun e => ¬ e.toFinset ⊆ S.filter (fun v => f v = 0)) := by
    refine Finset.filter_congr fun e he => Sym2.inductionOn e (fun u v huv => ?_) he
    have hfg : f u = f v := CharTwo.add_eq_zero.mp (hmono u v huv)
    have hiff (b : ZMod 2) : s(u, v).toFinset ⊆ S.filter (fun w => f w = b) ↔ f u = b :=
      ⟨fun h => (Finset.mem_filter.mp (h (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)))).2,
        fun hb w hw => Finset.mem_filter.mpr ⟨hMS _ huv w (Sym2.mem_toFinset.mp hw),
          (Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw)).elim (· ▸ hb) (· ▸ hfg.symm.trans hb)⟩⟩
    rw [hiff 1, hiff 0]
    exact (by decide : ∀ x : ZMod 2, x = 1 ↔ x ≠ 0) (f u)
  rw [hcomp, Finset.card_filter_add_card_filter_not]

/-- Splitting the total matching size across the `0`- and `1`-fibers of `φ i₀`. -/
private lemma sum_card_split_of_cut {V ι : Type*} [DecidableEq V] [Fintype ι] [DecidableEq ι]
    (S : Finset V) (M : ι → Finset (Sym2 V)) (φ : ι → V → ZMod 2) (i₀ : ι)
    (hMS : ∀ i, ∀ e ∈ M i, ∀ v ∈ e, v ∈ S)
    (hcut : ∀ i j u v, s(u, v) ∈ M i → φ j u + φ j v = if i = j then 1 else 0) :
    let restrictTo (T : Finset V) : ι → Finset (Sym2 V) :=
      fun i => if i = i₀ then ∅ else (M i).filter (fun e => e.toFinset ⊆ T)
    ∑ i : ι, ((M i).card : ℝ) =
      ((M i₀).card : ℝ) +
        ∑ i : ι, ((restrictTo (S.filter fun v => φ i₀ v = 0) i).card : ℝ) +
        ∑ i : ι, ((restrictTo (S.filter fun v => φ i₀ v = 1) i).card : ℝ) := by
  intro restrictTo
  rw [show ((M i₀).card : ℝ) = ∑ i : ι, if i = i₀ then ((M i).card : ℝ) else 0 by simp,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = i₀
  · simp [hi, restrictTo]
  · simp only [ite_eq_right hi, zero_add, restrictTo]
    exact_mod_cast monochromatic_matching_card_split S (M i) (φ i₀) (hMS i)
      fun u v huv => by simpa [hi] using hcut i i₀ u v huv

/-- Matching-cut bound on a finite vertex subset `S ⊆ V` ([GoldreichKarloffSchulmanTrevisan2006]):
if `M_i` are matchings supported on `S` and `φ_j : V → ZMod 2` satisfy `φ_j u + φ_j v = δ_{i, j}`
on every edge `{u, v} ∈ M_i`, then `∑ i, |M_i| ≤ (1 / 2) * |S| * log₂ |S|`. -/
theorem gkst_matching_cut_finset {V ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset V) (M : ι → Finset (Sym2 V)) (φ : ι → V → ZMod 2)
    (hM : ∀ i, IsSym2Matching (M i))
    (hMS : ∀ i, ∀ e ∈ M i, ∀ v ∈ e, v ∈ S)
    (hcut : ∀ i j u v, s(u, v) ∈ M i → φ j u + φ j v = if i = j then 1 else 0) :
    ∑ i : ι, ((M i).card : ℝ) ≤ (1 / 2 : ℝ) * (S.card : ℝ) * Real.logb 2 (S.card : ℝ) := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S M with
  | ind n ih =>
    rw [← hn]
    by_cases hne : ∃ i₀, (M i₀).Nonempty
    · rcases hne with ⟨i₀, hM0⟩
      let S₀ := S.filter (fun v => φ i₀ v = 0)
      let S₁ := S.filter (fun v => φ i₀ v = 1)
      have hcard : S₀.card + S₁.card = S.card := cut_partition_card_add S (φ i₀)
      have hM0_le (b : ZMod 2) : (M i₀).card ≤ (S.filter fun v => φ i₀ v = b).card :=
        card_le_card_of_isSym2Matching_of_exists_mem _ _ (hM i₀) fun e he =>
          cut_edge_exists_mem_both S (φ i₀) e (hMS i₀ e he)
            (fun u v huv => by simpa using hcut i₀ i₀ u v (huv.symm ▸ he)) b
      have hM0_le0 : (M i₀).card ≤ S₀.card := hM0_le 0
      have hM0_le1 : (M i₀).card ≤ S₁.card := hM0_le 1
      have hM0_pos : 0 < (M i₀).card := hM0.card_pos
      let restrictTo (T : Finset V) : ι → Finset (Sym2 V) :=
        fun i => if i = i₀ then ∅ else (M i).filter (fun e => e.toFinset ⊆ T)
      have hmem {T i e} (he : e ∈ restrictTo T i) : e ∈ M i ∧ e.toFinset ⊆ T := by
        by_cases hi : i = i₀
        · simp [restrictTo, hi] at he
        · simpa [restrictTo, hi] using he
      have hih_side (T : Finset V) (hT : T.card < n) :=
        ih T.card hT T (restrictTo T) (fun i => (hM i).subset _ fun _ he => (hmem he).1)
          (fun _ _ he _ hv => (hmem he).2 (Sym2.mem_toFinset.mpr hv))
          (fun i j u v huv => hcut i j u v (hmem huv).1) rfl
      have hih0 := hih_side S₀ (by omega)
      have hih1 := hih_side S₁ (by omega)
      have hsum := sum_card_split_of_cut S M φ i₀ hMS hcut
      have hcr : (S₀.card : ℝ) + (S₁.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcard
      rcases le_total (S₀.card : ℝ) (S₁.card : ℝ) with hle | hle
      · have hent := binary_entropy_ineq S₀.card S.card (Nat.cast_nonneg _) (by linarith)
        rw [show (S.card : ℝ) - S₀.card = S₁.card by linarith] at hent
        linarith [Nat.cast_le (α := ℝ).mpr hM0_le0]
      · have hent := binary_entropy_ineq S₁.card S.card (Nat.cast_nonneg _) (by linarith)
        rw [show (S.card : ℝ) - S₁.card = S₀.card by linarith] at hent
        linarith [Nat.cast_le (α := ℝ).mpr hM0_le1]
    · push Not at hne
      rw [Finset.sum_eq_zero fun i _ => by simp [hne i]]
      exact nat_mul_logb_two_nonneg S.card

/-- Matching-cut bound on a finite vertex type `V` ([GoldreichKarloffSchulmanTrevisan2006]): if
`M_i` are matchings on `V` and `φ_j : V → ZMod 2` satisfy `φ_j u + φ_j v = δ_{i, j}` on every edge
`{u, v} ∈ M_i`, then `∑ i, |M_i| ≤ (1 / 2) * |V| * log₂ |V|`. -/
theorem gkst_matching_cut {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq ι]
    (M : ι → Finset (Sym2 V)) (φ : ι → V → ZMod 2)
    (hM : ∀ i, IsSym2Matching (M i))
    (hcut : ∀ i j u v, s(u, v) ∈ M i → φ j u + φ j v = if i = j then 1 else 0) :
    ∑ i : ι, ((M i).card : ℝ) ≤
      (1 / 2 : ℝ) * (Fintype.card V : ℝ) * Real.logb 2 (Fintype.card V : ℝ) := by
  simpa only [Finset.card_univ] using
    gkst_matching_cut_finset (Finset.univ : Finset V) M φ hM
      (fun _ _ _ v _ => Finset.mem_univ v) hcut

/-! ### `𝔽₂`-span dimension bound corollary -/

/-- Any finite linearly independent subset `B₀` of an `𝔽₂`-vector space admits dual linear
functionals `ψ : B₀ → (W →ₗ[ZMod 2] ZMod 2)` with `ψ j i = δ_{i, j}`. -/
private lemma exists_dual_functionals_of_linearIndependent {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]
    (B₀ : Finset W) (hli : LinearIndependent (ZMod 2) (Subtype.val : B₀ → W)) :
    ∃ ψ : B₀ → (W →ₗ[ZMod 2] ZMod 2),
      ∀ i j : B₀, ψ j i.val = if i = j then 1 else 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let U : Submodule (ZMod 2) W := Submodule.span (ZMod 2) (Set.range (Subtype.val : B₀ → W))
  let b := Module.Basis.span hli
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective U.subtype U.ker_subtype
  refine ⟨fun j => (b.coord j).comp π, fun i j => ?_⟩
  have hπi : π i.val = b i := by
    simpa [b, Module.Basis.span_apply] using LinearMap.congr_fun hπ (b i)
  simp [hπi, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, eq_comm]

/-- Any finite subset `C` of an `𝔽₂`-vector space contains a linearly independent subset `B₀ ⊆ C`
whose cardinality equals `finrank (ZMod 2) (span (ZMod 2) C)`. -/
private lemma exists_finset_basis_of_span {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] (C : Finset W) :
    ∃ B₀ : Finset W, B₀ ⊆ C ∧
      LinearIndependent (ZMod 2) (Subtype.val : B₀ → W) ∧
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (C : Set W)) = B₀.card := by
  classical
  obtain ⟨b, hbC, hspan, hli⟩ := exists_linearIndependent (ZMod 2) (C : Set W)
  have hb_fin : b.Finite := C.finite_toSet.subset hbC
  let B₀ : Finset W := hb_fin.toFinset
  have hli' : LinearIndependent (ZMod 2) (Subtype.val : B₀ → W) :=
    hli.comp (Equiv.subtypeEquivRight fun _ => hb_fin.mem_toFinset) (Equiv.injective _)
  refine ⟨B₀, fun _ hx => hbC (hb_fin.mem_toFinset.mp hx), hli', ?_⟩
  rw [← hspan, ← show Set.range (Subtype.val : B₀ → W) = b by ext; simp [B₀],
    finrank_span_eq_card hli', Fintype.card_coe]

/-- The bipartite edge set in `W ⊕ W` formed by all pairs `(a, b) ∈ E` with `a + b = z`. -/
private def repMatching {W : Type*} [Add W] [DecidableEq W]
    (E : Finset (W × W)) (z : W) : Finset (Sym2 (W ⊕ W)) :=
  (E.filter (fun p => p.1 + p.2 = z)).image (fun p => s(Sum.inl p.1, Sum.inr p.2))

private lemma isSym2Matching_repMatching {W : Type*} [AddCommGroup W] [DecidableEq W]
    (E : Finset (W × W)) (z : W) : IsSym2Matching (repMatching E z) := by
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v ⟨hv₁, hv₂⟩ => ?_⟩
  · rcases Finset.mem_image.mp he with ⟨⟨a, b⟩, _, rfl⟩
    simp
  · rcases Finset.mem_image.mp he₁ with ⟨⟨a₁, b₁⟩, h₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨⟨a₂, b₂⟩, h₂, rfl⟩
    simp only [Finset.mem_filter, Sym2.mem_iff] at h₁ h₂ hv₁ hv₂
    rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h <;> cases h
    · exact hne (congrArg (s(Sum.inl a₁, Sum.inr ·)) (add_left_cancel (h₁.2.trans h₂.2.symm)))
    · exact hne (congrArg (s(Sum.inl ·, Sum.inr b₁)) (add_right_cancel (h₁.2.trans h₂.2.symm)))

private lemma repMatching_subset_disjSum {W : Type*} [Add W] [DecidableEq W]
    (A B : Finset W) (E : Finset (W × W)) (hE : E ⊆ A ×ˢ B) (z : W) :
    ∀ e ∈ repMatching E z, ∀ v ∈ e, v ∈ A.disjSum B := by
  rintro e he v hv
  rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
  have hpAB := Finset.mem_product.mp (hE (Finset.mem_filter.mp hp).1)
  rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp [hpAB.1, hpAB.2]

private lemma card_repMatching {W : Type*} [Add W] [DecidableEq W]
    (E : Finset (W × W)) (z : W) :
    (repMatching E z).card = (E.filter (fun p => p.1 + p.2 = z)).card :=
  Finset.card_image_of_injective _ fun ⟨_, _⟩ ⟨_, _⟩ h => by
    simp only [Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h
    exact Prod.ext h.1 h.2

private lemma repMatching_cut_eval {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]
    (E : Finset (W × W)) (z : W) (ψ : W →ₗ[ZMod 2] ZMod 2)
    (u v : W ⊕ W) (huv : s(u, v) ∈ repMatching E z) :
    Sum.elim ψ ψ u + Sum.elim ψ ψ v = ψ z := by
  rcases Finset.mem_image.mp huv with ⟨⟨a, b⟩, hab, heq⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [← (Finset.mem_filter.mp hab).2, map_add, add_comm]

/-- `𝔽₂`-span dimension bound: if `A, B, C` are finite subsets of an `𝔽₂`-vector space `W`,
`E ⊆ A ×ˢ B`, and every `z ∈ C` has at least `m > 0` representations `a + b = z` in `E`, then
`finrank (ZMod 2) (span (ZMod 2) C) ≤ ((|A| + |B|) / (2 * m)) * log₂ (|A| + |B|)`. -/
theorem finrank_span_le_of_bipartite_representations {W : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] [DecidableEq W]
    (A B C : Finset W) (E : Finset (W × W)) (m : ℕ)
    (hm : 0 < m)
    (hE : E ⊆ A ×ˢ B)
    (hrep : ∀ z ∈ C, m ≤ (E.filter (fun p => p.1 + p.2 = z)).card) :
    (Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (C : Set W)) : ℝ) ≤
      (((A.card : ℝ) + (B.card : ℝ)) / (2 * (m : ℝ))) *
        Real.logb 2 ((A.card : ℝ) + (B.card : ℝ)) := by
  obtain ⟨B₀, hB₀C, hli, hrank⟩ := exists_finset_basis_of_span C
  obtain ⟨ψ, hψ⟩ := exists_dual_functionals_of_linearIndependent B₀ hli
  have hbound := gkst_matching_cut_finset (A.disjSum B) (fun i : B₀ => repMatching E i.val)
    (fun j : B₀ => Sum.elim (ψ j) (ψ j)) (fun i => isSym2Matching_repMatching E i.val)
    (fun i => repMatching_subset_disjSum A B E hE i.val)
    (fun i j u v huv => (repMatching_cut_eval E i.val (ψ j) u v huv).trans (hψ i j))
  have hlower : (B₀.card : ℝ) * (m : ℝ) ≤ ∑ i : B₀, ((repMatching E i.val).card : ℝ) := by
    rw [show (B₀.card : ℝ) * (m : ℝ) = ∑ _i : B₀, (m : ℝ) by simp]
    exact Finset.sum_le_sum fun i _ => by
      rw [card_repMatching]
      exact Nat.cast_le.mpr (hrep i.val (hB₀C i.property))
  rw [Finset.card_disjSum, Nat.cast_add] at hbound
  rw [hrank, show (((A.card : ℝ) + (B.card : ℝ)) / (2 * (m : ℝ))) *
      Real.logb 2 ((A.card : ℝ) + (B.card : ℝ)) =
      ((1 / 2 : ℝ) * ((A.card : ℝ) + (B.card : ℝ)) *
        Real.logb 2 ((A.card : ℝ) + (B.card : ℝ))) / (m : ℝ) by ring,
    le_div_iff₀ (Nat.cast_pos.mpr hm)]
  exact hlower.trans hbound

end Cslib.Combinatorics.Additive
