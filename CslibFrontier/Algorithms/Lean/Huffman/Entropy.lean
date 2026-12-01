/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import CslibFrontier.Probability.Entropy
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import Mathlib.Tactic.Ring

/-!
# Shannon Entropy Bounds for Optimal Binary Huffman Codes

This module connects the optimal binary prefix-free code tree constructed by
`Cslib.Algorithms.Lean.Huffman.huffman` to the library's base-2 Shannon entropy
`Cslib.Probability.PMF.entropy` ([Shannon1948]; [Huffman1952]; [CoverThomas2006], Theorems 5.3.1,
5.4.1, and 5.8.1, specialized to binary alphabet `Bool`, $D = 2$).

Using the exact binary Kraft identity for full binary code trees, the Kraft–Gibbs source coding
lower bound (`Cslib.Probability.Coding.entropy_le_expected_length_of_isPrefixFree`), and comparing
against Shannon codeword lengths `⌈Cslib.Probability.PMF.surprisal p a⌉₊` via the binary Kraft
converse and Huffman optimality, it shows that for any finite full-support distribution `p : PMF α`,
the canonical codewords assigned by `T.encodeSym` satisfy the exact Kraft identity and have
expected codeword length `T.weightedPathLength (fun a => (p a).toReal)` in
`[PMF.entropy p, PMF.entropy p + 1)`.

## Main results

* `Cslib.Algorithms.Lean.Huffman.codeTree_leafDepths_kraft_eq_one`: every full binary
  `CodeTree` satisfies the exact binary Kraft identity `∑_{(a, d)} 2^{-d} = 1` ([Kraft1949];
  [CoverThomas2006], Section 5.2), including the one-leaf tree `CodeTree.leaf a` with depth `0`
  (empty codeword `[]`).
* `Cslib.Algorithms.Lean.Huffman.huffman_expected_length_bounds`: for any finite full-support
  distribution `p : PMF α`, `huffman` on `(Finset.univ : Finset α).toList` returns a tree `T` whose
  encoder `T.encodeSym` assigns binary codewords `code : α → List Bool` satisfying the exact binary
  Kraft identity and
  `PMF.entropy p ≤ T.weightedPathLength (fun a => (p a).toReal) < PMF.entropy p + 1`
  ([Shannon1948]; [Huffman1952]; [CoverThomas2006], Theorems 5.3.1, 5.4.1, and 5.8.1).

## References

* [Shannon1948] Claude E. Shannon, *A Mathematical Theory of Communication*, 1948.
* [Kraft1949] Leon G. Kraft, *A Device for Quantizing, Grouping, and Coding Amplitude-Modulated
  Pulses*, M.S. thesis, MIT, 1949.
* [Huffman1952] David A. Huffman, *A Method for the Construction of Minimum-Redundancy Codes*, 1952.
* [CoverThomas2006] Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory* (2nd ed.),
  Section 5.2 and Theorems 5.3.1, 5.4.1, and 5.8.1, 2006.
-/

public section

noncomputable section

namespace Cslib.Algorithms.Lean.Huffman

open Finset Cslib.Probability
open scoped BigOperators

/-- Every full binary `CodeTree α` satisfies the exact binary Kraft identity
`∑_{(a, d) ∈ T.leafDepths} 2^{-d} = 1` ([Kraft1949]; [CoverThomas2006], Section 5.2).
This includes the one-leaf tree `CodeTree.leaf a`, whose unique leaf has depth `0` (empty codeword
`[]`) and contributes `2^0 = 1`. -/
theorem codeTree_leafDepths_kraft_eq_one {α : Type*} (T : CodeTree α) :
    (T.leafDepths.map fun p => (2 : ℝ) ^ (-(p.2 : ℝ))).sum = 1 := by
  induction T with
  | leaf a => simp [CodeTree.leafDepths]
  | branch l r ihl ihr =>
    have hshift (L : List (α × ℕ)) :
        (L.map fun p => (2 : ℝ) ^ (-((p.2 + 1 : ℕ) : ℝ))).sum =
          (1 / 2 : ℝ) * (L.map fun p => (2 : ℝ) ^ (-(p.2 : ℝ))).sum := by
      induction L with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, ih, mul_add]
        congr 1
        rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_neg_one]
        ring
    simp only [CodeTree.leafDepths, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, hshift, ihl, ihr]
    ring

/-- **Shannon Entropy Bounds for Optimal Binary Huffman Codes** ([Shannon1948]; [Huffman1952];
[CoverThomas2006], Theorems 5.3.1, 5.4.1, and 5.8.1, specialized to binary alphabet `Bool`,
$D = 2$): for any finite full-support probability distribution `p : PMF α` (`∀ a, a ∈ p.support`),
`Cslib.Algorithms.Lean.Huffman.huffman` on `(Finset.univ : Finset α).toList` with real masses
`fun a => (p a).toReal` returns a full binary code tree `T` whose canonical encoder `T.encodeSym`
assigns every symbol `a` a binary codeword `code a` such that:

1. the codeword lengths satisfy the exact binary Kraft identity `∑ a, 2^{-|code a|} = 1`;
2. `T.weightedPathLength (fun a => (p a).toReal)` equals `∑ a, (p a).toReal * |code a|`;
3. `PMF.entropy p ≤ T.weightedPathLength (fun a => (p a).toReal) < PMF.entropy p + 1`.

On a one-symbol alphabet (`Fintype.card α = 1`), `T` is a single leaf assigning the empty codeword
`[]` (length `0`, prefix-free in Mathlib, satisfying `0 = H(p) ≤ 0 < H(p) + 1`). -/
theorem huffman_expected_length_bounds {α : Type} [Fintype α] [DecidableEq α]
    (p : PMF α) (hsupp : ∀ a, a ∈ p.support) :
    ∃ (T : CodeTree α) (code : α → List Bool),
      huffman (fun a => (p a).toReal) (Finset.univ : Finset α).toList = some T ∧
      (∀ a, T.encodeSym a = some (code a)) ∧
      (∑ a : α, (2 : ℝ) ^ (-((code a).length : ℝ))) = 1 ∧
      T.weightedPathLength (fun a => (p a).toReal) =
        ∑ a : α, (p a).toReal * ((code a).length : ℝ) ∧
      PMF.entropy p ≤ T.weightedPathLength (fun a => (p a).toReal) ∧
      T.weightedPathLength (fun a => (p a).toReal) < PMF.entropy p + 1 := by
  set w : α → ℝ := fun a => (p a).toReal
  set syms : List α := (Finset.univ : Finset α).toList
  have hw_pos : ∀ a : α, 0 < w a := fun a =>
    ENNReal.toReal_pos ((_root_.PMF.mem_support_iff p a).mp (hsupp a)) (_root_.PMF.apply_ne_top p a)
  obtain ⟨a₀, _⟩ := p.support_nonempty
  have hne : syms ≠ [] := by
    intro h0
    have ha : a₀ ∈ syms := Finset.mem_toList.mpr (Finset.mem_univ a₀)
    rw [h0] at ha
    exact List.not_mem_nil ha
  have hnodup : syms.Nodup := Finset.nodup_toList _
  obtain ⟨T, hT, hbuild, hperm⟩ := huffman_spec (w := w) hne (fun a _ => ENNReal.toReal_nonneg)
  have hnodup_T : T.leaves.Nodup := hperm.nodup_iff.mpr hnodup
  let code : α → List Bool := fun a => (T.encodeSym a).getD []
  have hcode : ∀ a : α, T.encodeSym a = some (code a) := by
    intro a
    have ha : a ∈ T.leaves := hperm.symm.subset (Finset.mem_toList.mpr (Finset.mem_univ a))
    obtain ⟨c, hc⟩ := T.exists_encodeSym_of_mem_leaves ha
    simp [code, hc]
  have hmem_codewords : ∀ a : α, (a, code a) ∈ T.codewords :=
    fun a => CodeTree.mem_codewords_of_encodeSym (hcode a)
  have hcw_perm : T.codewords.Perm (syms.map fun a => (a, code a)) := by
    have hnd1 : T.codewords.Nodup := (CodeTree.map_fst_codewords T ▸ hnodup_T).of_map Prod.fst
    have hnd2 : (syms.map fun a => (a, code a)).Nodup := by
      refine (?_ : ((syms.map fun a => (a, code a)).map Prod.fst).Nodup).of_map Prod.fst
      simpa [List.map_map, Function.comp_def] using hnodup
    rw [List.perm_ext_iff_of_nodup hnd1 hnd2]
    intro ⟨a, c⟩
    rw [← CodeTree.encodeSym_eq_some_iff_mem_codewords hnodup_T, hcode a, Option.some.injEq,
      List.mem_map]
    constructor
    · rintro rfl
      exact ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩
    · rintro ⟨a', -, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rfl
  have hkraft : (∑ a : α, (2 : ℝ) ^ (-((code a).length : ℝ))) = 1 := by
    have hsum_list : (syms.map fun a => (2 : ℝ) ^ (-((code a).length : ℝ))).sum =
        ∑ a : α, (2 : ℝ) ^ (-((code a).length : ℝ)) := by
      simp [syms]
    rw [← hsum_list]
    have hmap := (hcw_perm.map fun q : α × List Bool => (2 : ℝ) ^ (-(q.2.length : ℝ))).sum_eq
    rw [List.map_map] at hmap
    have hld : (T.codewords.map fun q : α × List Bool => (2 : ℝ) ^ (-(q.2.length : ℝ))).sum =
        (T.leafDepths.map fun q : α × ℕ => (2 : ℝ) ^ (-(q.2 : ℝ))).sum := by
      rw [← CodeTree.map_length_codewords T, List.map_map]
      rfl
    exact hmap.symm.trans (hld.trans (codeTree_leafDepths_kraft_eq_one T))
  have hwpl : T.weightedPathLength w = ∑ a : α, w a * ((code a).length : ℝ) := by
    rw [CodeTree.weightedPathLength_eq_sum_codewords,
      (hcw_perm.map fun q : α × List Bool => q.2.length • w q.1).sum_eq, List.map_map]
    have hcongr :
        (syms.map ((fun q : α × List Bool => q.2.length • w q.1) ∘ fun a => (a, code a))) =
          syms.map fun a => w a * ((code a).length : ℝ) := by
      refine List.map_congr_left fun a _ => ?_
      simp [nsmul_eq_mul, mul_comm]
    rw [hcongr]
    simp [syms]
  have hlo : PMF.entropy p ≤ T.weightedPathLength w := by
    rw [hwpl]
    have hinj : Set.InjOn code p.support := fun a _ b _ hEq =>
      congrArg Prod.fst (List.inj_on_of_nodup_map T.nodup_map_snd_codewords
        (hmem_codewords a) (hmem_codewords b) hEq)
    have hpf : InformationTheory.IsPrefixFree (code '' p.support) :=
      T.isPrefixFree_codewordSet.anti (by
        rintro _ ⟨a, _, rfl⟩
        exact CodeTree.mem_codewordSet.mpr ⟨a, hmem_codewords a⟩)
    exact Cslib.Probability.Coding.entropy_le_expected_length_of_isPrefixFree p code hinj hpf
  let ℓ : α → ℕ := fun a => ⌈PMF.surprisal p a⌉₊
  have hkraft_SF : (∑ a ∈ (Finset.univ : Finset α), (1 / 2 : ℝ) ^ ℓ a) ≤ 1 := by
    calc (∑ a ∈ (Finset.univ : Finset α), (1 / 2 : ℝ) ^ ℓ a)
        ≤ ∑ a ∈ (Finset.univ : Finset α), w a := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h2 : (1 / 2 : ℝ) ^ ℓ a = (2 : ℝ) ^ (-(ℓ a : ℝ)) := by
            rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div, inv_pow]
          rw [h2]
          exact (PMF.surprisal_le_iff_mass_ge p a (hsupp a)).mp (Nat.le_ceil _)
      _ = 1 := PMF.sum_toReal p
  obtain ⟨sfCode, hinj_sf, hpf_sf, hlen_sf⟩ :=
    (exists_isPrefixFree_iff_kraft_le_one (Finset.univ : Finset α) ℓ).mpr hkraft_SF
  have hopt := hbuild.weightedPathLength_le_of_isPrefixFree hne hnodup
    (fun a _ => ENNReal.toReal_nonneg)
    (by simpa [syms] using hinj_sf) (by simpa [syms] using hpf_sf)
  have hSF_lt : (syms.map fun a => (sfCode a).length • w a).sum < PMF.entropy p + 1 := by
    have hsum_list : (syms.map fun a => (sfCode a).length • w a).sum =
        ∑ a : α, w a * (ℓ a : ℝ) := by
      have h1 : (syms.map fun a => (sfCode a).length • w a) =
          syms.map fun a => w a * (ℓ a : ℝ) := by
        refine List.map_congr_left fun a _ => ?_
        rw [hlen_sf a (Finset.mem_univ a), nsmul_eq_mul, mul_comm]
      rw [h1]
      simp [syms]
    rw [hsum_list, PMF.entropy_eq_sum_surprisal, ← PMF.sum_toReal p, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum_of_nonempty ⟨a₀, Finset.mem_univ a₀⟩ fun a _ => ?_
    have hceil : (ℓ a : ℝ) < PMF.surprisal p a + 1 :=
      Nat.ceil_lt_add_one (PMF.surprisal_nonneg p a)
    simpa only [mul_add, mul_one] using mul_lt_mul_of_pos_left hceil (hw_pos a)
  exact ⟨T, code, hT, hcode, hkraft, hwpl, hlo, hopt.trans_lt hSF_lt⟩

end Cslib.Algorithms.Lean.Huffman
