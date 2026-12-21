/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.And
public import CslibFrontier.Computability.QueryComplexity.MonotoneBlockSensitivity
public import CslibFrontier.Computability.QueryComplexity.Sparsity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.QueryComplexity.FMBSFromSparsity
import CslibFrontier.Computability.QueryComplexity.ShortDifferenceSmoothness
import CslibFrontier.Foundations.Data.BitString.List.PrefixFree
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Foundations.Data.Nat.Clog
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog

/-!
# Dimension-free AND-decision tree depth from sparsity

This module formalizes Sections 1 and 4 of Sam McGuire's paper [McGuire2026]:

* **Theorem 2** (`AndDecisionTree.complexity_le_of_fmbs_sparsity`): for every Boolean function
  `f : BooleanFunction n`,
  `DT_∧(f) ≤ 300 · FMBS(f)² · (log₂(spar(f) + 2))³` (dimension-free: `O(b² log³(s + 2))`).
* **Theorem 1** (`AndDecisionTree.complexity_le_log_pow_seven_sparsity`, resolving
  [KnopLovettMcGuireYuan2021b, Conjecture 6.1]): combining Theorem 2 with Theorem 3
  (`FMBS(f) ≤ 8 ⌊log₂ spar(f)⌋² + 4`, `FMBSFromSparsity`) yields for any finite domain `ι` and
  `f : (ι → Bool) → Bool`:
  `DT_∧(f) ≤ 43200 · (log₂(spar(f) + 2))⁷` (and in natural-number `Nat.log` form,
  `DT_∧(f) ≤ 5529600 · (⌊log₂ spar(f)⌋ + 1)⁷`), with no dependence on `|ι|`.
* **Quasipolynomial monomial `ℓ₁`-norm bound** ([McGuire2026], Section 1): combining Theorem 1 with
  `‖f‖₁ ≤ 3 ^ DT_∧(f)` (`AndDecisionTree.monomialL1Norm_le_three_pow_complexity`) gives
  `‖f‖₁ ≤ 3 ^ (5529600 · (⌊log₂ spar(f)⌋ + 1)⁷)` and
  `‖f‖₁ ≤ 3 ^ (43200 · (log₂(spar(f) + 2))⁷)`.

## Proof overview

At each state `(Y, ℱ)` — a set `Y` of coordinates known to be `1` and a family `ℱ` of blocks known
not to be all-`1` — let `liveMonomials f Y ℱ` be the monomials `S ∈ 𝓜(f_Y)` such that no `F ∈ ℱ`
lies in `Y ∪ S`. If no monomials remain live, Claim 1 (`apply_indicator_eq_const_add_sum_induced`)
fixes `f(x) = f(1_Y)`. Otherwise, repeated applications of the popular difference lemma
(`QueryComplexity.exists_popular_diff`, [McGuire2026], Lemma 2) build a nonempty list of blocks
`B₁, …, B_N` (`Y_j = Y ∪ B₁ ∪ ⋯ ∪ B_j`) until no live monomials remain at `Y_N`. Each `B_j` arises
as `K_j \ Y_{j-1}` for pairwise distinct `K_j ∈ 𝒟_t(𝓜(f))`, bounding `N ≤ s (s + 1)^t`. The
tree queries `Y_N`; on `1` it outputs `f(1_{Y_N})`, and on `0` it binary-searches (`≤ ⌈log₂ N⌉`
queries) for the first failing block `B_j` and transitions to `(Y_{j-1}, insert B_j ℱ)`, reducing
the live-monomial count by a `(1 - 1 / (2b))` factor.

## Main results

* `Cslib.AndDecisionTree.complexity_le_of_fmbs_sparsity`: [McGuire2026], Theorem 2.
* `Cslib.AndDecisionTree.complexity_le_log_pow_seven_sparsity`: [McGuire2026], Theorem 1
  (real `log₂` form, for arbitrary finite domains).
* `Cslib.AndDecisionTree.complexity_le_natLog_pow_seven_sparsity`: [McGuire2026], Theorem 1
  (`Nat.log` form, for arbitrary finite domains).
* `Cslib.AndDecisionTree.monomialL1Norm_le_three_pow_natLog_pow_seven_sparsity`,
  `Cslib.AndDecisionTree.monomialL1Norm_le_three_rpow_log_pow_seven_sparsity`:
  quasipolynomial monomial `ℓ₁`-norm bounds ([McGuire2026], Section 1).
* `Cslib.AndDecisionTree.fractionalMonotoneBlockSensitivity_le_andDecisionTree_sq`:
  converse quadratic bound `FMBS(f) ≤ 32 · DT_∧(f)² + 4`.

## References

* [S. McGuire, *Dimension-free log-rank and lifting for AND-functions*][McGuire2026]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Log-rank and lifting for
  AND-functions*][KnopLovettMcGuireYuan2021b]
-/

public section

namespace Cslib.AndDecisionTree

open BitString Finset QueryComplexity

section BinarySearch

variable {n : ℕ}

/-- Union of a list of blocks. -/
private def listUnion : List (Block n) → Block n
  | [] => ∅
  | B :: Bs => B ∪ listUnion Bs

private theorem listUnion_append (L R : List (Block n)) :
    listUnion (L ++ R) = listUnion L ∪ listUnion R := by
  induction L <;> simp [listUnion, Finset.union_assoc, *]

private theorem andOn_eq_true_iff_subset_supportEquiv (S : Block n) (x : BitString n) :
    andOn S x = true ↔ S ⊆ supportEquiv x := by
  simp [andOn_eq_true_iff, Finset.subset_iff]

/-- Binary-search AND-decision tree locating the first block in `Bs` not contained in `x`, given
that `acc ⊆ supp(x)` and `¬ (acc ∪ listUnion Bs) ⊆ supp(x)` ([McGuire2026], Section 4). -/
private def binarySearchPrefix (acc : Block n) (Bs : List (Block n))
    (onFail : Block n → Block n → AndDecisionTree (Fin n) Bool) :
    AndDecisionTree (Fin n) Bool :=
  match Bs with
  | [] => .leaf false
  | [B] => onFail acc B
  | B₁ :: B₂ :: rest =>
    let Bs' := B₁ :: B₂ :: rest
    let L := Bs'.take (Bs'.length / 2)
    let R := Bs'.drop (Bs'.length / 2)
    .node (acc ∪ listUnion L)
      (binarySearchPrefix acc L onFail)
      (binarySearchPrefix (acc ∪ listUnion L) R onFail)
termination_by Bs.length
decreasing_by all_goals grind

private theorem depth_binarySearchPrefix_le (D : ℕ)
    (onFail : Block n → Block n → AndDecisionTree (Fin n) Bool)
    (Bs : List (Block n)) (acc : Block n) (hne : Bs ≠ [])
    (hD : ∀ (j : ℕ) (hj : j < Bs.length),
      (onFail (acc ∪ listUnion (Bs.take j)) Bs[j]).depth ≤ D) :
    (binarySearchPrefix acc Bs onFail).depth ≤ Nat.clog 2 Bs.length + D := by
  fun_induction binarySearchPrefix acc Bs onFail with
  | case1 => exact (hne rfl).elim
  | case2 acc B => simpa [listUnion] using hD 0 (by simp)
  | case3 acc B₁ B₂ rest Bs' L R ihL ihR =>
    simp only [depth_node]
    have hL := ihL (List.ne_nil_of_length_pos (by grind)) fun j hj => by
      simpa [L, List.take_take, Nat.min_eq_left (by grind : j ≤ Bs'.length / 2)] using
        hD j (by grind)
    have hR := ihR (List.ne_nil_of_length_pos (by grind)) fun j hj => by
      simpa [L, R, Finset.union_assoc, ← listUnion_append, ← List.take_add] using
        hD (Bs'.length / 2 + j) (by grind)
    have hcL : Nat.clog 2 L.length + 1 ≤ Nat.clog 2 (B₁ :: B₂ :: rest).length :=
      Nat.clog_add_one_le_of_le_div Nat.one_lt_two (by simp) (by grind)
    have hcR : Nat.clog 2 R.length + 1 ≤ Nat.clog 2 (B₁ :: B₂ :: rest).length :=
      Nat.clog_add_one_le_of_le_div Nat.one_lt_two (by simp) (by grind)
    omega

private theorem eval_binarySearchPrefix (val : Bool) (x : BitString n)
    (onFail : Block n → Block n → AndDecisionTree (Fin n) Bool)
    (Bs : List (Block n)) (acc : Block n) (hne : Bs ≠ [])
    (hacc : acc ⊆ supportEquiv x) (hnot : ¬ acc ∪ listUnion Bs ⊆ supportEquiv x)
    (heval : ∀ (j : ℕ) (hj : j < Bs.length),
      acc ∪ listUnion (Bs.take j) ⊆ supportEquiv x →
      ¬ Bs[j] ⊆ supportEquiv x →
      (onFail (acc ∪ listUnion (Bs.take j)) Bs[j]).eval x = val) :
    (binarySearchPrefix acc Bs onFail).eval x = val := by
  fun_induction binarySearchPrefix acc Bs onFail with
  | case1 => exact (hne rfl).elim
  | case2 acc B =>
    simpa [listUnion] using heval 0 (by simp) (by simpa [listUnion] using hacc) fun hB =>
      hnot (by simpa [listUnion] using Finset.union_subset hacc hB)
  | case3 acc B₁ B₂ rest Bs' L R ihL ihR =>
    simp only [eval_node]
    split_ifs with hq
    · refine ihR (List.ne_nil_of_length_pos (by grind))
        ((andOn_eq_true_iff_subset_supportEquiv _ _).mp hq)
        (by simpa [L, R, Finset.union_assoc, ← listUnion_append] using hnot) fun j hj hp hf => ?_
      have hunion : acc ∪ listUnion L ∪ listUnion (R.take j) =
          acc ∪ listUnion (Bs'.take (Bs'.length / 2 + j)) := by
        rw [Finset.union_assoc, ← listUnion_append, ← List.take_add]
      simpa [hunion, R] using
        heval (Bs'.length / 2 + j) (by grind) (hunion ▸ hp) (by simpa [R] using hf)
    · refine ihL (List.ne_nil_of_length_pos (by grind)) hacc
        (by rwa [← andOn_eq_true_iff_subset_supportEquiv]) fun j hj hp hf => ?_
      have htake : L.take j = Bs'.take j := by
        rw [List.take_take, Nat.min_eq_left (by grind)]
      simpa [htake, L] using heval j (by grind) (htake ▸ hp) (by simpa [L] using hf)

end BinarySearch

section RoundConstruction

variable {n : ℕ}

/-- Monomials of `restrictOnes Y f` not yet ruled out by any failed block `F ∈ ℱ`
([McGuire2026], Section 4). -/
private noncomputable def liveMonomials (f : BooleanFunction n) (Y : Block n)
    (ℱ : Finset (Block n)) : Finset (Block n) :=
  (nonemptyMonomialSupport fun x => bitVal ℝ (restrictOnes Y f x)).filter
    fun S => ∀ F ∈ ℱ, ¬ F ⊆ Y ∪ S

private theorem liveMonomials_empty_empty (f : BooleanFunction n) :
    liveMonomials f ∅ ∅ = nonemptyMonomialSupport fun x => bitVal ℝ (f x) := by
  simp [liveMonomials, restrictOnes_empty]

private theorem restrictOnes_eq_of_subset_supportEquiv (f : BooleanFunction n) {Y : Block n}
    {x : BitString n} (hY : Y ⊆ supportEquiv x) : restrictOnes Y f x = f x :=
  congrArg f <| funext fun i => by grind [mem_supportEquiv]

/-- Claim 1 termination ([McGuire2026], Section 4): if no monomials remain live at `(Y, ℱ)`, then
every input `x` consistent with `(Y, ℱ)` has `f x = f (1_Y)`. -/
private theorem eval_of_liveMonomials_eq_empty (f : BooleanFunction n) {Y : Block n}
    {ℱ : Finset (Block n)} {x : BitString n} (hY : Y ⊆ supportEquiv x)
    (hℱ : ∀ F ∈ ℱ, ¬ F ⊆ supportEquiv x) (hempty : liveMonomials f Y ℱ = ∅) :
    f x = f fun i => decide (i ∈ Y) := by
  have hind : inducedFamily (nonemptyMonomialSupport fun z => bitVal ℝ (restrictOnes Y f z))
      (supportEquiv x) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun S hS => by
      obtain ⟨hSsupp, hSsub⟩ := mem_inducedFamily.mp hS
      exact Finset.notMem_empty S <| hempty ▸ Finset.mem_filter.mpr
        ⟨hSsupp, fun F hF hFsub => hℱ F hF (hFsub.trans (Finset.union_subset hY hSsub))⟩
  have h1 := apply_indicator_eq_const_add_sum_induced
    (fun z => bitVal ℝ (restrictOnes Y f z)) (supportEquiv x)
  rw [hind, Finset.sum_empty, add_zero, show (fun i => decide (i ∈ supportEquiv x)) = x from
    supportEquiv.left_inv x, restrictOnes_eq_of_subset_supportEquiv f hY] at h1
  cases hf1 : f x <;> cases hf2 : f (fun i => decide (i ∈ Y)) <;> simp_all [restrictOnes, bitVal]

/-- Increasing `Y` does not increase the number of live monomials ([McGuire2026], Section 4). -/
private theorem card_liveMonomials_mono_Y (f : BooleanFunction n) {Y Y' : Block n}
    (hYY' : Y ⊆ Y') (ℱ : Finset (Block n)) :
    #(liveMonomials f Y' ℱ) ≤ #(liveMonomials f Y ℱ) := by
  refine (Finset.card_le_card (t := (liveMonomials f Y ℱ).image (· \ Y')) fun T hT => ?_).trans
    Finset.card_image_le
  obtain ⟨hTsupp, hTℱ⟩ := Finset.mem_filter.mp hT
  have hcomp : (fun z => bitVal ℝ (restrictOnes Y' f z)) =
      restrictOnes Y' (fun z => bitVal ℝ (restrictOnes Y f z)) :=
    funext fun z => congrArg (bitVal ℝ) (congrArg f (funext fun i => by grind))
  obtain ⟨S, hSsupp, rfl⟩ := Finset.mem_image.mp
    (nonemptyMonomialSupport_restrictOnes_subset_image Y' _ (hcomp ▸ hTsupp))
  exact Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSsupp, fun F hF hFsub =>
    hTℱ F hF (by simpa [Finset.union_sdiff_self_eq_union] using
      hFsub.trans (Finset.union_subset_union_left hYY'))⟩, rfl⟩

/-- One step inside a round ([McGuire2026], Section 4): if `liveMonomials f Y ℱ` is nonempty,
Lemma 2 produces a nonempty block `B` disjoint from `Y`, witnessed as `B = K \ Y` for some
`K ∈ 𝒟_t(𝓜(f))`, that kills at least a `1 / (2b)` fraction of live monomials. -/
private theorem exists_round_step (f : BooleanFunction n) (Y : Block n) (ℱ : Finset (Block n))
    (hL : (liveMonomials f Y ℱ).Nonempty) :
    let b := fractionalMonotoneBlockSensitivity f
    let t := Nat.ceil (24 * b * Real.log (16 * (sparsity f : ℝ)))
    ∃ (B K : Block n),
      B.Nonempty ∧
      Disjoint B Y ∧
      K ∈ diffFamilyLe t (nonemptyMonomialSupport fun x => bitVal ℝ (f x)) ∧
      B = K \ Y ∧
      (#(liveMonomials f Y (insert B ℱ)) : ℝ) ≤ (1 - (2 * b)⁻¹) * (#(liveMonomials f Y ℱ) : ℝ) := by
  classical
  intro b t
  set fY := restrictOnes Y f
  set L := liveMonomials f Y ℱ
  have hs'_pos : 0 < sparsity fY := Finset.card_pos.mpr (hL.mono (Finset.filter_subset _ _))
  have hb'_ge : 1 ≤ fractionalMonotoneBlockSensitivity fY :=
    one_le_fractionalMonotoneBlockSensitivity_of_nonconst <| by
      simpa [not_forall] using (sparsity_eq_zero_iff fY).not.mp hs'_pos.ne'
  have hb'_le : fractionalMonotoneBlockSensitivity fY ≤ b :=
    fractionalMonotoneBlockSensitivity_restrictOnes_le Y f
  have hs'_le : sparsity fY ≤ sparsity f :=
    monomialSparsity_restrictOnes_le Y fun x => bitVal ℝ (f x)
  have ht'_le : Nat.ceil (24 * fractionalMonotoneBlockSensitivity fY *
      Real.log (16 * (sparsity fY : ℝ))) ≤ t := by
    dsimp only [t]
    gcongr
    · exact Real.log_nonneg (by cast_linarith)
    · linarith
  obtain ⟨B, hBdiff', hBprob⟩ := exists_popular_diff (μ := Probability.PMF.uniformOfFinset L hL)
    fun S hS => (Finset.mem_filter.mp
      ((Probability.PMF.mem_support_uniformOfFinset_iff hL S).mp hS)).1
  have hBdiff := diffFamilyLe_mono ht'_le _ hBdiff'
  have hBdisj : Disjoint B Y := by
    obtain ⟨_, -, hBi⟩ := mem_diffFamilyLe_iff.mp hBdiff
    obtain ⟨-, T₀, _, hT₀, -, rfl⟩ := mem_diffFamily_iff.mp hBi
    exact (disjoint_of_mem_nonemptyMonomialSupport_restrictOnes (Z := Y)
      (g := fun x => bitVal ℝ (f x)) hT₀).mono_left Finset.sdiff_subset
  obtain ⟨K, hKmem, hBK⟩ := exists_mem_diffFamilyLe_sdiff_eq
    (nonemptyMonomialSupport_restrictOnes_subset_image Y fun x => bitVal ℝ (f x)) hBdiff
  have hhit_ge : (2 * b)⁻¹ * (#L : ℝ) ≤ #(L.filter fun S => B ⊆ S) := by
    have hinv : (2 * b)⁻¹ ≤ (2 * fractionalMonotoneBlockSensitivity fY)⁻¹ := by gcongr
    have hprob := Probability.PMF.toOuterMeasure_uniformOfFinset_toReal L hL {S : Block n | B ⊆ S}
    exact (le_div_iff₀ (by exact_mod_cast hL.card_pos)).mp
      (hinv.trans (hBprob.trans_eq (by simpa only [Set.mem_ofPred_eq] using hprob)))
  have hle_filt : #(liveMonomials f Y (insert B ℱ)) ≤ #(L.filter fun S => ¬ B ⊆ S) :=
    Finset.card_le_card fun S hS => by
      simp only [liveMonomials, L, Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp] at hS ⊢
      exact ⟨⟨hS.1, hS.2.2⟩, fun hBS => hS.2.1 (hBS.trans Finset.subset_union_right)⟩
  have hcompl := Finset.card_filter_add_card_filter_not (s := L) (fun S => B ⊆ S)
  exact ⟨B, K, nonempty_of_mem_diffFamilyLe hBdiff, hBdisj, hKmem, hBK, by cast_linarith⟩

/-- Full round block-list construction ([McGuire2026], Section 4): builds `Bs = [B₁, …, B_N]` with
distinct witnesses `Ks ⊆ 𝒟_t(𝓜(f))` (so `N ≤ s (s + 1)^t`) until no live monomials remain at
`Y ∪ listUnion Bs`, and every prefix failure shrinks the live count by `(1 - 1 / (2b))`. -/
private theorem exists_round_blocks (f : BooleanFunction n) (ℱ : Finset (Block n))
    (hb1 : 1 ≤ fractionalMonotoneBlockSensitivity f) :
    let b := fractionalMonotoneBlockSensitivity f
    let t := Nat.ceil (24 * b * Real.log (16 * (sparsity f : ℝ)))
    ∀ (Y : Block n), (liveMonomials f Y ℱ).Nonempty →
      ∃ (Bs : List (Block n)) (Ks : Finset (Block n)),
        Bs ≠ [] ∧
        Bs.length = #Ks ∧
        Ks ⊆ diffFamilyLe t (nonemptyMonomialSupport fun x => bitVal ℝ (f x)) ∧
        (∀ K ∈ Ks, ¬ K ⊆ Y) ∧
        liveMonomials f (Y ∪ listUnion Bs) ℱ = ∅ ∧
        ∀ (j : ℕ) (hj : j < Bs.length),
          (#(liveMonomials f (Y ∪ listUnion (Bs.take j)) (insert Bs[j] ℱ)) : ℝ) ≤
            (1 - (2 * b)⁻¹) * (#(liveMonomials f Y ℱ) : ℝ) := by
  intro b t Y
  induction hrem : n - #Y using Nat.strong_induction_on generalizing Y with
  | _ rem ih =>
    intro hL
    obtain ⟨B, K, hBne, hBdisj, hKmem, hBK, hdrop_r⟩ := exists_round_step f Y ℱ hL
    have hK_not_sub : ¬ K ⊆ Y := fun h =>
      hBne.ne_empty (hBK ▸ Finset.sdiff_eq_empty_iff_subset.mpr h)
    set Y' := Y ∪ B
    by_cases hL' : (liveMonomials f Y' ℱ).Nonempty
    · have hcard_lt : #Y < #Y' := by
        rw [Finset.card_union_of_disjoint hBdisj.symm]
        exact Nat.lt_add_of_pos_right hBne.card_pos
      have hcard_le : #Y' ≤ n := by simpa using Finset.card_le_univ Y'
      obtain ⟨Bs', Ks', _, hlen', hKs'_sub, hKs'_not, hempty', hdrop'⟩ :=
        ih (n - #Y') (by omega) Y' rfl hL'
      have hKnotin : K ∉ Ks' := fun h => hKs'_not K h (by simp [Y', hBK])
      refine ⟨B :: Bs', insert K Ks', List.cons_ne_nil _ _,
        by simp [hlen', Finset.card_insert_of_notMem hKnotin],
        Finset.insert_subset hKmem hKs'_sub,
        fun K' hK' => (Finset.mem_insert.mp hK').elim (· ▸ hK_not_sub)
          fun hK' h => hKs'_not K' hK' (h.trans Finset.subset_union_left),
        by simpa [listUnion, Y', Finset.union_assoc] using hempty', ?_⟩
      rintro (_ | j') hj
      · simpa [listUnion] using hdrop_r
      · simpa [listUnion, Y', Finset.union_assoc] using
          (hdrop' j' (Nat.succ_lt_succ_iff.mp hj)).trans <|
            mul_le_mul_of_nonneg_left
              (by exact_mod_cast card_liveMonomials_mono_Y f Finset.subset_union_left ℱ)
              (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith)))
    · refine ⟨[B], {K}, List.cons_ne_nil _ _, rfl, Finset.singleton_subset_iff.mpr hKmem,
        by simpa using hK_not_sub,
        by simpa [listUnion, Y'] using Finset.not_nonempty_iff_eq_empty.mp hL', ?_⟩
      intro j hj
      obtain rfl := Nat.lt_one_iff.mp hj
      simpa [listUnion] using hdrop_r

/-- Recursive AND-decision tree construction by strong induction on the live-monomial count
`L = #(liveMonomials f Y ℱ)` ([McGuire2026], Section 4). -/
private theorem exists_andTree_of_liveMonomials (f : BooleanFunction n) (hnc : ∃ x y, f x ≠ f y) :
    let b := fractionalMonotoneBlockSensitivity f
    let s := sparsity f
    let t := Nat.ceil (24 * b * Real.log (16 * (s : ℝ)))
    let C := 1 + Nat.clog 2 (s * (s + 1) ^ t)
    ∀ (L : ℕ) (Y : Block n) (ℱ : Finset (Block n)),
      #(liveMonomials f Y ℱ) = L →
      ∃ tree : AndDecisionTree (Fin n) Bool,
        (∀ x : BitString n, Y ⊆ supportEquiv x → (∀ F ∈ ℱ, ¬ F ⊆ supportEquiv x) →
          tree.eval x = f x) ∧
        (tree.depth : ℝ) ≤ if L = 0 then 0 else (C : ℝ) * (1 + 2 * b * Real.log (L : ℝ)) := by
  classical
  intro b s t C L
  have hb1 : 1 ≤ b := one_le_fractionalMonotoneBlockSensitivity_of_nonconst hnc
  have h12b_pos : (0 : ℝ) < 1 - (2 * b)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro Y ℱ hL
    rcases Nat.eq_zero_or_pos L with rfl | hLpos
    · exact ⟨.leaf (f fun i => decide (i ∈ Y)), fun x hY hℱ =>
        (eval_of_liveMonomials_eq_empty f hY hℱ (Finset.card_eq_zero.mp hL)).symm, by simp⟩
    · obtain ⟨Bs, Ks, hBsne, hlen, hKs_sub, -, hempty, hdrop⟩ :=
        exists_round_blocks f ℱ hb1 Y (Finset.card_pos.mp (hL ▸ hLpos))
      have hLlog_nn : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hLpos)
      let D : ℕ := Nat.floor ((C : ℝ) * (2 * b * Real.log (L : ℝ)))
      let onFail (Y' B' : Block n) : AndDecisionTree (Fin n) Bool :=
        if h : #(liveMonomials f Y' (insert B' ℱ)) < L then
          Classical.choose (ih _ h Y' (insert B' ℱ) rfl)
        else .leaf false
      have hd_lt {j : ℕ} (hj : j < Bs.length) :
          #(liveMonomials f (Y ∪ listUnion (Bs.take j)) (insert Bs[j] ℱ)) < L := by
        have : (0 : ℝ) < (2 * b)⁻¹ * L := by positivity
        exact (Nat.cast_lt (α := ℝ)).mp (by linarith [hL ▸ hdrop j hj])
      have honFail_depth (j : ℕ) (hj : j < Bs.length) :
          (onFail (Y ∪ listUnion (Bs.take j)) Bs[j]).depth ≤ D := by
        set L' := #(liveMonomials f (Y ∪ listUnion (Bs.take j)) (insert Bs[j] ℱ))
        have hsub_le : ((onFail (Y ∪ listUnion (Bs.take j)) Bs[j]).depth : ℝ) ≤
            if L' = 0 then 0 else (C : ℝ) * (1 + 2 * b * Real.log (L' : ℝ)) := by
          simpa only [onFail, dite_eq_left (hd_lt hj)] using
            (Classical.choose_spec (ih L' (hd_lt hj) _ _ rfl)).2
        refine Nat.le_floor ?_
        split_ifs at hsub_le with hL'0
        · exact hsub_le.trans (by positivity)
        · have hL'pos : 0 < L' := Nat.pos_of_ne_zero hL'0
          have h1 := Real.log_le_log (by positivity) (hL ▸ hdrop j hj)
          rw [Real.log_mul h12b_pos.ne' (by positivity)] at h1
          have hmul : 1 + 2 * b * Real.log (L' : ℝ) ≤ 2 * b * Real.log (L : ℝ) := by
            nlinarith [Real.log_le_sub_one_of_pos h12b_pos,
              mul_inv_cancel₀ (by positivity : (2 : ℝ) * b ≠ 0)]
          exact hsub_le.trans (mul_le_mul_of_nonneg_left hmul (Nat.cast_nonneg C))
      refine ⟨.node (Y ∪ listUnion Bs) (binarySearchPrefix Y Bs onFail)
          (.leaf (f fun i => decide (i ∈ Y ∪ listUnion Bs))), ?_, ?_⟩
      · intro x hY hℱ
        simp only [eval_node]
        split_ifs with hq
        · exact (eval_of_liveMonomials_eq_empty f
            ((andOn_eq_true_iff_subset_supportEquiv _ _).mp hq) hℱ hempty).symm
        · refine eval_binarySearchPrefix (f x) x onFail Bs Y hBsne hY
            (by rwa [← andOn_eq_true_iff_subset_supportEquiv]) fun j hj hpre hfail => ?_
          simp only [onFail, dite_eq_left (hd_lt hj)]
          exact (Classical.choose_spec (ih _ (hd_lt hj) _ _ rfl)).1 x hpre fun F hF =>
            (Finset.mem_insert.mp hF).elim (· ▸ hfail) (hℱ F)
      · simp only [Nat.ne_of_gt hLpos, ↓reduceIte, depth_node, depth_leaf, Nat.max_zero]
        have := depth_binarySearchPrefix_le D onFail Bs Y hBsne honFail_depth
        have := Nat.clog_mono_right 2
          (hlen ▸ (Finset.card_le_card hKs_sub).trans (card_diffFamilyLe_le t _) :
            Bs.length ≤ s * (s + 1) ^ t)
        have hD_le : (D : ℝ) ≤ (C : ℝ) * (2 * b * Real.log (L : ℝ)) := Nat.floor_le (by positivity)
        have : (binarySearchPrefix Y Bs onFail).depth + 1 ≤ C + D := by omega
        cast_linarith

end RoundConstruction

section MainTheorems

/-- **McGuire Theorem 2** ([McGuire2026], Section 4): for every Boolean function
`f : BooleanFunction n`, its deterministic AND-decision tree complexity satisfies the
dimension-free bound
`DT_∧(f) ≤ 300 · FMBS(f)² · (log₂(spar(f) + 2))³`. -/
theorem complexity_le_of_fmbs_sparsity {n : ℕ} (f : BooleanFunction n) :
    (complexity f : ℝ) ≤
      300 * (fractionalMonotoneBlockSensitivity f) ^ 2 *
        (Real.logb 2 ((sparsity f : ℝ) + 2)) ^ 3 := by
  by_cases hconst : ∀ x y : BitString n, f x = f y
  · rw [complexity_eq_zero_of_const ⟨f (fun _ => false), fun x => hconst x _⟩, Nat.cast_zero]
    have : 0 ≤ Real.logb 2 ((sparsity f : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by cast_linarith)
    positivity
  · have hnc : ∃ x y, f x ≠ f y := by simpa [not_forall] using hconst
    set b := fractionalMonotoneBlockSensitivity f
    set s := sparsity f
    set t := Nat.ceil (24 * b * Real.log (16 * (s : ℝ)))
    set C := 1 + Nat.clog 2 (s * (s + 1) ^ t)
    set L := Real.logb 2 ((s : ℝ) + 2)
    have hb1 : 1 ≤ b := one_le_fractionalMonotoneBlockSensitivity_of_nonconst hnc
    have hs1 : 1 ≤ s := Nat.pos_of_ne_zero ((sparsity_eq_zero_iff f).not.mpr hconst)
    have hL1 : 1 ≤ L := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
      cast_linarith
    have hlog_s2 : Real.log ((s : ℝ) + 2) ≤ L :=
      (le_div_iff₀ (Real.log_pos one_lt_two)).mpr <|
        mul_le_of_le_one_right (Real.log_nonneg (by cast_linarith))
          (by linarith [Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))])
    have h16s : Real.log (16 * (s : ℝ)) ≤ 4 * L := by
      have hpow : 16 * (s : ℝ) ≤ ((s : ℝ) + 2) ^ (4 : ℕ) := by
        nlinarith [sq_nonneg ((s : ℝ) ^ 2 + 4 * s), sq_nonneg (s : ℝ)]
      have hlog := Real.log_le_log (by positivity) hpow
      simp only [Real.log_pow, Nat.cast_ofNat] at hlog
      linarith
    have ht_le : (t : ℝ) ≤ 97 * b * L := by
      nlinarith [Nat.ceil_lt_add_one (a := 24 * b * Real.log (16 * (s : ℝ)))
        (mul_nonneg (by positivity) (Real.log_nonneg (by cast_linarith)))]
    have hC_le : (C : ℝ) ≤ 100 * b * L ^ 2 := by
      have hM_le : ((s * (s + 1) ^ t : ℕ) : ℝ) ≤ ((s : ℝ) + 2) ^ (t + 1) := by
        push_cast
        rw [pow_succ']
        gcongr <;> linarith
      have hclog := clog_two_lt_logb_add_one_of_le
        (Nat.mul_pos hs1 (Nat.pow_pos (Nat.succ_pos s))) hM_le
      simp only [Real.logb_pow, Nat.cast_add, Nat.cast_one] at hclog
      nlinarith [show (C : ℝ) = 1 + (Nat.clog 2 (s * (s + 1) ^ t) : ℝ) by simp [C]]
    have hrounds : 1 + 2 * b * Real.log (s : ℝ) ≤ 3 * b * L := by
      nlinarith [Real.log_le_log (by positivity : (0 : ℝ) < s) (by linarith : (s : ℝ) ≤ s + 2)]
    obtain ⟨tree, htree_eval, htree_depth⟩ := exists_andTree_of_liveMonomials f hnc s ∅ ∅
      (congrArg Finset.card (liveMonomials_empty_empty f))
    have hdt : (complexity f : ℝ) ≤ tree.depth := by
      exact_mod_cast complexity_le_of_computes fun x =>
        htree_eval x (Finset.empty_subset _) (by simp)
    simp only [Nat.ne_of_gt hs1, ↓reduceIte] at htree_depth
    have hlog_s_nn : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by cast_linarith)
    calc (complexity f : ℝ)
        ≤ (C : ℝ) * (1 + 2 * b * Real.log (s : ℝ)) := hdt.trans htree_depth
      _ ≤ (100 * b * L ^ 2) * (3 * b * L) := by gcongr
      _ = 300 * b ^ 2 * L ^ 3 := by ring

/-- **McGuire Theorem 1 (real `log₂` form)** ([McGuire2026], Theorem 1, proving
[KnopLovettMcGuireYuan2021b, Conjecture 6.1]): for any finite domain `ι` and any Boolean function
`f : (ι → Bool) → Bool`,
`DT_∧(f) ≤ 43200 · (log₂(spar(f) + 2))⁷`, with no dependence on `|ι|`. -/
theorem complexity_le_log_pow_seven_sparsity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    (complexity f : ℝ) ≤
      43200 * (Real.logb 2 ((monomialSparsity (fun x => bitVal ℝ (f x)) : ℝ) + 2)) ^ 7 := by
  let e := Fintype.equivFin ι
  let fFin : BooleanFunction (Fintype.card ι) := fun y => f (y ∘ e)
  have hfeq : (fun x => fFin (x ∘ e.symm)) = f :=
    funext fun x => congrArg f (funext fun i => by simp)
  rw [← hfeq, complexity_comp_equiv e fFin,
    monomialSparsity_comp_equiv e (fun y => bitVal ℝ (fFin y))]
  set s := sparsity fFin
  set L := Real.logb 2 ((s : ℝ) + 2)
  have hL1 : 1 ≤ L := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    linarith [Nat.cast_nonneg (α := ℝ) s]
  have hnatlog_le : (Nat.log 2 s : ℝ) ≤ L := by
    rcases Nat.eq_zero_or_pos s with hs0 | hspos
    · simp [hs0, zero_le_one.trans hL1]
    · rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
      linarith [show (2 : ℝ) ^ Nat.log 2 s ≤ s by exact_mod_cast Nat.pow_log_le_self 2 hspos.ne']
  have hfmbs : fractionalMonotoneBlockSensitivity fFin ≤ 12 * L ^ 2 := by
    nlinarith [fractionalMonotoneBlockSensitivity_le_log_sq_sparsity fFin,
      Nat.cast_nonneg (α := ℝ) (Nat.log 2 s)]
  have hfmbs_nn := fractionalMonotoneBlockSensitivity_nonneg fFin
  calc (complexity fFin : ℝ)
      ≤ 300 * (fractionalMonotoneBlockSensitivity fFin) ^ 2 * L ^ 3 :=
        complexity_le_of_fmbs_sparsity fFin
    _ ≤ 300 * (12 * L ^ 2) ^ 2 * L ^ 3 := by gcongr
    _ = 43200 * L ^ 7 := by ring

/-- **McGuire Theorem 1 (`Nat.log` form)** ([McGuire2026], Theorem 1, proving
[KnopLovettMcGuireYuan2021b, Conjecture 6.1]): for any finite domain `ι` and any Boolean function
`f : (ι → Bool) → Bool`,
`DT_∧(f) ≤ 5529600 · (⌊log₂ spar(f)⌋ + 1)⁷`, with no dependence on `|ι|`. -/
theorem complexity_le_natLog_pow_seven_sparsity {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) :
    complexity f ≤
      5529600 * (Nat.log 2 (monomialSparsity fun x => bitVal ℝ (f x)) + 1) ^ 7 := by
  set s := monomialSparsity fun x => bitVal ℝ (f x)
  have hlog_le : Real.logb 2 ((s : ℝ) + 2) ≤ 2 * ((Nat.log 2 s + 1 : ℕ) : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
    have hpow : (s : ℝ) + 2 ≤ (2 : ℝ) ^ (2 * (Nat.log 2 s + 1)) := by
      exact_mod_cast (by nat_log : s + 2 ≤ 2 ^ (2 * (Nat.log 2 s + 1)))
    simpa [← Real.rpow_natCast] using hpow
  have hlog_nn : 0 ≤ Real.logb 2 ((s : ℝ) + 2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s])
  exact_mod_cast (calc (complexity f : ℝ)
      ≤ 43200 * (Real.logb 2 ((s : ℝ) + 2)) ^ 7 := complexity_le_log_pow_seven_sparsity f
    _ ≤ 43200 * (2 * ((Nat.log 2 s + 1 : ℕ) : ℝ)) ^ 7 := by gcongr
    _ = ((5529600 * (Nat.log 2 s + 1) ^ 7 : ℕ) : ℝ) := by
        push_cast
        ring)

/-- **Quasipolynomial monomial `ℓ₁`-norm bound (`Nat.log` form)** ([McGuire2026], Section 1):
every Boolean function `f : (ι → Bool) → Bool` has
`‖f‖₁ ≤ 3 ^ (5529600 · (⌊log₂ spar(f)⌋ + 1)⁷)`. -/
theorem monomialL1Norm_le_three_pow_natLog_pow_seven_sparsity {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → Bool) :
    monomialL1Norm (fun x => bitVal ℝ (f x)) ≤
      (3 : ℝ) ^ (5529600 * (Nat.log 2 (monomialSparsity fun x => bitVal ℝ (f x)) + 1) ^ 7) :=
  (monomialL1Norm_le_three_pow_complexity f).trans
    (pow_le_pow_right₀ (by norm_num) (complexity_le_natLog_pow_seven_sparsity f))

/-- **Quasipolynomial monomial `ℓ₁`-norm bound (real `log₂` form)** ([McGuire2026], Section 1):
every Boolean function `f : (ι → Bool) → Bool` has
`‖f‖₁ ≤ 3 ^ (43200 · (log₂(spar(f) + 2))⁷)`. -/
theorem monomialL1Norm_le_three_rpow_log_pow_seven_sparsity {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → Bool) :
    monomialL1Norm (fun x => bitVal ℝ (f x)) ≤
      (3 : ℝ) ^
        (43200 * (Real.logb 2 ((monomialSparsity (fun x => bitVal ℝ (f x)) : ℝ) + 2)) ^ 7) :=
  (monomialL1Norm_le_three_pow_complexity f).trans <|
    (Real.rpow_natCast 3 _).symm.trans_le <|
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (complexity_le_log_pow_seven_sparsity f)

/-- Converse quadratic bound relating `FMBS(f)` and `DT_∧(f)` (combining [McGuire2026], Theorem 3
with `spar(f) ≤ 3 ^ DT_∧(f) ≤ 2 ^ (2 · DT_∧(f))`):
`FMBS(f) ≤ 32 · DT_∧(f)² + 4`. -/
theorem fractionalMonotoneBlockSensitivity_le_andDecisionTree_sq {n : ℕ} (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤ 32 * (complexity f : ℝ) ^ 2 + 4 := by
  have hs_le : sparsity f ≤ 2 ^ (2 * complexity f) := by
    simpa [sparsity, pow_mul] using (monomialSparsity_le_three_pow_complexity f).trans
      (Nat.pow_le_pow_left (by decide : 3 ≤ 4) (complexity f))
  have hlog : (Nat.log 2 (sparsity f) : ℝ) ≤ 2 * (complexity f : ℝ) := by
    exact_mod_cast (Nat.log_mono_right hs_le).trans_eq (Nat.log_pow Nat.one_lt_two _)
  nlinarith [fractionalMonotoneBlockSensitivity_le_log_sq_sparsity f,
    Nat.cast_nonneg (α := ℝ) (Nat.log 2 (sparsity f))]

end MainTheorems

end Cslib.AndDecisionTree
