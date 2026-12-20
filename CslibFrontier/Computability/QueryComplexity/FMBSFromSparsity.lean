/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.QueryComplexity.MonotoneBlockSensitivity
public import CslibFrontier.Computability.QueryComplexity.Sparsity
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.QueryComplexity.NisanSzegedy
import CslibFrontier.Foundations.Data.BitString.Support.Equiv
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Split

/-!
# Upper bounds on fractional monotone block sensitivity from sparsity

This module formalizes Sam McGuire's `O(log² spar(f))` and `O(log² spar̃_{1/3}(f))` upper bounds
on fractional monotone block sensitivity ([McGuire2026], Section 5, Theorems 3 and 4), improving
the `O(log⁴ spar(f))` bound of [KnopLovettMcGuireYuan2021b] and answering Open Question 4 of
[ByramjiJhaKayalMittal2025].

## Proof overview

Let `Y` and `μ` witness `b = FMBS(f)`, so `μ` is `b⁻¹`-smooth with respect to coordinates and
supported on `𝒲(f, Y)`. Draw `m = ⌊b / 4⌋` independent blocks `B₁, …, B_m ~ μ`, and consider the
Boolean function `g(z) = f(Y ∪ ⋃_{zⱼ = 1} Bⱼ)` on `{0, 1}^m`, which has sensitivity at least `m`
at `0^m`. For any family `𝓢` of `s ≥ 1` subsets of `[n]`, each coverage predicate
`C_S(z) = 1[S ⊆ Y ∪ ⋃_{zⱼ = 1} Bⱼ]` has a greedy ordinary decision tree (`coverTree`) that queries
blocks containing the least uncovered element of `S`. Any proposed path of length `t` occurs with
probability at most `b⁻ᵗ`, so a union bound over all at most `(2m)ᵗ` paths and `s` sets yields a
deterministic choice of blocks `B₁, …, B_m ∈ supp(μ)` for which every `C_S` (`S ∈ 𝓢`) has
decision-tree depth at most `⌊log₂ s⌋` (`exists_coverTree_depth_le`).

Taking `𝓢 = 𝓜(f̃)` for an optimal `ε`-approximator `f̃` of `f` (`2ε < 1`) produces an
`ε`-approximator `g̃(z) = f̃(Y ∪ ⋃_{zⱼ = 1} Bⱼ)` of `g` of degree at most `⌊log₂ spar̃_ε(f)⌋`.
The approximate version of the Nisan–Szegedy bound ([McGuire2026], Section 5, pp. 8–9)
(`one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree`) gives
`(1 - 2ε) · FMBS(f) ≤ 8 ⌊log₂ spar̃_ε(f)⌋² + 4(1 - 2ε)`
(`one_sub_two_mul_mul_fractionalMonotoneBlockSensitivity_le_approxSparsity`). Setting `ε = 0`
yields Theorem 3 (`FMBS(f) ≤ 8 ⌊log₂ spar(f)⌋² + 4`) and setting `ε = 1 / 3` yields Theorem 4
(`FMBS(f) ≤ 24 ⌊log₂ spar̃_{1/3}(f)⌋² + 4`).

For exact sparsity, the iterated Kushilevitz function gives the lower bound
`FMBS(f) = Ω((log₂ spar(f)) ^ log₃ 6)` ([McGuire2026], Section 2.2, p. 4).
For approximate sparsity, `OR_n` shows that the exponent 2 in Theorem 4 is optimal.
Indeed, `FMBS(OR_n) = n` and `log₂ spar̃_{1/3}(OR_n) ≤ (⌊√(2n)⌋ + 1) log₂(n + 1)`.

## Main results

* `Cslib.QueryComplexity.one_sub_two_mul_mul_fractionalMonotoneBlockSensitivity_le_approxSparsity`:
  general `ε`-approximate sparsity bound for all `2ε < 1`.
* `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivity_le_log_sq_sparsity`: [McGuire2026],
  Theorem 3 (`FMBS(f) ≤ 8 ⌊log₂ spar(f)⌋² + 4`), answering [ByramjiJhaKayalMittal2025,
  Open Question 4].
* `Cslib.QueryComplexity.monotoneBlockSensitivity_le_log_sq_sparsity`: corollary for `MBS(f)`.
* `Cslib.QueryComplexity.fractionalMonotoneBlockSensitivity_le_log_sq_approxSparsity`:
  [McGuire2026], Theorem 4 (`FMBS(f) ≤ 24 ⌊log₂ spar̃_{1/3}(f)⌋² + 4`).
* `Cslib.QueryComplexity.monotoneBlockSensitivity_le_log_sq_approxSparsity`: corollary for `MBS(f)`.
* `Cslib.QueryComplexity.kushilevitzIter_log_sparsity_rpow_le_fmbs`: Kushilevitz lower bound
  `FMBS(kushilevitzIter t) ≥ (log₂ spar / 6) ^ log₃ 6` ([McGuire2026], Section 2.2).
* `Cslib.QueryComplexity.logb_approxSparsity_threshold_one_right_le`: `OR_n` sharpness bound for
  Theorem 4 ([McGuire2026], Section 2.2).

## References

* [S. McGuire, *Dimension-free log-rank and lifting for AND-functions*][McGuire2026]
* [N. Nisan, M. Szegedy, *On the degree of Boolean functions as real polynomials*][NisanSzegedy1994]
* [N. Nisan, A. Wigderson, *On rank vs. communication complexity*][NisanWigderson1995]
* [A. Knop, S. Lovett, S. McGuire, W. Yuan, *Log-rank and lifting for
  AND-functions*][KnopLovettMcGuireYuan2021b]
* [F. Byramji, V. Jha, C. Kayal, R. Mittal, *Relations between monotone complexity measures based
  on decision tree complexity*][ByramjiJhaKayalMittal2025]
* [A. Chattopadhyay, Y. Dahiya, S. Lovett, *Restriction trees for sparsity and
  applications*][ChattopadhyayDahiyaLovett2026]
-/

public section

open scoped NNReal

namespace Cslib.QueryComplexity

open BitString Finset

section GreedyCoverTree

variable {n m : ℕ}

/-- The greedy ordinary decision tree computing `z ↦ 1[S ⊆ U ∪ ⋃_{i ∈ avail, z i = true} B i]`
([McGuire2026], Section 5): at each step pick the least uncovered coordinate `v ∈ S \ U` and query
the first available block containing `v`. -/
private def coverTree (S : Finset (Fin n)) (B : Fin m → Block n)
    (U : Finset (Fin n)) (avail : Finset (Fin m)) : DecisionTree (Fin m) Bool :=
  if hSU : S ⊆ U then
    .leaf true
  else
    let hne : (S \ U).Nonempty := Finset.sdiff_nonempty.mpr hSU
    let v := (S \ U).min' hne
    let cands := avail.filter fun i => v ∈ B i
    if hc : cands.Nonempty then
      let i := cands.min' hc
      have hi : i ∈ avail := (Finset.mem_filter.mp (Finset.min'_mem cands hc)).1
      have _ : #(avail.erase i) < #avail := Finset.card_erase_lt_of_mem hi
      .node i (coverTree S B U (avail.erase i)) (coverTree S B (U ∪ B i) (avail.erase i))
    else
      .leaf false
termination_by #avail

/-- Correctness of `coverTree`: it evaluates to `true` iff `S` is covered by `U` together with the
available blocks selected by `z`. -/
private theorem eval_coverTree (S : Finset (Fin n)) (B : Fin m → Block n)
    (U : Finset (Fin n)) (avail : Finset (Fin m)) (z : BitString m) :
    (coverTree S B U avail).eval z =
      decide (S ⊆ U ∪ avail.biUnion fun i => if z i then B i else ∅) := by
  unfold coverTree
  split_ifs with hSU
  · simp [hSU.trans Finset.subset_union_left]
  · dsimp only
    split_ifs with hc
    · set i := (avail.filter fun i => (S \ U).min' (Finset.sdiff_nonempty.mpr hSU) ∈ B i).min' hc
      have hi : i ∈ avail := (Finset.mem_filter.mp (Finset.min'_mem _ hc)).1
      have hbi : avail.biUnion (fun j => if z j then B j else ∅) =
          (if z i then B i else ∅) ∪
            (avail.erase i).biUnion (fun j => if z j then B j else ∅) := by
        conv_lhs => rw [← Finset.insert_erase hi]
        rw [Finset.biUnion_insert]
      cases hzi : z i
      · simp [hzi, eval_coverTree S B U (avail.erase i) z, hbi]
      · simp [hzi, eval_coverTree S B (U ∪ B i) (avail.erase i) z, hbi, Finset.union_assoc]
    · simp only [DecisionTree.eval_leaf, Bool.false_eq, decide_eq_false_iff_not]
      intro hcov
      have hv := Finset.mem_sdiff.mp (Finset.min'_mem (S \ U) (Finset.sdiff_nonempty.mpr hSU))
      obtain ⟨i, hi_avail, hvi⟩ :=
        Finset.mem_biUnion.mp ((Finset.mem_union.mp (hcov hv.1)).resolve_left hv.2)
      split_ifs at hvi
      · exact hc ⟨i, Finset.mem_filter.mpr ⟨hi_avail, hvi⟩⟩
      · exact Finset.notMem_empty _ hvi
termination_by #avail
decreasing_by all_goals exact Finset.card_erase_lt_of_mem hi

/-- Event `E_t` of [McGuire2026], Section 5 for a proposed sequence of blocks `C : Fin t → Block n`
and query answers `a : Fin t → Bool`: at each step `j`, `S \ U_j` is nonempty and its least element
lies in `C j`. -/
private def PathWitness (S : Finset (Fin n)) :
    ∀ {t : ℕ}, Finset (Fin n) → (Fin t → Bool) → (Fin t → Block n) → Prop
  | 0, _, _, _ => True
  | _ + 1, U, a, C =>
    ∃ h : (S \ U).Nonempty,
      (S \ U).min' h ∈ C 0 ∧
      PathWitness S (if a 0 then U ∪ C 0 else U) (fun k => a k.succ) (fun k => C k.succ)

/-- If `coverTree S B U avail` has depth at least `t`, then some injection `idx : Fin t ↪ Fin m`
into `avail` and answer sequence `a : Fin t → Bool` satisfy `PathWitness`. -/
private theorem exists_pathWitness_of_le_depth (S : Finset (Fin n)) (B : Fin m → Block n) :
    ∀ (t : ℕ) (U : Finset (Fin n)) (avail : Finset (Fin m)),
      t ≤ (coverTree S B U avail).depth →
      ∃ (idx : Fin t ↪ Fin m) (a : Fin t → Bool),
        (∀ k, idx k ∈ avail) ∧ PathWitness S U a (fun k => B (idx k))
  | 0, _, _, _ =>
    ⟨⟨Fin.elim0, fun i => i.elim0⟩, Fin.elim0, fun i => i.elim0, trivial⟩
  | t + 1, U, avail, hdepth => by
    unfold coverTree at hdepth
    split_ifs at hdepth with hSU
    · simp at hdepth
    · dsimp only at hdepth
      split_ifs at hdepth with hc
      · set hne := Finset.sdiff_nonempty.mpr hSU
        set i := (avail.filter fun i => (S \ U).min' hne ∈ B i).min' hc
        obtain ⟨hi, hvi⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hc)
        obtain ⟨b, hb⟩ : ∃ b : Bool,
            t ≤ (coverTree S B (if b then U ∪ B i else U) (avail.erase i)).depth := by
          rw [DecisionTree.depth_node] at hdepth
          exact (le_max_iff.mp (Nat.le_of_succ_le_succ hdepth)).elim
            (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
        obtain ⟨idx', a', havail', hpw'⟩ :=
          exists_pathWitness_of_le_depth S B t _ (avail.erase i) hb
        refine ⟨⟨Fin.cons i idx', fun x y hxy => ?_⟩, Fin.cons b a',
          Fin.cases hi (fun k => Finset.mem_of_mem_erase (havail' k)), hne, hvi, hpw'⟩
        cases x using Fin.cases <;> cases y using Fin.cases
        · rfl
        · exact ((Finset.mem_erase.mp (havail' _)).1 (by simpa using hxy.symm)).elim
        · exact ((Finset.mem_erase.mp (havail' _)).1 (by simpa using hxy)).elim
        · exact congrArg Fin.succ (idx'.injective (by simpa using hxy))
      · simp at hdepth

/-- Probability bound for a fixed proposed path ([McGuire2026], Section 5): under `t` independent
draws from a `p`-smooth distribution `μ`, `Pr[PathWitness S U a C] ≤ p ^ t`. -/
private theorem prob_pathWitness_le (S : Finset (Fin n)) {p : ℝ} (hp : 0 ≤ p)
    {μ : PMF (Block n)} (hsmooth : IsCoordSmooth p μ) :
    ∀ (t : ℕ) (U : Finset (Fin n)) (a : Fin t → Bool),
      ((Probability.PMF.pi fun _ : Fin t => μ).toOuterMeasure
        {C | PathWitness S U a C}).toReal ≤ p ^ t
  | 0, _, _ => by
    rw [pow_zero]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top
      (Probability.PMF.toOuterMeasure_le_one _ _)).trans_eq ENNReal.toReal_one
  | t + 1, U, a => by
    classical
    by_cases hne : (S \ U).Nonempty
    · set v := (S \ U).min' hne
      rw [Probability.PMF.pi_fin_succ, Probability.PMF.toOuterMeasure_bind_toReal]
      calc ∑ C₀ : Block n, (μ C₀).toReal *
              (((Probability.PMF.pi fun _ : Fin t => μ).map (Fin.cons C₀)).toOuterMeasure
                {C | PathWitness S U a C}).toReal
          ≤ ∑ C₀ : Block n, (μ C₀).toReal * (if v ∈ C₀ then p ^ t else 0) := by
            gcongr with C₀
            rw [_root_.PMF.toOuterMeasure_map_apply]
            split_ifs with hv
            · refine (ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
                (MeasureTheory.measure_mono ?_)).trans
                (prob_pathWitness_le S hp hsmooth t (if a 0 then U ∪ C₀ else U) fun k => a k.succ)
              exact fun _ ⟨_, _, hpw⟩ => hpw
            · rw [show Fin.cons C₀ ⁻¹' {C | PathWitness S U a C} = ∅ from
                    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hv', _⟩ =>
                      hv (by simpa [v] using hv'),
                MeasureTheory.measure_empty, ENNReal.toReal_zero]
        _ = (μ.toOuterMeasure {C₀ : Block n | v ∈ C₀}).toReal * p ^ t := by
            rw [Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Finset.sum_mul]
            refine Finset.sum_congr rfl fun C₀ _ => ?_
            simp only [Set.mem_ofPred_eq]
            split_ifs <;> ring
        _ ≤ p * p ^ t := mul_le_mul_of_nonneg_right (hsmooth v) (by positivity)
        _ = p ^ (t + 1) := (pow_succ' p t).symm
    · rw [show {C : Fin (t + 1) → Block n | PathWitness S U a C} = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h, _, _⟩ => hne h,
        MeasureTheory.measure_empty, ENNReal.toReal_zero]
      positivity

/-- **Probabilistic decision-tree coverage lemma** ([McGuire2026], Section 5): given a `b⁻¹`-smooth
distribution `μ` on blocks (`b > 0`), `m ≤ b / 4`, and a nonempty family `𝓢` of `s` subsets of
`Fin n`, there exist `m` blocks `B : Fin m → Block n` in `supp(μ)` such that for every `S ∈ 𝓢`,
`z ↦ 1[S ⊆ Y ∪ ⋃_{z j = true} B j]` is computed by an ordinary decision tree of depth at most
`Nat.log 2 s`. -/
private theorem exists_coverTree_depth_le {b : ℝ} (hb : 0 < b) {m : ℕ}
    (hm : (m : ℝ) ≤ b / 4) (Y : Finset (Fin n)) {μ : PMF (Block n)}
    (hsmooth : IsCoordSmooth b⁻¹ μ) (𝓢 : Finset (Finset (Fin n))) :
    ∃ B : Fin m → Block n,
      (∀ j, B j ∈ μ.support) ∧
      ∀ S ∈ 𝓢, (coverTree S B Y Finset.univ).depth ≤ Nat.log 2 #𝓢 := by
  classical
  set t := Nat.log 2 #𝓢 + 1
  set π := Probability.PMF.pi fun _ : Fin m => μ
  have hsingle (S : Finset (Fin n)) :
      (π.toOuterMeasure {B | t ≤ (coverTree S B Y Finset.univ).depth}).toReal ≤
        ((2 : ℝ)⁻¹) ^ t := by
    let I := Finset.univ (α := (Fin t ↪ Fin m) × (Fin t → Bool))
    have hcard : (#I : ℝ) ≤ (2 * (m : ℝ)) ^ t := by
      have hle : #I ≤ (2 * m) ^ t := by
        rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, mul_pow, mul_comm (2 ^ t)]
        gcongr
        simpa [Fintype.card_fun, Fintype.card_fin] using
          Fintype.card_le_of_injective (DFunLike.coe : (Fin t ↪ Fin m) → _) DFunLike.coe_injective
      exact_mod_cast hle
    calc (π.toOuterMeasure {B | t ≤ (coverTree S B Y Finset.univ).depth}).toReal
        ≤ (#I : ℝ) * (b⁻¹) ^ t :=
          Probability.PMF.toOuterMeasure_toReal_le_card_mul π I
            (fun p => {B | PathWitness S Y p.2 (fun k => B (p.1 k))})
            (fun B hB =>
              let ⟨idx, a, _, hpw⟩ := exists_pathWitness_of_le_depth S B t Y Finset.univ hB
              ⟨(idx, a), Finset.mem_univ _, hpw⟩)
            fun p _ => by
              rw [show {B : Fin m → Block n | PathWitness S Y p.2 (fun k => B (p.1 k))} =
                    (fun B k => B (p.1 k)) ⁻¹' {C | PathWitness S Y p.2 C} from rfl,
                ← _root_.PMF.toOuterMeasure_map_apply,
                Probability.PMF.pi_map_comp_injective (fun _ => μ) p.1.injective]
              exact prob_pathWitness_le S (by positivity) hsmooth t Y p.2
      _ ≤ (2 * (m : ℝ)) ^ t * (b⁻¹) ^ t := by gcongr
      _ = (2 * (m : ℝ) * b⁻¹) ^ t := (mul_pow _ _ t).symm
      _ ≤ ((2 : ℝ)⁻¹) ^ t := by
          gcongr
          rw [mul_inv_le_iff₀ hb]
          linarith
  have hbad : (π.toOuterMeasure {B | ∃ S ∈ 𝓢, t ≤ (coverTree S B Y Finset.univ).depth}).toReal <
      1 :=
    calc _ ≤ (#𝓢 : ℝ) * ((2 : ℝ)⁻¹) ^ t :=
          Probability.PMF.toOuterMeasure_toReal_le_card_mul π 𝓢
            (fun S => {B | t ≤ (coverTree S B Y Finset.univ).depth}) (fun _ h => h)
            fun S _ => hsingle S
      _ = (#𝓢 : ℝ) / (2 : ℝ) ^ t := by rw [inv_pow, div_eq_mul_inv]
      _ < 1 := (div_lt_one (by positivity)).mpr <| by
          exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) #𝓢
  have hgood_pos :
      0 < (π.toOuterMeasure {B | ∃ S ∈ 𝓢, t ≤ (coverTree S B Y Finset.univ).depth}ᶜ).toReal := by
    linarith [Probability.PMF.toOuterMeasure_toReal_add_compl π
      {B | ∃ S ∈ 𝓢, t ≤ (coverTree S B Y Finset.univ).depth}]
  obtain ⟨B, hBgood, hBsupp⟩ := (Probability.PMF.toOuterMeasure_toReal_pos_iff π _).mp hgood_pos
  exact ⟨B, (Probability.PMF.mem_support_pi_iff _ B).mp hBsupp, fun S hS =>
    Nat.lt_succ_iff.mp (lt_of_not_ge fun hge => hBgood ⟨S, hS, hge⟩)⟩

end GreedyCoverTree

section MainBounds

variable {n : ℕ}

/-- **General `ε`-approximate sparsity bound on fractional monotone block sensitivity**
([McGuire2026], Section 5, Theorems 3 and 4): for any `0 ≤ ε < 1 / 2` and any Boolean function
`f : BooleanFunction n`,
`(1 - 2ε) · FMBS(f) ≤ 8 ⌊log₂ spar̃_ε(f)⌋² + 4(1 - 2ε)`. -/
theorem one_sub_two_mul_mul_fractionalMonotoneBlockSensitivity_le_approxSparsity
    {ε : ℝ≥0} (hε : 2 * (ε : ℝ) < 1) (f : BooleanFunction n) :
    (1 - 2 * (ε : ℝ)) * fractionalMonotoneBlockSensitivity f ≤
      8 * (Nat.log 2 (approxSparsity ε f) : ℝ) ^ 2 + 4 * (1 - 2 * (ε : ℝ)) := by
  have h12ε : 0 < 1 - 2 * (ε : ℝ) := by linarith
  by_cases hconst : ∀ x y : BitString n, f x = f y
  · rw [(fractionalMonotoneBlockSensitivity_eq_zero_iff f).mpr hconst, mul_zero]
    positivity
  · push Not at hconst
    set b := fractionalMonotoneBlockSensitivity f
    have hbpos : 0 < b := lt_of_lt_of_le one_pos
      (one_le_fractionalMonotoneBlockSensitivity_of_nonconst hconst)
    set m := Nat.floor (b / 4)
    have hmb : (m : ℝ) ≤ b / 4 := Nat.floor_le (by positivity)
    have hbm : b < 4 * ((m : ℝ) + 1) := by linarith [Nat.lt_floor_add_one (b / 4)]
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · simp only [hm0, Nat.cast_zero, zero_add, mul_one] at hbm
      nlinarith [sq_nonneg (Nat.log 2 (approxSparsity ε f) : ℝ)]
    · obtain ⟨Y, hYeq⟩ := exists_at_eq_fractionalMonotoneBlockSensitivity f
      obtain ⟨μ, hμsupp, hμsmooth⟩ := exists_isCoordSmooth_of_pos (lt_of_lt_of_eq hbpos hYeq.symm)
      rw [hYeq] at hμsmooth
      obtain ⟨g', hsg', happrox⟩ := exists_approxSparsity ε f
      obtain ⟨B, hBsupp, hBdepth⟩ := exists_coverTree_depth_le hbpos hmb (supportEquiv Y)
        hμsmooth (nonemptyMonomialSupport g')
      have hBsens (j : Fin m) : IsMonotoneSensitiveBlock f Y (B j) := hμsupp (B j) (hBsupp j)
      let Xset (z : BitString m) : Finset (Fin n) :=
        supportEquiv Y ∪ Finset.univ.biUnion fun j : Fin m => if z j then B j else ∅
      let X (z : BitString m) : BitString n := fun i => decide (i ∈ Xset z)
      let g : BooleanFunction m := fun z => f (X z)
      have hX0 : X (fun _ => false) = Y := by simp [X, Xset]
      have hXunit (j : Fin m) :
          X (Function.update (fun _ => false) j true) = flipBlock (B j) Y := by
        funext i
        rw [flipBlock_eq_or_of_forall_false (hBsens j).1]
        have hmem : i ∈ Xset (Function.update (fun _ => false) j true) ↔ Y i = true ∨ i ∈ B j := by
          simp only [Xset, Finset.mem_union, mem_supportEquiv, Finset.mem_biUnion,
            Finset.mem_univ, true_and]
          refine or_congr_right ⟨fun ⟨k, hk⟩ => ?_, fun hi => ⟨j, by simp [hi]⟩⟩
          by_cases hkj : k = j <;> simp_all
        simp [X, hmem]
      have hsens_m : m ≤ blockSensitivity g := by
        refine le_trans ?_ ((sensitivityAt_le_sensitivity g (fun _ => false)).trans
          (sensitivity_le_blockSensitivity g))
        simpa using card_le_sensitivityAt (f := g) (x := fun _ => false) (S := Finset.univ)
          fun j _ => by
            simpa [g, IsSensitiveCoord, IsSensitiveBlock, hXunit j, hX0] using (hBsens j).2
      have hdeg : (fun z => g' (X z)) ∈ lowDegree ℝ (Fin m) (Nat.log 2 (approxSparsity ε f)) := by
        have hexp : (fun z => g' (X z)) = (fun _ => g' (fun _ => false)) +
            ∑ S ∈ nonemptyMonomialSupport g', monomialCoeff g' S •
              fun z => bitVal ℝ ((coverTree S B (supportEquiv Y) Finset.univ).eval z) := by
          funext z
          simp only [X, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            apply_indicator_eq_const_add_sum_induced g' (Xset z), inducedFamily, Finset.sum_filter,
            eval_coverTree]
          congr 1
          refine Finset.sum_congr rfl fun S _ => ?_
          change (if S ⊆ Xset z then monomialCoeff g' S else 0) =
            monomialCoeff g' S * bitVal ℝ (decide (S ⊆ Xset z))
          by_cases hS : S ⊆ Xset z <;> simp [hS]
        rw [hexp]
        exact Submodule.add_mem _ (const_mem_lowDegree _ _) (Submodule.sum_mem _ fun S hS =>
          Submodule.smul_mem _ _ (lowDegree_mono
            (by simpa only [← hsg', monomialSparsity] using hBdepth S hS)
            (DecisionTree.comp_eval_mem_lowDegree _ _)))
      have hns := one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree (f := g) hdeg
        (fun z => happrox (X z))
      have hm_le : (m : ℝ) ≤ (blockSensitivity g : ℝ) := by exact_mod_cast hsens_m
      nlinarith

/-- **McGuire Theorem 3** ([McGuire2026], Theorem 3, answering [ByramjiJhaKayalMittal2025,
Open Question 4]): for every Boolean function `f : BooleanFunction n`,
`FMBS(f) ≤ 8 ⌊log₂ spar(f)⌋² + 4`. -/
theorem fractionalMonotoneBlockSensitivity_le_log_sq_sparsity (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤ 8 * (Nat.log 2 (sparsity f) : ℝ) ^ 2 + 4 := by
  simpa [approxSparsity_zero] using
    one_sub_two_mul_mul_fractionalMonotoneBlockSensitivity_le_approxSparsity
      (ε := 0) (by norm_num) f

/-- Corollary of [McGuire2026], Theorem 3 for monotone block sensitivity:
`MBS(f) ≤ 8 ⌊log₂ spar(f)⌋² + 4` (recovering the `O(log² spar(f))` bound of
[KnopLovettMcGuireYuan2021b]). -/
theorem monotoneBlockSensitivity_le_log_sq_sparsity (f : BooleanFunction n) :
    (monotoneBlockSensitivity f : ℝ) ≤ 8 * (Nat.log 2 (sparsity f) : ℝ) ^ 2 + 4 :=
  (monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity f).trans
    (fractionalMonotoneBlockSensitivity_le_log_sq_sparsity f)

/-- **McGuire Theorem 4** ([McGuire2026], Theorem 4): for every Boolean function
`f : BooleanFunction n`,
`FMBS(f) ≤ 24 ⌊log₂ spar̃_{1/3}(f)⌋² + 4`. -/
theorem fractionalMonotoneBlockSensitivity_le_log_sq_approxSparsity (f : BooleanFunction n) :
    fractionalMonotoneBlockSensitivity f ≤
      24 * (Nat.log 2 (approxSparsity (1 / 3) f) : ℝ) ^ 2 + 4 := by
  have h := one_sub_two_mul_mul_fractionalMonotoneBlockSensitivity_le_approxSparsity
    (ε := (1 / 3 : ℝ≥0)) (by norm_num) f
  norm_num at h
  linarith

/-- Corollary of [McGuire2026], Theorem 4 for monotone block sensitivity:
`MBS(f) ≤ 24 ⌊log₂ spar̃_{1/3}(f)⌋² + 4` (recovering the `O(log² spar̃_{1/3}(f))` bound of
[ChattopadhyayDahiyaLovett2026]). -/
theorem monotoneBlockSensitivity_le_log_sq_approxSparsity (f : BooleanFunction n) :
    (monotoneBlockSensitivity f : ℝ) ≤
      24 * (Nat.log 2 (approxSparsity (1 / 3) f) : ℝ) ^ 2 + 4 :=
  (monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity f).trans
    (fractionalMonotoneBlockSensitivity_le_log_sq_approxSparsity f)

/-! ### Lower bounds for the exponents ([McGuire2026], Section 2.2) -/

/-- **Kushilevitz lower bound on `FMBS` versus sparsity** ([McGuire2026], Section 2.2;
[NisanWigderson1995]; [ByramjiJhaKayalMittal2025]): the `t`-fold iterated Kushilevitz function
satisfies `(log₂(spar(kushilevitzIter t)) / 6) ^ (log₃ 6) ≤ FMBS(kushilevitzIter t)`. -/
theorem kushilevitzIter_log_sparsity_rpow_le_fmbs (t : ℕ) :
    (Real.logb 2 (sparsity (kushilevitzIter t) : ℝ) / 6) ^ Real.logb 3 6 ≤
      fractionalMonotoneBlockSensitivity (kushilevitzIter t) := by
  rw [fractionalMonotoneBlockSensitivity_kushilevitzIter]
  have hspar : sparsity (kushilevitzIter t) ≤ 2 ^ (6 * 3 ^ t) :=
    (sparsity_kushilevitzIter_le t).trans <|
      (Nat.pow_le_pow_left (by norm_num : 42 ≤ 2 ^ 6) _).trans_eq (pow_mul 2 6 (3 ^ t)).symm
  have hpos : 0 < sparsity (kushilevitzIter t) := Nat.pos_of_ne_zero fun h0 => by
    have hfmbs0 := (fractionalMonotoneBlockSensitivity_eq_zero_iff (kushilevitzIter t)).mpr
      ((sparsity_eq_zero_iff _).mp h0)
    rw [fractionalMonotoneBlockSensitivity_kushilevitzIter] at hfmbs0
    exact absurd hfmbs0 (by positivity)
  have hlog : Real.logb 2 (sparsity (kushilevitzIter t) : ℝ) / 6 ≤ (3 : ℝ) ^ t := by
    have hle : Real.logb 2 (sparsity (kushilevitzIter t) : ℝ) ≤ ((6 * 3 ^ t : ℕ) : ℝ) := by
      rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity), Real.rpow_natCast]
      exact_mod_cast hspar
    have hcast : ((6 * 3 ^ t : ℕ) : ℝ) = 6 * (3 : ℝ) ^ t := by norm_cast
    linarith
  calc (Real.logb 2 (sparsity (kushilevitzIter t) : ℝ) / 6) ^ Real.logb 3 6
      ≤ ((3 : ℝ) ^ t) ^ Real.logb 3 6 := Real.rpow_le_rpow
          (div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hpos)) (by norm_num))
          hlog (Real.logb_nonneg (by norm_num) (by norm_num))
    _ = ((6 ^ t : ℕ) : ℝ) :=
        (Real.pow_rpow_logb (by norm_num) (by norm_num) (by norm_num) t).trans (by norm_cast)

/-- **Sharpness of Theorem 4 on `OR_n`** ([McGuire2026], Section 2.2): for `n ≥ 1`,
`OR_n = threshold n 1` has `FMBS(OR_n) = n`
(`fractionalMonotoneBlockSensitivity_threshold_one_right`) while
`log₂(spar̃_{1/3}(OR_n)) ≤ (⌊√(2n)⌋ + 1) · log₂(n + 1)`. -/
theorem logb_approxSparsity_threshold_one_right_le (n : ℕ) (hn : 1 ≤ n) :
    Real.logb 2 (approxSparsity (1 / 3) (threshold n 1) : ℝ) ≤
      (Nat.sqrt (2 * n) + 1 : ℝ) * Real.logb 2 (n + 1 : ℝ) := by
  have hnc : ∃ x y, threshold n 1 x ≠ threshold n 1 y := by
    by_contra! hconst
    have h0 := (fractionalMonotoneBlockSensitivity_eq_zero_iff (threshold n 1)).mpr hconst
    rw [fractionalMonotoneBlockSensitivity_threshold_one_right] at h0
    exact absurd h0 (by positivity)
  have hpos : 0 < approxSparsity (1 / 3) (threshold n 1) :=
    one_le_approxSparsity_of_nonconst (ε := (1 / 3 : ℝ≥0)) (by norm_num) hnc
  calc Real.logb 2 (approxSparsity (1 / 3) (threshold n 1) : ℝ)
      ≤ Real.logb 2 ((n + 1 : ℝ) ^ (Nat.sqrt (2 * n) + 1)) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity)
          (by exact_mod_cast approxSparsity_threshold_one_right_le n)
    _ = (Nat.sqrt (2 * n) + 1 : ℝ) * Real.logb 2 (n + 1 : ℝ) := by
        rw [Real.logb_pow, Nat.cast_add, Nat.cast_one]

end MainBounds

end Cslib.QueryComplexity
