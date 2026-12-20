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
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Topology.UnitInterval
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Markov
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.StochasticDomination.SequentialUpper
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Short-difference smoothness and the popular difference lemma

This module formalizes Section 2.1 and Section 3 of Sam McGuire's paper [McGuire2026]:
*t*-differences, smoothness with respect to short differences, high-multiplicity sets, and the
four core lemmas linking short-difference smoothness to fractional monotone block sensitivity
(`FMBS`).

## Definitions and results

For a family `𝓜` of finite subsets of a ground set:

* `diffFamilyLe t 𝓜` is the paper's `𝒟_t(𝓜)`. Its members are nonempty differences
  `S₀ \ (S₁ ∪ ⋯ ∪ Sⱼ)` with `0 ≤ j ≤ t` and all `Sᵢ ∈ 𝓜`. The helper `diffFamily j 𝓜`
  fixes the number of subtractions at `j`. We prove `|𝒟_t(𝓜)| ≤ |𝓜| (|𝓜| + 1)^t`
  (`card_diffFamilyLe_le`).
* `IsDiffSmoothLe p t 𝓜 ν` gives the condition in Definition 1 of [McGuire2026], p. 3.
  For every `D ∈ 𝒟_t(𝓜)` we require `Pr_{S ~ ν}[D ⊆ S] ≤ p`.
* `highMultiplicitySet r A` is the multiplicity-threshold set
  `Z_r(A₁, …, A_m) = {σ : |{i : σ ∈ A_i}| ≥ r}`.
* **Lemma 3** (`prob_subset_highMultiplicitySet_le_binomial`) assumes a distribution `ν` on `𝓜`
  that is `p`-smooth with respect to `k`-differences, where `0 ≤ p ≤ 1`.
  For `t + m - 1 ≤ k` and `D ∈ 𝒟_t(𝓜)`, independent samples satisfy
  `Pr_{A ~ ν^m}[D ⊆ Z_r(A)] ≤ (ProbabilityTheory.binomial m p).real (Set.Ici r)`.
* **Lemma 4** (`exists_tuple_good_highMultiplicitySet`) takes a family `𝓜` of nonempty sets
  with `s = #𝓜`, `0 < p ≤ 1/2`, `k = ⌈12 p⁻¹ ln(16s)⌉`, and `r = ⌈3kp/2⌉`. If a distribution `ν`
  on `𝓜` (forcing `s ≥ 1`) is `p`-smooth with respect to `k`-differences, there exist
  `A₁, …, A_k ∈ supp(ν)` such that `Z = Z_r(A)` satisfies `𝓜[Z] = ∅`,
  `𝓜[Z ∪ A_i] = 𝓜[A_i]` for at least `7k/8` indices `i`, and every `σ ∉ Z` belongs to fewer than
  `3kp/2` sets `A_i`.
* **Lemma 1** (`exists_coordSmooth_of_isDiffSmoothLe`, `le_fmbs_of_isDiffSmoothLe`) applies to
  `0 < p ≤ 1/2` and any distribution on `𝓜(f)` (which forces `f` to be nonconstant) that is
  `p`-smooth with respect to `⌈12 p⁻¹ ln(16 spar(f))⌉`-differences, yielding an input
  `Z` and a `(12p)/7`-coordinate-smooth distribution on `𝒲(f, Z)`, certifying
  `7 / (12p) ≤ FMBS(f, Z) ≤ FMBS(f)`.
* **Lemma 2 (Popular difference lemma)** (`exists_popular_diff`): for any `f` with `b = FMBS(f)`,
  `s = spar(f)`, and `t = ⌈24 b ln(16 s)⌉`, every distribution `μ` supported on `𝓜(f)` has some
  `B ∈ 𝒟_t(𝓜(f))` with `Pr_{S ~ μ}[B ⊆ S] ≥ 1 / (2b)`.

## References

* [S. McGuire, *Dimension-free log-rank and lifting for AND-functions*][McGuire2026]
-/

public section

namespace Cslib.QueryComplexity

open BitString Finset

/-! ### `t`-differences and short-difference smoothness ([McGuire2026], Section 2.1) -/

section DiffFamily

variable {ι : Type*} [DecidableEq ι]

/-- Nonempty differences `S₀ \ (S₁ ∪ ⋯ ∪ S_t)` with exactly `t` subtractions.
Taking the union over all lengths up to `t` gives `diffFamilyLe t 𝓜`. -/
@[expose] def diffFamily : ℕ → Finset (Finset ι) → Finset (Finset ι)
  | 0, 𝓜 => 𝓜.filter Finset.Nonempty
  | t + 1, 𝓜 => ((diffFamily t 𝓜).biUnion fun D => 𝓜.image fun S => D \ S).filter Finset.Nonempty

/-- The family `𝒟_t(𝓜)` of [McGuire2026], Section 2.1, p. 3. At most `t` members of `𝓜`
are subtracted from a member of `𝓜`, including the case of zero subtractions. Empty
differences are excluded. -/
@[expose] def diffFamilyLe (t : ℕ) (𝓜 : Finset (Finset ι)) : Finset (Finset ι) :=
  (Finset.range (t + 1)).biUnion fun i => diffFamily i 𝓜

theorem nonempty_of_mem_diffFamily {t : ℕ} {𝓜 : Finset (Finset ι)} {D : Finset ι}
    (hD : D ∈ diffFamily t 𝓜) : D.Nonempty := by
  cases t <;> exact (Finset.mem_filter.mp hD).2

theorem mem_diffFamily_zero {𝓜 : Finset (Finset ι)} {D : Finset ι} :
    D ∈ diffFamily 0 𝓜 ↔ D ∈ 𝓜 ∧ D.Nonempty :=
  Finset.mem_filter

theorem sdiff_mem_diffFamily_succ {t : ℕ} {𝓜 : Finset (Finset ι)} {D S : Finset ι}
    (hD : D ∈ diffFamily t 𝓜) (hS : S ∈ 𝓜) (hne : (D \ S).Nonempty) :
    D \ S ∈ diffFamily (t + 1) 𝓜 :=
  Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨D, hD, Finset.mem_image.mpr ⟨S, hS, rfl⟩⟩, hne⟩

/-- A member of `diffFamily t 𝓜` is a nonempty difference `S₀ \ (S₁ ∪ ⋯ ∪ S_t)`
with `S₀, …, S_t ∈ 𝓜`. -/
theorem mem_diffFamily_iff {t : ℕ} {𝓜 : Finset (Finset ι)} {D : Finset ι} :
    D ∈ diffFamily t 𝓜 ↔
      D.Nonempty ∧ ∃ (S₀ : Finset ι) (S : Fin t → Finset ι),
        S₀ ∈ 𝓜 ∧ (∀ i, S i ∈ 𝓜) ∧ D = S₀ \ Finset.univ.biUnion S := by
  induction t generalizing D with
  | zero =>
    rw [mem_diffFamily_zero]
    exact ⟨fun ⟨hD, hne⟩ => ⟨hne, D, Fin.elim0, hD, fun i => i.elim0, by simp⟩,
      fun ⟨hne, _, _, hS₀, _, hD⟩ => ⟨by simpa [hD] using hS₀, hne⟩⟩
  | succ t ih =>
    have hsplit (S₀ : Finset ι) (S : Fin (t + 1) → Finset ι) :
        S₀ \ Finset.univ.biUnion S = (S₀ \ Finset.univ.biUnion (S ∘ Fin.succ)) \ S 0 := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Function.comp_apply, Fin.exists_fin_succ, not_or]
      tauto
    constructor
    · intro hD
      obtain ⟨hmem, hne⟩ := Finset.mem_filter.mp hD
      obtain ⟨D', hD', hImg⟩ := Finset.mem_biUnion.mp hmem
      obtain ⟨S_last, hS_last, rfl⟩ := Finset.mem_image.mp hImg
      obtain ⟨-, S₀, S', hS₀, hS', rfl⟩ := ih.mp hD'
      exact ⟨hne, S₀, Fin.cons S_last S', hS₀, Fin.cases hS_last hS',
        by simpa [Function.comp_def] using (hsplit S₀ (Fin.cons S_last S')).symm⟩
    · rintro ⟨hne, S₀, S, hS₀, hS, rfl⟩
      rw [hsplit] at hne ⊢
      exact sdiff_mem_diffFamily_succ
        (ih.mpr ⟨hne.mono Finset.sdiff_subset, S₀, S ∘ Fin.succ, hS₀, fun i => hS i.succ, rfl⟩)
        (hS 0) hne

theorem mem_diffFamilyLe_iff {t : ℕ} {𝓜 : Finset (Finset ι)} {D : Finset ι} :
    D ∈ diffFamilyLe t 𝓜 ↔ ∃ i ≤ t, D ∈ diffFamily i 𝓜 := by
  simp only [diffFamilyLe, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff]

theorem nonempty_of_mem_diffFamilyLe {t : ℕ} {𝓜 : Finset (Finset ι)} {D : Finset ι}
    (hD : D ∈ diffFamilyLe t 𝓜) : D.Nonempty := by
  obtain ⟨_, _, h⟩ := mem_diffFamilyLe_iff.mp hD
  exact nonempty_of_mem_diffFamily h

theorem subset_diffFamilyLe {i t : ℕ} (hit : i ≤ t) (𝓜 : Finset (Finset ι)) :
    diffFamily i 𝓜 ⊆ diffFamilyLe t 𝓜 := fun _ hD =>
  mem_diffFamilyLe_iff.mpr ⟨i, hit, hD⟩

theorem diffFamilyLe_mono {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (𝓜 : Finset (Finset ι)) :
    diffFamilyLe t₁ 𝓜 ⊆ diffFamilyLe t₂ 𝓜 := fun _ hD =>
  let ⟨i, hi, h⟩ := mem_diffFamilyLe_iff.mp hD
  mem_diffFamilyLe_iff.mpr ⟨i, hi.trans ht, h⟩

/-- Cardinality bound `|𝒟_t(𝓜)| ≤ |𝓜| (|𝓜| + 1)^t` ([McGuire2026], Section 4). -/
theorem card_diffFamilyLe_le (t : ℕ) (𝓜 : Finset (Finset ι)) :
    #(diffFamilyLe t 𝓜) ≤ #𝓜 * (#𝓜 + 1) ^ t := by
  induction t with
  | zero =>
    simpa [diffFamilyLe, diffFamily] using Finset.card_filter_le 𝓜 Finset.Nonempty
  | succ t ih =>
    have hstep : #(diffFamily (t + 1) 𝓜) ≤ #(diffFamilyLe t 𝓜) * #𝓜 :=
      calc #(diffFamily (t + 1) 𝓜)
          ≤ ∑ D ∈ diffFamily t 𝓜, #(𝓜.image fun S => D \ S) :=
            (Finset.card_filter_le _ _).trans Finset.card_biUnion_le
        _ ≤ ∑ _D ∈ diffFamily t 𝓜, #𝓜 := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ #(diffFamilyLe t 𝓜) * #𝓜 := by
            rw [Finset.sum_const, smul_eq_mul]
            gcongr
            exact subset_diffFamilyLe le_rfl 𝓜
    calc #(diffFamilyLe (t + 1) 𝓜)
        ≤ #(diffFamily (t + 1) 𝓜) + #(diffFamilyLe t 𝓜) := by
          rw [diffFamilyLe, Finset.range_add_one, Finset.biUnion_insert, ← diffFamilyLe]
          exact Finset.card_union_le _ _
      _ ≤ #(diffFamilyLe t 𝓜) * (#𝓜 + 1) := by linarith
      _ ≤ #𝓜 * (#𝓜 + 1) ^ (t + 1) := by
          rw [pow_succ, ← mul_assoc]
          gcongr

/-- Pulling a `t`-difference of a restricted family `𝓝 ⊆ {S \ Y : S ∈ 𝓜}` back to a
`t`-difference `K ∈ 𝒟_t(𝓜)` with `B = K \ Y` ([McGuire2026], Section 4). -/
theorem exists_mem_diffFamilyLe_sdiff_eq {t : ℕ} {𝓜 𝓝 : Finset (Finset ι)} {Y B : Finset ι}
    (hsub : 𝓝 ⊆ 𝓜.image (· \ Y)) (hB : B ∈ diffFamilyLe t 𝓝) :
    ∃ K ∈ diffFamilyLe t 𝓜, B = K \ Y := by
  obtain ⟨i, hi, hBi⟩ := mem_diffFamilyLe_iff.mp hB
  obtain ⟨hBne, T₀, T, hT₀, hT, rfl⟩ := mem_diffFamily_iff.mp hBi
  obtain ⟨S₀, hS₀, rfl⟩ := Finset.mem_image.mp (hsub hT₀)
  choose S hS hSeq using fun j => Finset.mem_image.mp (hsub (hT j))
  have heq : (S₀ \ Y) \ Finset.univ.biUnion T = (S₀ \ Finset.univ.biUnion S) \ Y := by
    ext x
    simp only [← hSeq, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
    grind
  exact ⟨S₀ \ Finset.univ.biUnion S, mem_diffFamilyLe_iff.mpr ⟨i, hi, mem_diffFamily_iff.mpr
    ⟨(heq ▸ hBne).mono Finset.sdiff_subset, S₀, S, hS₀, hS, rfl⟩⟩, heq⟩

/-- **Definition 1** ([McGuire2026], Section 2.1, p. 3). For a distribution `ν` on `𝓜`,
`p`-smoothness with respect to `t`-differences means `Pr_{S ~ ν}[D ⊆ S] ≤ p` for every
`D ∈ 𝒟_t(𝓜)`. The lemmas state support and parameter bounds separately. -/
@[expose] def IsDiffSmoothLe (p : ℝ) (t : ℕ) (𝓜 : Finset (Finset ι))
    (ν : PMF (Finset ι)) : Prop :=
  ∀ D ∈ diffFamilyLe t 𝓜, (ν.toOuterMeasure {S : Finset ι | D ⊆ S}).toReal ≤ p

/-- Multiplicity `|{i ∈ Fin m : σ ∈ A i}|` of coordinate `σ` in a tuple of sets `A` ([McGuire2026],
Section 3). -/
@[expose] def multiplicity {m : ℕ} (A : Fin m → Finset ι) (σ : ι) : ℕ :=
  #(Finset.univ.filter fun i : Fin m => σ ∈ A i)

/-- The high-multiplicity set `Z_r(A₁, …, A_m) = {σ : |{i : σ ∈ A_i}| ≥ r}` ([McGuire2026],
Section 3). -/
@[expose] def highMultiplicitySet [Fintype ι] {m : ℕ} (r : ℕ) (A : Fin m → Finset ι) : Finset ι :=
  Finset.univ.filter fun σ : ι => r ≤ multiplicity A σ

@[simp]
theorem mem_highMultiplicitySet [Fintype ι] {m : ℕ} {r : ℕ} {A : Fin m → Finset ι} {σ : ι} :
    σ ∈ highMultiplicitySet r A ↔ r ≤ multiplicity A σ := by
  simp [highMultiplicitySet]

end DiffFamily

/-! ### Binomial upper tail and Lemma 3 ([McGuire2026], Section 3) -/

section Lemma3

/-- Adaptive residual difference along a prefix `h : Fin j → Block n`: retain the residual set when
contained in the next block, and subtract the next block otherwise. -/
private def remD {n : ℕ} (D : Block n) : ∀ j : ℕ, (Fin j → Block n) → Block n
  | 0, _ => D
  | j + 1, h =>
    let prev := remD D j (Fin.init h)
    if prev ⊆ h (Fin.last j) then prev else prev \ h (Fin.last j)

/-- **McGuire Lemma 3** ([McGuire2026], Section 3, pp. 4–5). Suppose `ν` is supported on
`𝓜` and is `p`-smooth with respect to `k`-differences. For `t + m - 1 ≤ k` and any
`D ∈ 𝒟_t(𝓜)`, independent samples satisfy
`Pr_{A ~ ν^m}[D ⊆ Z_r(A)] ≤ (ProbabilityTheory.binomial m p).real (Set.Ici r)`.
Here `k` and `t` correspond to the paper's `t` and `d`, respectively. -/
theorem prob_subset_highMultiplicitySet_le_binomial {n k : ℕ} {p : unitInterval}
    {𝓜 : Finset (Block n)} {ν : PMF (Block n)}
    (hsupp : ∀ S ∈ ν.support, S ∈ 𝓜) (hsmooth : IsDiffSmoothLe (p : ℝ) k 𝓜 ν)
    {m t r : ℕ} (hbound : t + m - 1 ≤ k) {D : Block n} (hD : D ∈ diffFamilyLe t 𝓜) :
    ((Probability.PMF.pi fun _ : Fin m => ν).toOuterMeasure
      {A : Fin m → Block n | D ⊆ highMultiplicitySet r A}).toReal ≤
      (ProbabilityTheory.binomial m p).real (Set.Ici r) := by
  classical
  let step : ∀ j : ℕ, (Fin j → Block n) → PMF (Block n) := fun _ _ => ν
  let E : ∀ j : ℕ, (Fin j → Block n) → Set (Block n) := fun j h => {S | remD D j h ⊆ S}
  have hseq (j : ℕ) :
      Probability.PMF.seqProcess step j = Probability.PMF.pi fun _ : Fin j => ν := by
    ext A
    rw [Probability.PMF.seqProcess_apply, Probability.PMF.pi_apply]
  have hrem_mem (j : ℕ) : ∀ h : Fin j → Block n,
      (∀ l, h l ∈ 𝓜) → remD D j h ∈ diffFamilyLe (t + j) 𝓜 := by
    induction j with
    | zero => exact fun _ _ => by simpa [remD] using hD
    | succ j ih =>
      intro h hmem
      have hprev := ih (Fin.init h) fun l => hmem l.castSucc
      dsimp only [remD]
      split_ifs with hsub
      · exact diffFamilyLe_mono (by omega) 𝓜 hprev
      · obtain ⟨i, hi, hpi⟩ := mem_diffFamilyLe_iff.mp hprev
        exact subset_diffFamilyLe (by omega) 𝓜
          (sdiff_mem_diffFamily_succ hpi (hmem (Fin.last j)) (Finset.sdiff_nonempty.mpr hsub))
  have hrem_ne (j : ℕ) : ∀ h : Fin j → Block n, (remD D j h).Nonempty := by
    induction j with
    | zero => exact fun _ => nonempty_of_mem_diffFamilyLe hD
    | succ j ih =>
      intro h
      dsimp only [remD]
      split_ifs with hsub
      · exact ih (Fin.init h)
      · exact Finset.sdiff_nonempty.mpr hsub
  have hrem_anti {a b : ℕ} (hab : a ≤ b) : ∀ A : Fin b → Block n,
      remD D b A ⊆ remD D a (fun l => A ⟨l.val, lt_of_lt_of_le l.isLt hab⟩) := by
    induction hab with
    | refl => exact fun _ => Subset.rfl
    | step h ih =>
      refine fun A => Finset.Subset.trans ?_ (ih (Fin.init A))
      dsimp only [remD]
      split_ifs
      · exact Subset.rfl
      · exact Finset.sdiff_subset
  have hsub_ev : {A : Fin m → Block n | D ⊆ highMultiplicitySet r A} ⊆
      (Probability.PMF.seqCount E m) ⁻¹' Set.Ici r := fun A hA => by
    obtain ⟨σ, hσ⟩ := hrem_ne m A
    refine (mem_highMultiplicitySet.mp (hA (hrem_anti (Nat.zero_le m) A hσ))).trans ?_
    rw [multiplicity, Finset.card_filter, Probability.PMF.seqCount]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with hσA hhit <;> try omega
    have hσj := hrem_anti (Nat.succ_le_of_lt j.isLt) A hσ
    dsimp only [remD] at hσj
    split_ifs at hσj with hsub
    · exact (hhit hsub).elim
    · exact ((Finset.mem_sdiff.mp hσj).2 hσA).elim
  rw [← hseq m]
  refine (Probability.PMF.toOuterMeasure_toReal_mono _ hsub_ev).trans ?_
  rw [← _root_.PMF.toOuterMeasure_map_apply]
  refine Probability.PMF.seqCount_toReal_Ici_le_of_support step E m r p fun j hj h hh => ?_
  rw [hseq j, Probability.PMF.mem_support_pi_iff] at hh
  exact hsmooth _ (diffFamilyLe_mono (by omega) 𝓜 (hrem_mem j h fun l => hsupp (h l) (hh l)))

end Lemma3

/-! ### Lemma 4, Lemma 1, and Lemma 2 ([McGuire2026], Sections 2.1 & 3) -/

section Lemmas412

/-- Multiplicative Chernoff upper bound on `(ProbabilityTheory.binomial m p).real (Set.Ici r)` for
`m ≤ k` and `r ≥ 3 k p / 2`: `Pr[Bin(m, p) ≥ r] ≤ exp (-k p / 12)`. -/
private theorem binomial_Ici_le_exp {m k r : ℕ} (hmk : m ≤ k) (p : unitInterval)
    (hr : 3 * (k : ℝ) * (p : ℝ) / 2 ≤ (r : ℝ)) :
    (ProbabilityTheory.binomial m p).real (Set.Ici r) ≤
      Real.exp (-((k : ℝ) * (p : ℝ) / 12)) := by
  rw [← Probability.PMF.toMeasure_poissonBinomial_replicate, MeasureTheory.measureReal_def,
    PMF.toMeasure_apply_eq_toOuterMeasure_apply _ measurableSet_Ici,
    Probability.PMF.poissonBinomial_eq_map_pi, _root_.PMF.toOuterMeasure_map_apply]
  set ps := List.replicate m p
  let score : Fin ps.length → Bool → ℝ := fun _ b => if b then 1 else 0
  have hmean : ∑ i : Fin ps.length, ∑ b : Bool,
      (Probability.PMF.coin ps[i] b).toReal * score i b ≤ (k : ℝ) * (p : ℝ) := by
    have hcoord (i : Fin ps.length) :
        ∑ b : Bool, (Probability.PMF.coin ps[i] b).toReal * score i b = (p : ℝ) := by
      simp [score, Probability.PMF.coin_apply_toReal, ps]
    simp only [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ps, List.length_replicate]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmk) p.property.1
  refine (Probability.PMF.toOuterMeasure_toReal_mono _ fun ω hω => ?_).trans <|
    (Probability.PMF.pi_sum_ge_one_add_mul_of_le_one
      (fun i : Fin ps.length => Probability.PMF.coin ps[i]) score
      (fun _ b _ => by cases b <;> simp [score]) hmean (δ := 1 / 2) (by norm_num)
      (by norm_num)).trans_eq (congrArg Real.exp (by ring))
  have hω' : (r : ℝ) ≤ ∑ i : Fin ps.length, score i (ω i) := by
    simpa [score] using (Nat.cast_le (α := ℝ)).mpr hω
  change (1 + (1 / 2 : ℝ)) * ((k : ℝ) * (p : ℝ)) ≤ ∑ i, score i (ω i)
  linarith

/-- Per-coordinate bad-event bound in Lemma 4 ([McGuire2026], Section 3): for each index `i`,
`Pr[𝓜[Z_r(A) ∪ A_i] ≠ 𝓜[A_i]] ≤ |𝓜| · (ProbabilityTheory.binomial (k - 1) p).real (Set.Ici r)`. -/
private theorem prob_inducedFamily_union_ne_le {n k r : ℕ}
    {𝓜 : Finset (Block n)} (h𝓜pos : ∀ S ∈ 𝓜, S.Nonempty)
    {p : unitInterval} {ν : PMF (Block n)} (hsupp : ∀ S ∈ ν.support, S ∈ 𝓜)
    (hsmooth : IsDiffSmoothLe (p : ℝ) k 𝓜 ν) (i : Fin k) :
    ((Probability.PMF.pi fun _ : Fin k => ν).toOuterMeasure
      {A | inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠ inducedFamily 𝓜 (A i)}).toReal ≤
      (#𝓜 : ℝ) * (ProbabilityTheory.binomial (k - 1) p).real (Set.Ici r) := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  rw [Nat.succ_sub_one]
  have hmult (A : Fin (m + 1) → Block n) :
      highMultiplicitySet r (fun j => A (Equiv.swap 0 i j)) = highMultiplicitySet r A := by
    ext σ
    simp only [mem_highMultiplicitySet, multiplicity, Finset.card_filter]
    rw [Fintype.sum_equiv (Equiv.swap 0 i) _ (fun j => if σ ∈ A j then 1 else 0) fun _ => rfl]
  rw [show {A : Fin (m + 1) → Block n |
        inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠ inducedFamily 𝓜 (A i)} =
      (fun A j => A (Equiv.swap 0 i j)) ⁻¹'
        {B | inducedFamily 𝓜 (highMultiplicitySet r B ∪ B 0) ≠ inducedFamily 𝓜 (B 0)} by
      ext A
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hmult, Equiv.swap_apply_left],
    ← _root_.PMF.toOuterMeasure_map_apply, Probability.PMF.pi_map_comp_equiv ν (Equiv.swap 0 i),
    Probability.PMF.pi_fin_succ, Probability.PMF.toOuterMeasure_bind_toReal]
  refine (Finset.sum_le_sum fun A₀ _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, Probability.PMF.sum_toReal ν, one_mul])
  by_cases hA₀ : A₀ ∈ ν.support
  · rw [_root_.PMF.toOuterMeasure_map_apply]
    gcongr
    refine Probability.PMF.toOuterMeasure_toReal_le_card_mul (Probability.PMF.pi fun _ : Fin m => ν)
      𝓜 (fun S => {A' | ¬ S ⊆ A₀ ∧ S \ A₀ ⊆ highMultiplicitySet r A'}) (fun A' hA' => ?_)
      fun S hS => ?_
    · have hne : inducedFamily 𝓜 (highMultiplicitySet r (Fin.cons A₀ A') ∪ A₀) ≠
          inducedFamily 𝓜 A₀ := by
        simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Fin.cons_zero] using hA'
      obtain ⟨S, hS1, hS2⟩ := Finset.not_subset.mp fun h =>
        hne (Finset.Subset.antisymm h (inducedFamily_mono Finset.subset_union_right))
      obtain ⟨hS𝓜, hSsub⟩ := mem_inducedFamily.mp hS1
      refine ⟨S, hS𝓜, fun h => hS2 (mem_inducedFamily.mpr ⟨hS𝓜, h⟩), fun σ hσ => ?_⟩
      obtain ⟨hσS, hσA₀⟩ := Finset.mem_sdiff.mp hσ
      have hge := mem_highMultiplicitySet.mp ((Finset.mem_union.mp (hSsub hσS)).resolve_right hσA₀)
      rw [multiplicity, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero,
        ite_eq_right hσA₀, zero_add] at hge
      simpa only [mem_highMultiplicitySet, multiplicity, Finset.card_filter, Fin.cons_succ]
        using hge
    · by_cases hSA₀ : S ⊆ A₀
      · rw [show {A' : Fin m → Block n | ¬ S ⊆ A₀ ∧ S \ A₀ ⊆ highMultiplicitySet r A'} = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun _ h => h.1 hSA₀,
          MeasureTheory.measure_empty, ENNReal.toReal_zero]
        exact MeasureTheory.measureReal_nonneg
      · refine (Probability.PMF.toOuterMeasure_toReal_mono _ ?_).trans
          (prob_subset_highMultiplicitySet_le_binomial (p := p) hsupp hsmooth (t := 1) (by omega)
            (subset_diffFamilyLe le_rfl 𝓜 (sdiff_mem_diffFamily_succ
              (mem_diffFamily_zero.mpr ⟨hS, h𝓜pos S hS⟩) (hsupp A₀ hA₀)
              (Finset.sdiff_nonempty.mpr hSA₀))))
        exact fun _ h => h.2
  · simp [(ν.apply_eq_zero_iff A₀).mpr hA₀]

/-- **McGuire Lemma 4** ([McGuire2026], Section 3): for a family `𝓜` of nonempty blocks with
`s = #𝓜`, `0 < p ≤ 1/2`, `k = ⌈12 p⁻¹ ln(16s)⌉`, `r = ⌈3kp/2⌉`, and a distribution `ν` supported
on `𝓜` (forcing `s ≥ 1`) that is `p`-smooth with respect to `k`-differences, there exist
`A : Fin k → Block n` in `supp(ν)` whose high-multiplicity set `Z = Z_r(A)` satisfies:
1. `𝓜[Z] = ∅`,
2. `𝓜[Z ∪ A i] = 𝓜[A i]` for at least `7k / 8` indices `i : Fin k`,
3. `multiplicity A σ < 3kp / 2` for every `σ ∉ Z`. -/
theorem exists_tuple_good_highMultiplicitySet {n : ℕ} {𝓜 : Finset (Block n)}
    (h𝓜pos : ∀ S ∈ 𝓜, S.Nonempty)
    {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2) {ν : PMF (Block n)}
    (hsupp : ∀ S ∈ ν.support, S ∈ 𝓜)
    (hsmooth : IsDiffSmoothLe p (Nat.ceil (12 * p⁻¹ * Real.log (16 * (#𝓜 : ℝ)))) 𝓜 ν) :
    let k := Nat.ceil (12 * p⁻¹ * Real.log (16 * (#𝓜 : ℝ)))
    let r := Nat.ceil (3 * (k : ℝ) * p / 2)
    ∃ A : Fin k → Block n,
      (∀ i, A i ∈ ν.support) ∧
      inducedFamily 𝓜 (highMultiplicitySet r A) = ∅ ∧
      (7 * (k : ℝ) / 8) ≤
        (#(Finset.univ.filter fun i : Fin k =>
          inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) = inducedFamily 𝓜 (A i)) : ℝ) ∧
      ∀ σ ∉ highMultiplicitySet r A, (multiplicity A σ : ℝ) < 3 * (k : ℝ) * p / 2 := by
  classical
  intro k r
  have hsmooth' : IsDiffSmoothLe p k 𝓜 ν := hsmooth
  set s : ℕ := #𝓜
  have hs1 : 1 ≤ s := Finset.card_pos.mpr <|
    let ⟨S, hS⟩ := ν.support_nonempty
    ⟨S, hsupp S hS⟩
  have hlog : 0 < Real.log (16 * (s : ℝ)) := Real.log_pos (by cast_linarith)
  have hk_ge : 12 * p⁻¹ * Real.log (16 * (s : ℝ)) ≤ (k : ℝ) := Nat.le_ceil _
  have hkpos : (0 : ℝ) < (k : ℝ) :=
    (by positivity : 0 < 12 * p⁻¹ * Real.log (16 * (s : ℝ))).trans_le hk_ge
  let pI : unitInterval := ⟨p, hp0.le, hp_half.trans (by norm_num)⟩
  have hbt_le {m : ℕ} (hmk : m ≤ k) :
      (ProbabilityTheory.binomial m pI).real (Set.Ici r) ≤ (16 * (s : ℝ))⁻¹ :=
    (binomial_Ici_le_exp hmk pI (Nat.le_ceil _)).trans <| by
      have : 12 * Real.log (16 * (s : ℝ)) ≤ (k : ℝ) * p := by
        have := mul_le_mul_of_nonneg_right hk_ge hp0.le
        field_simp [hp0.ne'] at this
        linarith
      real_log [this]
  set π := Probability.PMF.pi fun _ : Fin k => ν
  have hcancel : (s : ℝ) * (16 * (s : ℝ))⁻¹ = 1 / 16 := by
    have : (0 : ℝ) < s := by positivity
    field_simp
  have hev1 : (π.toOuterMeasure {A | ∃ S ∈ 𝓜, S ⊆ highMultiplicitySet r A}).toReal ≤ 1 / 16 :=
    (Probability.PMF.toOuterMeasure_toReal_le_card_mul π 𝓜
      (fun S => {A | S ⊆ highMultiplicitySet r A}) (fun _ h => h) fun S hS =>
        (prob_subset_highMultiplicitySet_le_binomial (p := pI) hsupp hsmooth' (m := k) (t := 0)
          (r := r) (by omega)
          (subset_diffFamilyLe le_rfl 𝓜 (mem_diffFamily_zero.mpr ⟨hS, h𝓜pos S hS⟩))).trans
          (hbt_le le_rfl)).trans_eq hcancel
  have hev2_coord (i : Fin k) :
      (π.toOuterMeasure
        {A | inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠ inducedFamily 𝓜 (A i)}).toReal ≤
        1 / 16 :=
    ((prob_inducedFamily_union_ne_le (r := r) h𝓜pos (p := pI) hsupp hsmooth' i).trans
      (mul_le_mul_of_nonneg_left (hbt_le (by omega)) (by positivity))).trans_eq hcancel
  let score (A : Fin k → Block n) : ℝ :=
    (#(Finset.univ.filter fun i : Fin k =>
      inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠ inducedFamily 𝓜 (A i)) : ℝ) / (k : ℝ)
  have hexp_score : ∑' A : Fin k → Block n, (π A).toReal * score A ≤ 1 / 16 := by
    rw [tsum_fintype, show ∑ A : Fin k → Block n, (π A).toReal * score A =
        (∑ i : Fin k, (π.toOuterMeasure
          {A | inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) ≠ inducedFamily 𝓜 (A i)}).toReal) /
          (k : ℝ) by
      simp_rw [Probability.PMF.toOuterMeasure_toReal_eq_sum_ite, Set.mem_ofPred_eq]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
      simp only [score, Finset.sum_boole], div_le_iff₀ hkpos]
    exact (Finset.sum_le_sum fun i _ => hev2_coord i).trans_eq (by simp [mul_comm])
  have hev2 : (π.toOuterMeasure {A | (1 / 8 : ℝ) ≤ score A}).toReal ≤ 1 / 2 :=
    (Probability.PMF.toOuterMeasure_toReal_le_tsum_div π (fun _ => by positivity)
      (fun _ => (div_le_one hkpos).mpr <| by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin k))
      (t := 1 / 8) (by norm_num)).trans (by linarith)
  let bad := {A : Fin k → Block n |
    (∃ S ∈ 𝓜, S ⊆ highMultiplicitySet r A) ∨ (1 / 8 : ℝ) ≤ score A}
  have hgood_pos : 0 < (π.toOuterMeasure badᶜ).toReal := by
    linarith [Probability.PMF.toOuterMeasure_toReal_le_add π (E := bad)
      (s := {A | ∃ S ∈ 𝓜, S ⊆ highMultiplicitySet r A}) (t := {A | (1 / 8 : ℝ) ≤ score A})
      fun _ h => h, Probability.PMF.toOuterMeasure_toReal_add_compl π bad]
  obtain ⟨A, hAgood, hAsupp⟩ := (Probability.PMF.toOuterMeasure_toReal_pos_iff π _).mp hgood_pos
  refine ⟨A, (Probability.PMF.mem_support_pi_iff _ A).mp hAsupp,
    Finset.eq_empty_iff_forall_notMem.mpr fun S hS =>
      hAgood (Or.inl ⟨S, (mem_inducedFamily.mp hS).1, (mem_inducedFamily.mp hS).2⟩), ?_, ?_⟩
  · have hlt := (div_lt_iff₀ hkpos).mp (lt_of_not_ge fun h => hAgood (Or.inr h))
    have hcompl := (Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i : Fin k =>
      inducedFamily 𝓜 (highMultiplicitySet r A ∪ A i) = inducedFamily 𝓜 (A i)).trans
      (Finset.card_fin k)
    cast_linarith
  · exact fun σ hσ => Nat.lt_ceil.mp (lt_of_not_ge (mem_highMultiplicitySet.not.mp hσ))

/-- Every finite family `𝓜` of finite sets admits a map `minSub` with `minSub S ⊆ S` sending each
`S ∈ 𝓜` to an inclusion-minimal member of `𝓜[S]`. -/
private theorem exists_minimal_inducedFamily {ι : Type*} [DecidableEq ι]
    (𝓜 : Finset (Finset ι)) :
    ∃ minSub : Finset ι → Finset ι,
      (∀ S, minSub S ⊆ S) ∧
      (∀ S ∈ 𝓜, minSub S ∈ 𝓜 ∧ inducedFamily 𝓜 (minSub S) = {minSub S}) := by
  suffices ∀ S, ∃ T, T ⊆ S ∧ (S ∈ 𝓜 → T ∈ 𝓜 ∧ inducedFamily 𝓜 T = {T}) by
    choose minSub hsub hspec using this
    exact ⟨minSub, hsub, hspec⟩
  intro S
  by_cases hS : S ∈ 𝓜
  · obtain ⟨T, hTM, hmin⟩ := Finset.exists_min_image (inducedFamily 𝓜 S) Finset.card
      ⟨S, mem_inducedFamily.mpr ⟨hS, Subset.rfl⟩⟩
    obtain ⟨hT𝓜, hTS⟩ := mem_inducedFamily.mp hTM
    refine ⟨T, hTS, fun _ => ⟨hT𝓜, Finset.ext fun U => ?_⟩⟩
    rw [mem_inducedFamily, Finset.mem_singleton]
    exact ⟨fun ⟨hU𝓜, hUT⟩ => Finset.eq_of_subset_of_card_le hUT
        (hmin U (mem_inducedFamily.mpr ⟨hU𝓜, hUT.trans hTS⟩)),
      fun h => h.symm ▸ ⟨hT𝓜, Subset.rfl⟩⟩
  · exact ⟨S, Subset.rfl, fun h => (hS h).elim⟩

/-- **McGuire Lemma 1 (distribution form)** ([McGuire2026], Section 2.1 & 3): if `0 < p ≤ 1/2`,
`t = ⌈12 p⁻¹ ln(16 spar(f))⌉`, and `μ` is a `p`-smooth distribution supported on `𝓜(f)` with
respect to `t`-differences, then there exist an input `xZ : BitString n` and a
`(12p / 7)`-coordinate-smooth distribution `ρ` supported on `𝒲(f, xZ)`. -/
theorem exists_coordSmooth_of_isDiffSmoothLe {n : ℕ} {f : BooleanFunction n}
    {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    {μ : PMF (Block n)}
    (hsupp : ∀ S ∈ μ.support, S ∈ nonemptyMonomialSupport fun x => bitVal ℝ (f x))
    (hsmooth : IsDiffSmoothLe p (Nat.ceil (12 * p⁻¹ * Real.log (16 * (sparsity f : ℝ))))
      (nonemptyMonomialSupport fun x => bitVal ℝ (f x)) μ) :
    ∃ (xZ : BitString n) (ρ : PMF (Block n)),
      (∀ B ∈ ρ.support, IsMonotoneSensitiveBlock f xZ B) ∧
      IsCoordSmooth (12 * p / 7) ρ := by
  classical
  set 𝓜 := nonemptyMonomialSupport fun x => bitVal ℝ (f x)
  have h𝓜pos : ∀ S ∈ 𝓜, S.Nonempty := fun S hS => (mem_nonemptyMonomialSupport.mp hS).1
  obtain ⟨minSub, hmin_sub, hmin_spec⟩ := exists_minimal_inducedFamily 𝓜
  let ν : PMF (Block n) := μ.map minSub
  have hνsupp : ∀ T ∈ ν.support, T ∈ 𝓜 ∧ inducedFamily 𝓜 T = {T} := fun T hT =>
    let ⟨S, hS, hEq⟩ := (PMF.mem_support_map_iff minSub μ T).mp hT
    hEq ▸ hmin_spec S (hsupp S hS)
  have hνsmooth : IsDiffSmoothLe p (Nat.ceil (12 * p⁻¹ * Real.log (16 * (#𝓜 : ℝ)))) 𝓜 ν :=
    fun D hD => by
      rw [show ν = μ.map minSub from rfl, _root_.PMF.toOuterMeasure_map_apply]
      refine (Probability.PMF.toOuterMeasure_toReal_mono _ ?_).trans (hsmooth D hD)
      exact fun S hS => hS.trans (hmin_sub S)
  set t := Nat.ceil (12 * p⁻¹ * Real.log (16 * (#𝓜 : ℝ)))
  set r := Nat.ceil (3 * (t : ℝ) * p / 2)
  obtain ⟨A, hAsupp, hZempty, hgood_card, hmult_lt⟩ :=
    exists_tuple_good_highMultiplicitySet h𝓜pos hp0 hp_half (fun T hT => (hνsupp T hT).1) hνsmooth
  set Z := highMultiplicitySet r A
  set G := Finset.univ.filter fun i : Fin t => inducedFamily 𝓜 (Z ∪ A i) = inducedFamily 𝓜 (A i)
  have htpos : (0 : ℝ) < (t : ℝ) := by
    have hcard : 1 ≤ #𝓜 := Finset.card_pos.mpr <|
      let ⟨S, hS⟩ := μ.support_nonempty
      ⟨S, hsupp S hS⟩
    have hlog : 0 < Real.log (16 * (#𝓜 : ℝ)) := Real.log_pos (by cast_linarith)
    exact (by positivity : 0 < 12 * p⁻¹ * Real.log (16 * (#𝓜 : ℝ))).trans_le (Nat.le_ceil _)
  have hGne : G.Nonempty := Finset.card_pos.mp (by cast_linarith)
  refine ⟨fun j => decide (j ∈ Z),
    (Probability.PMF.uniformOfFinset G hGne).map fun i => A i \ Z, ?_, ?_⟩
  · intro B hB
    obtain ⟨i, hiG, rfl⟩ := (PMF.mem_support_map_iff _ _ B).mp hB
    have hi_eq := (Finset.mem_filter.mp
      ((Probability.PMF.mem_support_uniformOfFinset_iff hGne i).mp hiG)).2
    rw [isMonotoneSensitiveBlock_indicator_iff, Finset.union_sdiff_self_eq_union]
    refine ⟨Finset.sdiff_disjoint, fun hfeq => ?_⟩
    have hval := congrArg (bitVal ℝ) hfeq
    rw [apply_indicator_eq_const_add_sum_induced (fun x => bitVal ℝ (f x)) (Z ∪ A i),
      apply_indicator_eq_const_add_sum_induced (fun x => bitVal ℝ (f x)) Z] at hval
    change _ + ∑ S ∈ inducedFamily 𝓜 (Z ∪ A i), _ = _ + ∑ S ∈ inducedFamily 𝓜 Z, _ at hval
    rw [hZempty, Finset.sum_empty, add_zero, hi_eq, (hνsupp (A i) (hAsupp i)).2,
      Finset.sum_singleton] at hval
    exact (mem_nonemptyMonomialSupport.mp (hνsupp (A i) (hAsupp i)).1).2 (by linarith)
  · intro σ
    rw [_root_.PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
    by_cases hσZ : σ ∈ Z
    · rw [(Finset.filter_eq_empty_iff
          (p := (· ∈ (fun i : Fin t => A i \ Z) ⁻¹' {B | σ ∈ B}))).mpr
          fun i _ h => (Finset.mem_sdiff.mp h).2 hσZ,
        Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
    · have hcard_le : #(G.filter (· ∈ (fun i : Fin t => A i \ Z) ⁻¹' {B | σ ∈ B})) ≤
          multiplicity A σ := Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ i,
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).2).1⟩
      calc (#(G.filter (· ∈ (fun i : Fin t => A i \ Z) ⁻¹' {B | σ ∈ B})) : ℝ) / (#G : ℝ)
          ≤ (3 * (t : ℝ) * p / 2) / (7 * (t : ℝ) / 8) :=
            div_le_div₀ (by positivity) ((Nat.cast_le.mpr hcard_le).trans (hmult_lt σ hσZ).le)
              (by positivity) hgood_card
        _ = 12 * p / 7 := by
            field_simp [htpos.ne']
            ring

/-- **McGuire Lemma 1 (`FMBS` bound)** ([McGuire2026], Section 2.1): if `0 < p ≤ 1/2`,
`t = ⌈12 p⁻¹ ln(16 spar(f))⌉`, and `μ` is `p`-smooth on `𝓜(f)` with respect to `t`-differences,
then `7 / (12p) ≤ FMBS(f)`. -/
theorem le_fmbs_of_isDiffSmoothLe {n : ℕ} {f : BooleanFunction n}
    {p : ℝ} (hp0 : 0 < p) (hp_half : p ≤ 1 / 2)
    {μ : PMF (Block n)}
    (hsupp : ∀ S ∈ μ.support, S ∈ nonemptyMonomialSupport fun x => bitVal ℝ (f x))
    (hsmooth : IsDiffSmoothLe p (Nat.ceil (12 * p⁻¹ * Real.log (16 * (sparsity f : ℝ))))
      (nonemptyMonomialSupport fun x => bitVal ℝ (f x)) μ) :
    7 / (12 * p) ≤ fractionalMonotoneBlockSensitivity f := by
  obtain ⟨xZ, ρ, hρsupp, hρsmooth⟩ :=
    exists_coordSmooth_of_isDiffSmoothLe hp0 hp_half hsupp hsmooth
  have hinv := inv_le_fractionalMonotoneBlockSensitivityAt_of_isCoordSmooth
    (by positivity : 0 < 12 * p / 7) hρsupp hρsmooth
  rw [inv_div] at hinv
  exact hinv.trans (fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity f xZ)

/-- **McGuire Lemma 2 (Popular difference lemma)** ([McGuire2026], Section 2.1): for every Boolean
function `f : BooleanFunction n` with `b = FMBS(f)`, `s = spar(f)`, and `t = ⌈24 b ln(16 s)⌉`,
and every distribution `μ` supported on `𝓜(f)` (forcing `f` to be non-constant), there exists a
short difference `B ∈ 𝒟_t(𝓜(f))` with `Pr_{S ~ μ}[B ⊆ S] ≥ 1 / (2b)`. -/
theorem exists_popular_diff {n : ℕ} {f : BooleanFunction n}
    {μ : PMF (Block n)}
    (hsupp : ∀ S ∈ μ.support, S ∈ nonemptyMonomialSupport fun x => bitVal ℝ (f x)) :
    let b := fractionalMonotoneBlockSensitivity f
    let t := Nat.ceil (24 * b * Real.log (16 * (sparsity f : ℝ)))
    ∃ B ∈ diffFamilyLe t (nonemptyMonomialSupport fun x => bitVal ℝ (f x)),
      (2 * b)⁻¹ ≤ (μ.toOuterMeasure {S : Block n | B ⊆ S}).toReal := by
  intro b t
  have hb1 : 1 ≤ b :=
    one_le_fractionalMonotoneBlockSensitivity_of_nonconst <| by_contra fun hconst => by
      push Not at hconst
      obtain ⟨S, hS⟩ := μ.support_nonempty
      have h0 := (sparsity_eq_zero_iff f).mpr hconst
      have hpos : 0 < sparsity f := Finset.card_pos.mpr ⟨S, hsupp S hS⟩
      omega
  by_contra hnone
  push Not at hnone
  have hfmbs := le_fmbs_of_isDiffSmoothLe (p := (2 * b)⁻¹) (by positivity)
    ((inv_anti₀ (by norm_num) (by linarith)).trans_eq (one_div (2 : ℝ)).symm) hsupp fun B hB =>
      (hnone B (by simpa only [t, inv_inv, show 12 * (2 * b) = 24 * b by ring] using hB)).le
  rw [div_eq_mul_inv, mul_inv, inv_inv] at hfmbs
  linarith

end Lemmas412

end Cslib.QueryComplexity
