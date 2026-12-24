/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.LCP.MurtyLemkeTrap.Basic
public import CslibFrontier.Algorithms.Lean.LCP.MurtyLemkeTrap.PrincipalPivot
public import CslibFrontier.Algorithms.Lean.LCP.MurtyLemkeTrap.LemkeDict
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Exponential pivoting traps for P-matrix linear complementarity problems

Formalizes Murty's unit upper-triangular P-matrix Linear Complementarity Problem (P-LCP) family
(Murty, 1978) over an arbitrary linearly ordered field `K`, establishing exact exponential lower
bounds for principal pivoting (`2 ^ n - 1` pivots) and Lemke's complementary pivot algorithm
(`2 ^ n` pivots) alongside Kostreva's exact `n`-step block-pivoting contrast.

Organized into three submodules re-exported here:
* `MurtyLemkeTrap.Basic`: LCP definitions, `murtyLCP`, `upperBasicVal`, reflected-Gray closed
  forms (`murtyBasicVal_gray`), and the exact Lemke cone formula (`lemkeConeVal_eq`).
* `MurtyLemkeTrap.PrincipalPivot`: single-coordinate and Kostreva block principal pivoting runners,
  soundness, and `kostrevaBlockRun_exact`.
* `MurtyLemkeTrap.LemkeDict`: Lemke's algorithm via `Simplex.Dictionary.pivot`, `lemkeRun_sound`,
  `lemkeCone_nonneg_iff`, `lemkeInitPivot_murty`, and `lemkeLoop_murty_spec`.

## Main definitions

* `Cslib.Algorithms.Lean.LCP.LCPInstance`, `Cslib.Algorithms.Lean.LCP.LCPSolution`,
  `Cslib.Algorithms.Lean.LCP.IsPMatrix`, `Cslib.Algorithms.Lean.LCP.murtyUpperMatrix`,
  `Cslib.Algorithms.Lean.LCP.murtyScaledRhs`, `Cslib.Algorithms.Lean.LCP.murtyLCP`,
  `Cslib.Algorithms.Lean.LCP.murtyUniqueSolution`, `Cslib.Algorithms.Lean.LCP.compW`,
  `Cslib.Algorithms.Lean.LCP.compZ`, `Cslib.Algorithms.Lean.LCP.upperBasicValOfVec`,
  `Cslib.Algorithms.Lean.LCP.upperBasicVal`,
  `Cslib.Algorithms.Lean.LCP.upperBasicSolution`, `Cslib.Algorithms.Lean.LCP.grayBasis`,
  `Cslib.Algorithms.Lean.LCP.PrincipalOutcome`, `Cslib.Algorithms.Lean.LCP.upperPrincipalRun`,
  `Cslib.Algorithms.Lean.LCP.bardRule`, `Cslib.Algorithms.Lean.LCP.mostNegativeRule`,
  `Cslib.Algorithms.Lean.LCP.upperKostrevaBlockRun`, `Cslib.Algorithms.Lean.LCP.lemkeZVar`,
  `Cslib.Algorithms.Lean.LCP.lemkeWVar`, `Cslib.Algorithms.Lean.LCP.lemkeZ0Var`,
  `Cslib.Algorithms.Lean.LCP.lemkeComp`, `Cslib.Algorithms.Lean.LCP.lemkeInitDict`,
  `Cslib.Algorithms.Lean.LCP.lemkeBasis`, `Cslib.Algorithms.Lean.LCP.lemkeLeaving`,
  `Cslib.Algorithms.Lean.LCP.lemkeLoop`, `Cslib.Algorithms.Lean.LCP.lemkeRun`,
  `Cslib.Algorithms.Lean.LCP.LemkeOutcome`.

## Main results

* `Cslib.Algorithms.Lean.LCP.isPMatrix_murtyUpperMatrix`,
  `Cslib.Algorithms.Lean.LCP.lcp_unique_of_unitUpperTriangular`,
  `Cslib.Algorithms.Lean.LCP.murtyLCP_unique`: every principal minor of `murtyUpperMatrix α n` is
  `1 > 0` and `murtyUniqueSolution` is the unique solution.
* `Cslib.Algorithms.Lean.LCP.compW_sub_mulVec_compZ_upperBasicVal`,
  `Cslib.Algorithms.Lean.LCP.upperPrincipalRun_sound`,
  `Cslib.Algorithms.Lean.LCP.upperKostrevaBlockRun_sound`,
  `Cslib.Algorithms.Lean.LCP.compW_compZ_murty_top`,
  `Cslib.Algorithms.Lean.LCP.murtyBasicVal_gray`,
  `Cslib.Algorithms.Lean.LCP.murtyBasicVal_gray_neg_iff`: soundness and reflected-Gray closed forms.
* `Cslib.Algorithms.Lean.LCP.murtyBardRun_exact`,
  `Cslib.Algorithms.Lean.LCP.murtyMostNegativeRun_exact`,
  `Cslib.Algorithms.Lean.LCP.kostrevaBlockRun_exact`: exact `2 ^ n - 1` pivots for Bard and
  most-negative rules versus exact `n` steps for Kostreva block pivoting.
* `Cslib.Algorithms.Lean.LCP.lemkeRun_sound`, `Cslib.Algorithms.Lean.LCP.lemkeConeVal_eq`,
  `Cslib.Algorithms.Lean.LCP.lemkeCone_nonneg_iff`,
  `Cslib.Algorithms.Lean.LCP.lemkeRun_murty_exact`,
  `Cslib.Algorithms.Lean.LCP.exists_lemkeRun_murty_eq_outOfFuel_iff`: general soundness of
  `lemkeRun`, exact cone intervals, and exact `2 ^ n` pivots with `z_0(k) = 2 ^ (n - 1) / k`.

## Limitations

The principal-pivoting runners `upperPrincipalRun` and `upperKostrevaBlockRun` evaluate
complementary basic values via backward substitution (`upperBasicVal`) and are therefore sound for
unit upper-triangular matrices `M` (`M i i = 1`, `M i j = 0` for `j < i`); general P-matrix
pivoting is executed via `Simplex.Dictionary.pivot` in `lemkeRun`. In `lemkeLeaving`,
minimum-ratio ties are broken in favor of the artificial covering variable `lemkeZ0Var n`, while
ties among non-`z_0` basic variables are broken by smallest index via
`Simplex.Dictionary.blandLeaving` (not lexicographic anti-cycling). All bounds count exact
algebraic pivots over a linearly ordered field `K`; no bit-length or Turing-machine time
complexity is certified.

## References

* [K. G. Murty, *Computational complexity of complementary pivot methods*][Murty1978]
* [C. E. Lemke, *Bimatrix equilibrium points and mathematical programming*][Lemke1965]
* [H. Samelson, R. M. Thrall, and O. Wesler,
  *A partition theorem for Euclidean n-space*][SamelsonThrallWesler1958]
* [M. M. Kostreva, *Block pivot methods for solving the complementarity problem*][Kostreva1978]
* [A. Stickney and L. Watson, *Digraph models of Bard-type algorithms for the linear
  complementarity problem*][StickneyWatson1978]
* [T. Szabó and E. Welzl, *Unique sink orientations of cubes*][SzaboWelzl2001]
* [V. Klee and G. J. Minty, *How good is the simplex algorithm?*][KleeMinty1972]
* [D. Avis and V. Chvátal, *Notes on Bland's Pivoting Rule*][AvisChvatal1978]
* [V. Chvátal, *Linear Programming*][Chvatal1983]
-/

public section

namespace Cslib.Algorithms.Lean.LCP

open Finset Matrix Cslib.Algorithms.Lean.Simplex

/-! ### 1. P-Matrix Property and Uniqueness -/

/-- Every principal minor of `murtyUpperMatrix α n` equals `1`, hence `murtyUpperMatrix α n` is a
P-matrix over any strictly ordered field. -/
theorem isPMatrix_murtyUpperMatrix {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (α : K) (n : ℕ) : IsPMatrix (murtyUpperMatrix α n) := by
  intro S
  have htri : ((murtyUpperMatrix α n).submatrix
      (Subtype.val : S → Fin n) Subtype.val).IsUpperTriangular :=
    fun _ _ hij => murtyUpperMatrix_of_gt α n hij
  rw [Matrix.det_of_isUpperTriangular htri,
    Finset.prod_eq_one fun i _ => murtyUpperMatrix_diag α n i.val]
  exact zero_lt_one

/-- **Uniqueness for unit upper-triangular LCPs:** any LCP whose matrix has `1` on the diagonal and
`0` strictly below the diagonal has at most one solution for every right-hand side `q`. -/
theorem lcp_unique_of_unitUpperTriangular {n : ℕ} {K : Type*} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] {M : Matrix (Fin n) (Fin n) K}
    (hdiag : ∀ i : Fin n, M i i = 1) (hupper : ∀ i j : Fin n, j < i → M i j = 0)
    {q : Fin n → K} (s₁ s₂ : LCPSolution ⟨M, q⟩) : s₁ = s₂ := by
  have hz : s₁.z = s₂.z := by
    by_contra hne
    set S : Finset (Fin n) := Finset.univ.filter (fun i => s₁.z i ≠ s₂.z i)
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    set i := S.max' hS
    have hi_ne : s₁.z i ≠ s₂.z i := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    have hgt (j : Fin n) (hj : i < j) : s₁.z j = s₂.z j := not_ne_iff.mp fun hjne =>
      not_lt.mpr (Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩)) hj
    have hMz : (M *ᵥ s₁.z) i - (M *ᵥ s₂.z) i = s₁.z i - s₂.z i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp [hdiag i]
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hlt | hgt' <;> simp [hupper i j, hgt j, *]
      · exact fun h => absurd (Finset.mem_univ i) h
    have hwz : s₁.w i - s₂.w i = s₁.z i - s₂.z i :=
      (sub_eq_sub_iff_sub_eq_sub.mp (congrFun (s₁.eq_rhs.trans s₂.eq_rhs.symm) i)).trans hMz
    have hprod_pos : 0 < (s₁.w i - s₂.w i) * (s₁.z i - s₂.z i) :=
      hwz.symm ▸ mul_self_pos.mpr (sub_ne_zero.mpr hi_ne)
    have hprod_eq : (s₁.w i - s₂.w i) * (s₁.z i - s₂.z i) =
        -(s₁.w i * s₂.z i + s₂.w i * s₁.z i) := by
      rw [sub_mul, mul_sub, mul_sub, s₁.comp i, s₂.comp i]
      abel
    exact absurd (neg_pos.mp (hprod_eq ▸ hprod_pos))
      (not_lt.mpr (add_nonneg (mul_nonneg (s₁.nonneg_w i) (s₂.nonneg_z i))
        (mul_nonneg (s₂.nonneg_w i) (s₁.nonneg_z i))))
  refine LCPSolution.ext (funext fun i => ?_) hz
  have heq := congrFun (s₁.eq_rhs.trans s₂.eq_rhs.symm) i
  simp only [Pi.sub_apply, hz] at heq
  exact sub_left_inj.mp heq

/-- Every solution of `murtyLCP α n` equals `murtyUniqueSolution hα n`. -/
theorem murtyLCP_unique {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 0 ≤ α) (n : ℕ) (s : LCPSolution (murtyLCP α n)) :
    s = murtyUniqueSolution hα n :=
  lcp_unique_of_unitUpperTriangular (murtyUpperMatrix_diag α n)
    (fun _ _ h => murtyUpperMatrix_of_gt α n h) s (murtyUniqueSolution hα n)

/-! ### 2. Exponential Principal Pivoting Traps (`2 ^ n - 1` Pivots) -/

section PrincipalTrapPrivate

private theorem grayBasis_flip_eq_toggle (n N : ℕ) (j : Fin n) :
    Function.update (grayBasis n N) j (!grayBasis n N j) =
      grayBasis n (Simplex.AvisChvatal.toggle N j.val) := by
  funext i
  by_cases hij : i = j
  · subst hij
    simp [grayBasis, Simplex.AvisChvatal.flipped_toggle]
  · simp [Function.update_of_ne hij, grayBasis, Simplex.AvisChvatal.flipped_toggle,
      show i.val ≠ j.val from fun h => hij (Fin.ext h)]

private theorem le_of_lowest_zero {N j i : ℕ} (hi0 : N.testBit i = false)
    (hlow : ∀ l < j, N.testBit l = true) : j ≤ i :=
  not_lt.mp fun hlt => Bool.false_ne_true (hi0.symm.trans (hlow i hlt))

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem bardRule_murty {α : K} (hα : 0 < α) {n N : ℕ} (hN : N < 2 ^ n - 1) :
    ∃ j : Fin n, N.testBit j.val = false ∧ (∀ l < j.val, N.testBit l = true) ∧
      bardRule (upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N)) =
        some j := by
  have hNlt : N < 2 ^ n := lt_of_lt_of_le hN (Nat.sub_le _ _)
  obtain ⟨j, hj_lt, hj0, hlow⟩ := Nat.exists_lowest_zero hN
  refine ⟨⟨j, hj_lt⟩, hj0, hlow, (Simplex.minOpt_eq_some_iff ..).mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (murtyBasicVal_gray_neg_iff hα hNlt ⟨j, hj_lt⟩).mpr hj0⟩, fun i hi =>
    le_of_lowest_zero ((murtyBasicVal_gray_neg_iff hα hNlt i).mp (Finset.mem_filter.mp hi).2) hlow⟩⟩

private theorem mostNegativeRule_murty {α : K} (hα : 1 ≤ α) {n N : ℕ} (hN : N < 2 ^ n - 1) :
    ∃ j : Fin n, N.testBit j.val = false ∧ (∀ l < j.val, N.testBit l = true) ∧
      mostNegativeRule (upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n)
        (grayBasis n N)) = some j := by
  have hα_pos : (0 : K) < α := zero_lt_one.trans_le hα
  have hNlt : N < 2 ^ n := lt_of_lt_of_le hN (Nat.sub_le _ _)
  obtain ⟨j, hj_lt, hj0, hlow⟩ := Nat.exists_lowest_zero hN
  set jF : Fin n := ⟨j, hj_lt⟩
  set x := upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N)
  have hx_neg (i : Fin n) (hi0 : N.testBit i.val = false) : x i = -(α ^ (n - 1 - i.val)) := by
    simp [x, murtyBasicVal_gray α hNlt i, Simplex.KleeMinty.bitSign, hi0]
  refine ⟨jF, hj0, hlow, (Simplex.minOpt_eq_some_iff ..).mpr ⟨Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (murtyBasicVal_gray_neg_iff hα_pos hNlt jF).mpr hj0⟩,
      fun i hi => ?_⟩, fun i hi => le_of_lowest_zero ((murtyBasicVal_gray_neg_iff hα_pos hNlt i).mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2) hlow⟩⟩
  have hi0 := (murtyBasicVal_gray_neg_iff hα_pos hNlt i).mp (Finset.mem_filter.mp hi).2
  rw [hx_neg jF hj0, hx_neg i hi0, neg_le_neg_iff]
  exact pow_le_pow_right₀ hα (Nat.sub_le_sub_left (le_of_lowest_zero hi0 hlow) _)

private theorem upperPrincipalRun_gray_step {α : K} (hα : 0 < α) {n : ℕ}
    {rule : (Fin n → K) → Option (Fin n)}
    (hrule : ∀ N, N < 2 ^ n - 1 → ∃ j : Fin n, N.testBit j.val = false ∧
      (∀ l < j.val, N.testBit l = true) ∧
      rule (upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N)) = some j)
    {N : ℕ} (hN : N ≤ 2 ^ n - 1) (f : ℕ) :
    upperPrincipalRun rule (murtyUpperMatrix α n) (murtyScaledRhs α n) (grayBasis n N) f =
      if N + f < 2 ^ n - 1 then .outOfFuel (grayBasis n (N + f))
      else .solved (grayBasis n (2 ^ n - 1)) := by
  by_cases htop : N = 2 ^ n - 1
  · subst htop
    have hall :=
      (murtyBasicVal_nonneg_iff_top hα (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)).mpr rfl
    cases f with
    | zero => simp [upperPrincipalRun_zero, hall]
    | succ f =>
      simp [upperPrincipalRun_succ, hall, show ¬(2 ^ n - 1 + (f + 1) < 2 ^ n - 1) by omega]
  · have hNlt : N < 2 ^ n := lt_of_le_of_lt hN (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)
    have hnot : ¬∀ i : Fin n, 0 ≤ upperBasicVal (murtyUpperMatrix α n) (murtyScaledRhs α n)
        (grayBasis n N) i := fun h => htop ((murtyBasicVal_nonneg_iff_top hα hNlt).mp h)
    cases f with
    | zero => simp [upperPrincipalRun_zero, hnot, show N < 2 ^ n - 1 by omega]
    | succ f =>
      obtain ⟨j, hj0, hlow, hsel⟩ := hrule N (by omega)
      simp only [upperPrincipalRun_succ, hnot, ↓reduceIte, hsel, grayBasis_flip_eq_toggle,
        Simplex.AvisChvatal.toggle_of_lowest_zero hj0 hlow]
      rw [upperPrincipalRun_gray_step hα hrule (by omega) f, show N + 1 + f = N + (f + 1) by omega]

end PrincipalTrapPrivate

/-- **Murty's Bard-type smallest-index exponential trap:** for any `α > 0`, starting from the
all-slack basis `grayBasis n 0`, Murty's smallest-index principal pivoting rule visits all `2 ^ n`
reflected-Gray bases `grayBasis n 0, …, grayBasis n (2 ^ n - 1)` in exact `2 ^ n - 1` pivots. -/
theorem murtyBardRun_exact {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 0 < α) (n f : ℕ) :
    upperPrincipalRun bardRule (murtyUpperMatrix α n) (murtyScaledRhs α n) (fun _ => false) f =
      if f < 2 ^ n - 1 then .outOfFuel (grayBasis n f)
      else .solved (grayBasis n (2 ^ n - 1)) := by
  rw [← grayBasis_zero n]
  simpa only [zero_add] using upperPrincipalRun_gray_step hα (fun N hN => bardRule_murty hα hN)
    (Nat.zero_le _) f

/-- **Most-negative (largest-violation) exponential trap:** for any `1 ≤ α` (including Murty's
original unscaled `α = 1` instance), starting from the all-slack basis, most-negative principal
pivoting takes the exact same `2 ^ n - 1` pivots as Murty's smallest-index rule. -/
theorem murtyMostNegativeRun_exact {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {α : K} (hα : 1 ≤ α) (n f : ℕ) :
    upperPrincipalRun mostNegativeRule (murtyUpperMatrix α n) (murtyScaledRhs α n)
        (fun _ => false) f =
      if f < 2 ^ n - 1 then .outOfFuel (grayBasis n f)
      else .solved (grayBasis n (2 ^ n - 1)) := by
  rw [← grayBasis_zero n]
  simpa only [zero_add] using upperPrincipalRun_gray_step (zero_lt_one.trans_le hα)
    (fun N hN => mostNegativeRule_murty hα hN) (Nat.zero_le _) f

/-! ### 3. Exact Lemke Exponential Trap (`2 ^ n` Pivots) -/

/-- **Exact Lemke exponential trap (`lemkeRun_murty_exact`):** for every `n ≥ 1` over any linearly
ordered field `K`, Lemke's algorithm (`lemkeRun`, executing `Dictionary.pivot`) on
`(murtyLCP 2 n, 1)` runs out of fuel for every `f < 2 ^ n` (with exact `z_0 = 2 ^ (n - 1) / f` and
almost-complementary basis `lemkeBasis n f` for `1 ≤ f < 2 ^ n`), and terminates at the unique
solution in **exact** `2 ^ n` pivots. -/
theorem lemkeRun_murty_exact {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (f < 2 ^ n →
      ∃ D s, lemkeRun (murtyLCP (2 : K) n) (fun _ => 1) f = .outOfFuel D s ∧
        D.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)) ∧
        (1 ≤ f → D.Feasible ∧ D.basis = lemkeBasis n f ∧
          D.rhs (lemkeZ0Var n) = (2 : K) ^ (n - 1) / (f : K))) ∧
    (2 ^ n ≤ f →
      ∃ D, lemkeRun (murtyLCP (2 : K) n) (fun _ => 1) f = .solved D ∧
        D.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)) ∧
        D.Feasible ∧
        lemkeZ0Var n ∉ D.basis ∧
        (∀ i : Fin n, D.basicSolution (lemkeWVar i) =
          (murtyUniqueSolution (K := K) (by norm_num : (0 : K) ≤ 2) n).w i ∧
          D.basicSolution (lemkeZVar i) =
          (murtyUniqueSolution (K := K) (by norm_num : (0 : K) ≤ 2) n).z i)) := by
  set D0 := lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)
  have hneg0 : ¬∀ i : Fin n, 0 ≤ (murtyLCP (2 : K) n).rhs i := fun hall => by
    have h0 := hall ⟨0, hn⟩
    simp only [murtyLCP, murtyScaledRhs, Pi.neg_apply, Simplex.avisChvatalObj, Nat.sub_zero,
      neg_nonneg] at h0
    linarith [pow_pos (by norm_num : (0 : K) < 2) (n - 1)]
  have hd_ok : ∀ i : Fin n, (0 : K) ≤ 1 ∧ ((murtyLCP (2 : K) n).rhs i < 0 → (0 : K) < 1) :=
    fun _ => ⟨zero_le_one, fun _ => zero_lt_one⟩
  cases f with
  | zero =>
    refine ⟨fun _ => ⟨D0, lemkeZ0Var n, ?_, Simplex.Dictionary.Equivalent.refl D0,
      fun h => by omega⟩, fun h => absurd h (not_le.mpr (Nat.two_pow_pos n))⟩
    rw [lemkeRun, ite_eq_right hneg0, ite_eq_right (not_not.mpr hd_ok)]
  | succ f' =>
    have hmin0 :
        Simplex.minOpt ((Finset.univ.filter fun _ : Fin n => (0 : K) < 1).filter fun i =>
          ∀ k ∈ Finset.univ.filter fun _ : Fin n => (0 : K) < 1,
            (murtyLCP (2 : K) n).rhs i / 1 ≤ (murtyLCP (2 : K) n).rhs k / 1) = some ⟨0, hn⟩ :=
      (Simplex.minOpt_eq_some_iff ..).mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_lt_one⟩, fun i _ => by
          simp only [div_one, murtyLCP, murtyScaledRhs, Pi.neg_apply, Simplex.avisChvatalObj,
            Nat.sub_zero, neg_le_neg_iff]
          exact pow_le_pow_right₀ (by norm_num) (by omega)⟩, fun i _ => Nat.zero_le i.val⟩
    have hrun_eq : lemkeRun (murtyLCP (2 : K) n) (fun _ => 1) (f' + 1) =
        lemkeLoop (D0.pivot (lemkeWVar ⟨0, hn⟩) (lemkeZ0Var n)) (lemkeZVar ⟨0, hn⟩) f' := by
      rw [lemkeRun, ite_eq_right hneg0, ite_eq_right (not_not.mpr hd_ok)]
      dsimp only
      rw [hmin0]
    obtain ⟨heq1, hbasis1⟩ := lemkeInitPivot_murty (K := K) hn
    have hspec := lemkeLoop_murty_spec (K := K) f' 1
      (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right Nat.two_pos hn)) ⟨0, hn⟩
      (by decide : (1 : ℕ).testBit 0 = true) (fun _ hl => absurd hl (Nat.not_lt_zero _)) _ heq1
      hbasis1
    have hfl0 : Simplex.KleeMinty.flipped 1 0 = true := rfl
    simp only [hfl0, ↓reduceIte, Nat.add_comm 1 f'] at hspec
    rw [hrun_eq]
    refine ⟨fun hlt => ?_, fun hge => ?_⟩
    · obtain ⟨D', s', h1, h2, h3, h4, h5⟩ := hspec.1 hlt
      exact ⟨D', s', h1, h2, fun _ => ⟨h3, h4, h5⟩⟩
    · obtain ⟨D', hsol, heq', hfeas', hz0'⟩ := hspec.2 hge
      obtain ⟨s, hsw, hsz⟩ := lemkeRun_sound (hrun_eq ▸ hsol)
      have huniq := murtyLCP_unique (by norm_num : (0 : K) ≤ 2) n s
      exact ⟨D', hsol, heq', hfeas', hz0', fun i =>
        ⟨(hsw i).symm.trans (congrFun (congrArg LCPSolution.w huniq) i),
         (hsz i).symm.trans (congrFun (congrArg LCPSolution.z huniq) i)⟩⟩

/-- Lemke's algorithm on `(murtyLCP 2 n, 1)` (`n ≥ 1`) exhausts fuel `f` if and only if
`f < 2 ^ n`. -/
theorem exists_lemkeRun_murty_eq_outOfFuel_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (∃ D s, lemkeRun (murtyLCP (2 : K) n) (fun _ => 1) f = .outOfFuel D s) ↔ f < 2 ^ n := by
  have h := lemkeRun_murty_exact (K := K) hn f
  refine ⟨fun ⟨_, _, hrun⟩ => not_le.mp fun hge => ?_, fun hlt => ?_⟩
  · obtain ⟨_, hsol, _⟩ := h.2 hge
    rw [hrun] at hsol
    cases hsol
  · obtain ⟨D, s, hrun, _⟩ := h.1 hlt
    exact ⟨D, s, hrun⟩

end Cslib.Algorithms.Lean.LCP
