/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.MacWilliams
import CslibFrontier.Foundations.Data.Code.MacWilliamsGleasonAndMDS.PlessAndDelsarte
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.LinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum Distance Separable (MDS) Codes, Duality, Weight Distribution, and Reed–Solomon Codes

This module formalizes Singleton's Maximum Distance Separable (MDS) theory over arbitrary fields
and finite fields without importing `Real`:

1. **MDS duality (`isMDSCode_orthoDualCode_iff`):** A linear code `C ≤ Fin n → F` attains the
   Singleton bound `n + 1 ≤ finrank F C + vecHammingWeight c` for all nonzero `c ∈ C` if and only
   if its orthogonal dual `orthoDualCode C` is MDS ([Singleton1964]).
2. **Closed-form MDS weight distribution (`weightCount_of_isMDSCode`):** Every `[n, k, n - k + 1]_q`
   MDS code over a finite field `F` of size `q` has a uniquely determined weight distribution,
   derived via finite binomial inversion of the Pless binomial moments ([MacWilliamsSloane1977]).
3. **Reed–Solomon optimality (`finrank_and_isMDSCode_reedSolomonSubmodule`):** Evaluation
   Reed–Solomon codes on `n` distinct points have dimension `k` and are MDS for all `k ≤ n`.

## Main definitions

* `Cslib.Code.MacWilliamsGleason.IsMDSCode`: Maximum Distance Separable (Singleton-attaining) code.
* `Cslib.Code.MacWilliamsGleason.reedSolomonSubmodule`: evaluation Reed–Solomon linear code.

## Main results

* `Cslib.Code.MacWilliamsGleason.isMDSCode_orthoDualCode_iff`: `orthoDualCode C` is MDS iff `C` is.
* `Cslib.Code.MacWilliamsGleason.weightCount_of_isMDSCode`: closed-form weight distribution of
  every `[n, k, n - k + 1]_q` MDS code.
* `Cslib.Code.MacWilliamsGleason.finrank_and_isMDSCode_reedSolomonSubmodule`: dimension `k` and MDS
  property of `reedSolomonSubmodule`.

## Implementation notes

MDS duality is proved via a coordinate-projection dimension-counting lemma
(`exists_nonzero_codeword_vanishing_on`): any `(k - 1)`-element coordinate set admits a nonzero
codeword of `C` vanishing on it, which combined with the Singleton bound forces a single nonzero
coordinate in the dot product with a hypothetical low-weight dual codeword. The closed-form weight
distribution is obtained by specializing `pless_binomial_moment` to `r < k`, applying finite
binomial inversion (`binomial_inversion_range`), and telescoping with `mds_pascal_telescope`.

## References

* [R. C. Singleton, *Maximum distance q-nary codes*][Singleton1964].
* [F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977].
-/

assert_not_exists Real

public section

namespace Cslib.Code.MacWilliamsGleason

open Finset

universe u

/-- A linear code `C ≤ Fin n → F` is Maximum Distance Separable (MDS) if every nonzero codeword
attains the Singleton bound `n + 1 ≤ finrank F C + vecHammingWeight c` [Singleton1964]. -/
@[expose] def IsMDSCode {F : Type u} [Field F] [DecidableEq F] {n : ℕ}
    (C : Submodule F (Fin n → F)) : Prop :=
  ∀ c ∈ C, c ≠ 0 → n + 1 ≤ Module.finrank F C + vecHammingWeight c

/-- Evaluation Reed–Solomon linear code on `n` distinct evaluation points `pts : Fin n ↪ F`
(of dimension `k` and MDS whenever `k ≤ n`). -/
@[expose] def reedSolomonSubmodule {F : Type u} [Field F] {n : ℕ}
    (pts : Fin n ↪ F) (k : ℕ) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range fun j : Fin k => fun i : Fin n => pts i ^ j.val)

/-! ### Singleton / MDS duality -/

section MDSDuality

variable {F : Type u} [Field F] {n : ℕ}

/-- Every linear code `C` of dimension strictly exceeding `S.card` contains a nonzero codeword
vanishing on all coordinates in `S`. -/
private theorem exists_nonzero_codeword_vanishing_on (C : Submodule F (Fin n → F))
    (S : Finset (Fin n)) (hS : S.card < Module.finrank F C) :
    ∃ c ∈ C, c ≠ 0 ∧ ∀ j ∈ S, c j = 0 := by
  let res : C →ₗ[F] (S → F) := (LinearMap.pi fun j : S => LinearMap.proj j.val).comp C.subtype
  have hnot_inj : ¬ Function.Injective res := fun hinj => by
    have := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at this
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨⟨c, hcC⟩, hres0, hc0⟩ := hnot_inj
  exact ⟨c, hcC, fun h => hc0 (Subtype.ext h), fun j hj => congrFun hres0 ⟨j, hj⟩⟩

variable [DecidableEq F]

private theorem isMDSCode_orthoDualCode_of_isMDSCode {C : Submodule F (Fin n → F)}
    (hdim : Module.finrank F C + Module.finrank F (orthoDualCode C) = n)
    (hmds : IsMDSCode C) : IsMDSCode (orthoDualCode C) := by
  classical
  intro y hy hy0
  by_contra hcontra
  set k := Module.finrank F C
  -- Pick a nonzero coordinate `i₀` of `y` and pad `supp(y) \ {i₀}` to size `k - 1` avoiding `i₀`.
  obtain ⟨i₀, hyi₀⟩ := Function.ne_iff.mp hy0
  have hi₀_mem : i₀ ∈ univ.filter (fun i : Fin n => y i ≠ 0) := mem_filter.mpr ⟨mem_univ i₀, hyi₀⟩
  set supp0 := (univ.filter fun i : Fin n => y i ≠ 0).erase i₀
  have hextra_le : (k - 1) - supp0.card ≤ ((univ.erase i₀) \ supp0).card := by
    finset_card [vecHammingWeight]
  obtain ⟨extra, hextra_sub, hextra_card⟩ := exists_subset_card_eq hextra_le
  set S : Finset (Fin n) := supp0 ∪ extra
  have hS_card : S.card = k - 1 := by finset_card [vecHammingWeight]
  have hi₀_notMem_S : i₀ ∉ S := by finset_card
  -- Choose a nonzero `c ∈ C` vanishing on `S`; the MDS bound forces `c i₀ ≠ 0`.
  obtain ⟨c, hcC, hc0, hcS⟩ := exists_nonzero_codeword_vanishing_on C S (by
    finset_card [vecHammingWeight])
  have hci₀ : c i₀ ≠ 0 := fun hci₀0 => by
    have hdisjW : Disjoint (univ.filter fun i : Fin n => c i ≠ 0) (insert i₀ S) :=
      disjoint_left.mpr fun i hiW hiS =>
        (mem_filter.mp hiW).2 ((mem_insert.mp hiS).elim (· ▸ hci₀0) (hcS i))
    have hc_wt := hmds c hcC hc0
    finset_card [vecHammingWeight]
  -- Orthogonality `c ⬝ᵥ y = 0` collapses to `c i₀ * y i₀ = 0`, contradicting `c i₀ ≠ 0, y i₀ ≠ 0`.
  have hdot : c i₀ * y i₀ = 0 := by
    rw [← hy c hcC]
    symm
    refine sum_eq_single_of_mem i₀ (mem_univ i₀) fun i _ hii₀ => ?_
    by_cases hyi : y i = 0
    · simp [hyi]
    · rw [hcS i (mem_union_left _ (mem_erase.mpr ⟨hii₀, mem_filter.mpr ⟨mem_univ i, hyi⟩⟩)),
        zero_mul]
  exact mul_ne_zero hci₀ hyi₀ hdot

/-- The orthogonal dual of a linear code is MDS if and only if the code is MDS. -/
theorem isMDSCode_orthoDualCode_iff (C : Submodule F (Fin n → F)) :
    IsMDSCode (orthoDualCode C) ↔ IsMDSCode C := by
  obtain ⟨hdim, hbidual⟩ := finrank_add_finrank_orthoDualCode_and_bidual C
  refine ⟨fun hdual => ?_, isMDSCode_orthoDualCode_of_isMDSCode hdim⟩
  have h := isMDSCode_orthoDualCode_of_isMDSCode (by rwa [hbidual, add_comm]) hdual
  rwa [hbidual] at h

end MDSDuality

/-! ### Closed-form MDS weight distribution -/

private theorem sum_alternating_choose_mul_choose {s t : ℕ} (hts : t ≤ s) :
    ∑ r ∈ Icc t s, (-1 : ℤ) ^ (r - t) * (s.choose r : ℤ) * (r.choose t : ℤ) =
      if s = t then 1 else 0 := by
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.sub_add_comm hts]
  have hterm (j : ℕ) :
      (-1 : ℤ) ^ (t + j - t) * (s.choose (t + j) : ℤ) * ((t + j).choose t : ℤ) =
        (s.choose t : ℤ) * ((-1 : ℤ) ^ j * ((s - t).choose j : ℤ)) := by
    have hcm := Nat.choose_mul (n := s) (Nat.le_add_right t j)
    rw [Nat.add_sub_cancel_left] at hcm ⊢
    rw [mul_assoc, show (s.choose (t + j) : ℤ) * ((t + j).choose t : ℤ) =
      (s.choose t : ℤ) * ((s - t).choose j : ℤ) by exact_mod_cast hcm]
    ring
  rw [sum_congr rfl fun j _ => hterm j, ← mul_sum, Int.alternating_sum_range_choose]
  rcases eq_or_ne s t with rfl | hne
  · simp
  · simp [hne, Nat.sub_ne_zero_of_lt (lt_of_le_of_ne hts hne.symm)]

private theorem mds_pascal_telescope (q : ℤ) (w' d : ℕ) :
    ∑ j ∈ range (d + 1), (-1 : ℤ) ^ j * ((w' + 1).choose j : ℤ) * (q ^ (d + 1 - j) - 1) =
      (q - 1) * ∑ j ∈ range (d + 1), (-1 : ℤ) ^ j * (w'.choose j : ℤ) * q ^ (d - j) := by
  simp_rw [mul_sub, mul_one]
  rw [sum_sub_distrib, Int.alternating_sum_range_choose_eq_choose, sum_range_succ']
  conv_rhs =>
    rw [sub_mul, one_mul, mul_sum, sum_range_succ' (fun j => q * _),
      sum_range_succ (fun j => (-1 : ℤ) ^ j * (w'.choose j : ℤ) * q ^ (d - j))]
  have hscale :
      ∑ j ∈ range d, q * ((-1 : ℤ) ^ (j + 1) * (w'.choose (j + 1) : ℤ) * q ^ (d - (j + 1))) =
        ∑ j ∈ range d, (-1 : ℤ) ^ (j + 1) * (w'.choose (j + 1) : ℤ) * q ^ (d - j) :=
    sum_congr rfl fun j hj => by
      have hjd := mem_range.mp hj
      rw [show d - j = d - (j + 1) + 1 by omega, pow_succ]
      ring
  rw [hscale]
  simp only [Nat.choose_succ_succ, Nat.cast_add, Nat.choose_zero_right, Nat.cast_one,
    pow_zero, pow_succ, tsub_zero, tsub_self, Nat.add_sub_add_right]
  sum_ring

/-- Finite binomial inversion over `range k`: recovers `B t` from its binomial moments
`∑ s < k, B s * s.choose r` for `t ≤ r < k`. -/
private theorem binomial_inversion_range {k t : ℕ} (htk : t < k) (B M : ℕ → ℤ)
    (hmoment : ∀ r ∈ range k, ∑ s ∈ range k, B s * (s.choose r : ℤ) = M r) :
    B t = ∑ r ∈ Icc t (k - 1), (-1 : ℤ) ^ (r - t) * (r.choose t : ℤ) * M r := by
  rw [show ∑ r ∈ Icc t (k - 1), (-1 : ℤ) ^ (r - t) * (r.choose t : ℤ) * M r =
      ∑ s ∈ range k, B s *
        ∑ r ∈ Icc t (k - 1), (-1 : ℤ) ^ (r - t) * (s.choose r : ℤ) * (r.choose t : ℤ) by
    rw [sum_congr rfl fun r hr => by
      have := (mem_Icc.mp hr).2
      rw [← hmoment r (mem_range.mpr (by omega))]]
    sum_ring]
  rw [sum_congr rfl fun s hs => congrArg (B s * ·) (show _ = if s = t then 1 else 0 by
    by_cases hts : t ≤ s
    · rw [← sum_subset (Icc_subset_Icc_right (Nat.le_sub_one_of_lt (mem_range.mp hs)))
          fun r hr hnot => by
            simp only [mem_Icc] at hr hnot
            rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul],
        sum_alternating_choose_mul_choose hts]
    · rw [ite_eq_right (by omega)]
      exact sum_eq_zero fun r hr => by
        have := (mem_Icc.mp hr).1
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, zero_mul])]
  simp [htk]

section MDSWeightDistribution

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

private theorem weightCount_eq_zero_of_isMDSCode (D : Submodule F (Fin n → F))
    [DecidablePred (· ∈ D)] (hmds : IsMDSCode D) {w : ℕ}
    (hw0 : w ≠ 0) (hw_out : w ≤ n - Module.finrank F D ∨ n < w) :
    weightCount D w = 0 := by
  rcases hw_out with hw_le | hw_gt
  · rw [weightCount, card_eq_zero, filter_eq_empty_iff]
    rintro c - ⟨hcD, hwt⟩
    have hc0 : c ≠ 0 := fun h => by
      rw [h, (vecHammingWeight_eq_zero_iff 0).mpr rfl] at hwt
      exact hw0 hwt.symm
    have := hmds c hcD hc0
    have := (Submodule.finrank_le D).trans_eq (Module.finrank_fin_fun F)
    omega
  · exact weightCount_eq_zero_of_gt D hw_gt

/-- Pless binomial moments specialized to an `[n, k]` MDS code. -/
private theorem mds_binomial_moment {r : ℕ} (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ C)] (hmds : IsMDSCode C) (hrk : r < Module.finrank F C) :
    ∑ s ∈ range (Module.finrank F C), (weightCount C (n - s) : ℤ) * (s.choose r : ℤ) =
      ((Fintype.card F : ℤ) ^ (Module.finrank F C - r) - 1) * (n.choose r : ℤ) := by
  classical
  set k := Module.finrank F C
  set q := Fintype.card F
  have hdim := (finrank_add_finrank_orthoDualCode_and_bidual C).left
  have hmds_dual : IsMDSCode (orthoDualCode C) := (isMDSCode_orthoDualCode_iff C).mpr hmds
  have hpless := pless_binomial_moment (r := r) C
  have hrhs_dual :
      ∑ j ∈ range (r + 1), weightCount (orthoDualCode C) j * (n - j).choose (r - j) =
        n.choose r := by
    rw [sum_range_succ', sum_eq_zero fun j hj => by
      have := mem_range.mp hj
      rw [weightCount_eq_zero_of_isMDSCode (orthoDualCode C) hmds_dual (by omega)
        (Or.inl (by omega)), zero_mul]]
    simp [weightCount_zero]
  have hlhs_split :
      ∑ u ∈ range (n + 1), weightCount C u * (n - u).choose r =
        n.choose r + ∑ s ∈ range k, weightCount C (n - s) * s.choose r := by
    rw [← sum_range_reflect (fun u => weightCount C u * (n - u).choose r) (n + 1),
      sum_congr rfl fun s hs => by
        have := mem_range.mp hs
        rw [show n + 1 - 1 - s = n - s by omega, show n - (n - s) = s by omega],
      sum_range_succ, Nat.sub_self, weightCount_zero, one_mul, add_comm]
    congr 1
    exact (sum_subset (range_mono (by omega)) fun s hs hnot => by
      simp only [mem_range] at hs hnot
      rw [weightCount_eq_zero_of_isMDSCode C hmds (by omega) (Or.inl (by omega)), zero_mul]).symm
  rw [hrhs_dual, hlhs_split, show q ^ k = q ^ r * q ^ (k - r) by
    rw [← pow_add, Nat.add_sub_of_le (by omega)], mul_assoc] at hpless
  have hinteg := Nat.mul_left_cancel (pow_pos Fintype.card_pos r) hpless
  zify at hinteg
  linarith

/-- Exact closed-form weight distribution of every `[n, k, n - k + 1]_q` MDS code
[MacWilliamsSloane1977]. -/
theorem weightCount_of_isMDSCode (C : Submodule F (Fin n → F)) [DecidablePred (· ∈ C)]
    (hmds : IsMDSCode C) (w : ℕ) :
    (weightCount C w : ℤ) =
      if w = 0 then 1
      else if w ≤ n - Module.finrank F C ∨ n < w then 0
      else (n.choose w : ℤ) * ((Fintype.card F : ℤ) - 1) *
        ∑ j ∈ range (w - (n - Module.finrank F C)),
          (-1 : ℤ) ^ j * ((w - 1).choose j : ℤ) *
            (Fintype.card F : ℤ) ^ (w - (n - Module.finrank F C) - 1 - j) := by
  classical
  split_ifs with hw0 hw_out
  · simp [hw0, weightCount_zero]
  · simp [weightCount_eq_zero_of_isMDSCode C hmds hw0 hw_out]
  · push Not at hw_out
    set k := Module.finrank F C
    set q := Fintype.card F
    have hdim := (finrank_add_finrank_orthoDualCode_and_bidual C).left
    set t := n - w
    set m := w - (n - k)
    have hnt : n - t = w := by omega
    rw [← show (weightCount C (n - t) : ℤ) = weightCount C w by rw [hnt],
      binomial_inversion_range (by omega : t < k) _
        (fun r => ((q : ℤ) ^ (k - r) - 1) * (n.choose r : ℤ))
        fun r hr => mds_binomial_moment C hmds (mem_range.mp hr),
      show Icc t (k - 1) = Ico t k by
        rw [← Ico_add_one_right_eq_Icc, Nat.sub_add_cancel (by omega)],
      sum_Ico_eq_sum_range, show k - t = m by omega]
    have hterm (j : ℕ) :
        (-1 : ℤ) ^ (t + j - t) * ((t + j).choose t : ℤ) *
            (((q : ℤ) ^ (k - (t + j)) - 1) * (n.choose (t + j) : ℤ)) =
          (n.choose w : ℤ) * ((-1 : ℤ) ^ j * (w.choose j : ℤ) * ((q : ℤ) ^ (m - j) - 1)) := by
      have hcm : (n.choose (t + j) : ℤ) * ((t + j).choose t : ℤ) =
          (n.choose w : ℤ) * (w.choose j : ℤ) := by
        have := Nat.choose_mul (n := n) (Nat.le_add_right t j)
        rw [Nat.add_sub_cancel_left, hnt, Nat.choose_symm hw_out.2] at this
        exact_mod_cast this
      rw [Nat.add_sub_cancel_left, show k - (t + j) = m - j by omega, mul_assoc,
        mul_left_comm ((t + j).choose t : ℤ), mul_comm ((t + j).choose t : ℤ), hcm]
      ring
    rw [sum_congr rfl fun j _ => hterm j, ← mul_sum, show m = (m - 1) + 1 by omega,
      show w.choose = ((w - 1) + 1).choose by rw [Nat.sub_add_cancel (by omega)],
      mds_pascal_telescope]
    simp only [Nat.add_sub_cancel, mul_assoc]

end MDSWeightDistribution

/-! ### Reed–Solomon evaluation codes are MDS -/

section ReedSolomon

variable {F : Type u} [Field F] {n k : ℕ}

private noncomputable def rsPoly (c : Fin k → F) : Polynomial F :=
  ∑ j : Fin k, Polynomial.C (c j) * Polynomial.X ^ j.val

private theorem rsPoly_eval (c : Fin k → F) (x : F) :
    (rsPoly c).eval x = ∑ j : Fin k, c j * x ^ j.val := by
  simp [rsPoly, Polynomial.eval_finsetSum]

private theorem rsPoly_coeff (c : Fin k → F) (m : ℕ) :
    (rsPoly c).coeff m = if h : m < k then c ⟨m, h⟩ else 0 := by
  rw [rsPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [sum_eq_single_of_mem ⟨m, h⟩ (mem_univ _) fun j _ hj =>
      ite_eq_right fun hm => hj (Fin.ext hm.symm)]
    simp
  · exact sum_eq_zero fun j _ => ite_eq_right (ne_of_gt (lt_of_lt_of_le j.isLt (Nat.not_lt.mp h)))

private theorem rsPoly_ne_zero {c : Fin k → F} (hc : c ≠ 0) : rsPoly c ≠ 0 := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc
  intro hp0
  have := congrArg (fun p => p.coeff j₀.val) hp0
  simp only [Polynomial.coeff_zero, rsPoly_coeff, j₀.isLt, ↓reduceDIte, Fin.eta] at this
  exact hj₀ this

private theorem rsPoly_natDegree_le (c : Fin k → F) : (rsPoly c).natDegree ≤ k - 1 :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm => by
    rw [rsPoly_coeff, dite_eq_right (by omega)]

private theorem card_roots_rsPoly_le [DecidableEq F] (pts : Fin n ↪ F) {c : Fin k → F}
    (hc : c ≠ 0) :
    (univ.filter fun i : Fin n => (rsPoly c).eval (pts i) = 0).card ≤ k - 1 := by
  rw [← card_image_of_injective _ pts.injective]
  refine le_trans (Polynomial.card_le_degree_of_subset_roots fun a ha => ?_)
    (rsPoly_natDegree_le c)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp (Finset.mem_def.mpr ha)
  exact (Polynomial.mem_roots (rsPoly_ne_zero hc)).mpr (mem_filter.mp hi).2

/-- For `k ≤ n`, `reedSolomonSubmodule pts k` has dimension `k` and is MDS. -/
theorem finrank_and_isMDSCode_reedSolomonSubmodule [DecidableEq F] (pts : Fin n ↪ F) (hk : k ≤ n) :
    Module.finrank F (reedSolomonSubmodule pts k) = k ∧
    IsMDSCode (reedSolomonSubmodule pts k) := by
  let v : Fin k → Fin n → F := fun j i => pts i ^ j.val
  have hwt {c : Fin k → F} (hc : c ≠ 0) :
      n + 1 ≤ k + vecHammingWeight (∑ j : Fin k, c j • v j) := by
    obtain ⟨j₀, _⟩ := Function.ne_iff.mp hc
    have hk_pos : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt)
    have hzero : (univ.filter fun i : Fin n => (∑ j : Fin k, c j • v j) i = 0).card ≤ k - 1 := by
      convert card_roots_rsPoly_le pts hc using 2
      ext i
      simp [rsPoly_eval, v]
    finset_card [vecHammingWeight]
  have hli : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc0 j₀
    by_contra hj₀
    have h := hwt (c := c) (fun h => hj₀ (congrFun h j₀))
    rw [hc0, (vecHammingWeight_eq_zero_iff 0).mpr rfl] at h
    omega
  have hfinrank : Module.finrank F (reedSolomonSubmodule pts k) = k := by
    change Module.finrank F (Submodule.span F (Set.range v)) = k
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hfinrank, fun w hw hw0 => ?_⟩
  rw [hfinrank]
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hw
  exact hwt fun hc => hw0 (by simp [hc])

end ReedSolomon

end Cslib.Code.MacWilliamsGleason
