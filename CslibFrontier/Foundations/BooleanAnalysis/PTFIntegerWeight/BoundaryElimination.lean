/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.Basic
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.BoundaryElimination.Internal.LinearSystem
import CslibFrontier.Foundations.BooleanAnalysis.PTFIntegerWeight.BoundaryElimination.Internal.Symmetry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Degree-`d` PTF integer-weight lower bounds via boundary elimination

This module gives original finite quantitative lower bounds for explicit degree-`d` polynomial
threshold functions (PTFs) on `n = 2 d k + 8 d` Boolean variables (`d ≥ 1`, `k = 2 ^ t ≥ 4`) and
dummy-variable-padded extensions to all integers `n ≥ 24 d` (`k = 2 ^ t ≥ 8`), with an explicit
top-degree monomial witness `S` (`#S = d`) chosen independently of the representing polynomial.

For every fixed `d ≥ 1` and `k = 2 ^ t ≥ 4` (`t ≥ 2`), every real unit-margin degree-`d` PTF
representation `q` (`1 ≤ signVal (f x) * q x` everywhere) satisfies
`((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ^ d ≤ |fourierCoeff q S|`, and every `{0, 1}ⁿ`-basis
integer representation `(a, θ)` satisfies `((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ≤ |(a S : ℝ)|`.

The internal construction is factored across three privately imported submodules under
`CslibFrontier/Foundations/BooleanAnalysis/PTFIntegerWeight/BoundaryElimination/Internal/`:
`Features` (variable/index types, feature map `Φ`, and non-vanishing PTF perturbation),
`LinearSystem` (single-input matrix realization, explicit rational inverse, and dual vector), and
`Symmetry` (`G_sign × G_swap` equivariant monomial projection).

## Relation to prior work

The unit-margin and integer PTF model and integer representability follow O'Donnell (May 2021 arXiv
edition, Definition 5.4 and Exercise 5.1(b)) [ODonnell2014]. The theorems below are original finite
bounds rather than formalizations of a published theorem statement: in the literature on large
threshold weights, Podolskii [Podolskii2009] (§2, Russian original pp. 52–59) constructs degree-`d`
threshold functions on `N = d · 2 ^ m` variables with large maximum integer weight, and Podolskii
[Podolskii2013] (§1, Eq. (1.1)) reports the degree-dependent lower bound in a sum-of-weights setup;
neither uses the `2 d k + 8 d` boundary-elimination parameterization or fixes a single
representation-independent witness monomial `S`. Håstad [Hastad1994] (Section 1, linear threshold
case) and Muroga [Muroga1971] provide earlier historical context for threshold-function weight
bounds.

## Main results

* `Cslib.BitString.exists_ptf_unitMargin_ge`: original finite lower bound giving an explicit
  degree-`d` PTF and fixed target set `S` on `n = 2 * d * 2 ^ t + 8 * d` variables (`d ≥ 1`,
  `t ≥ 2`), with real unit-margin Fourier lower bound `((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ^ d`
  and integer bit-basis lower bound `((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2`.
* `Cslib.BitString.exists_ptf_all_n_unitMargin_ge`: dummy-variable-padded extension to every integer
  `n ≥ 24 * d` (`d ≥ 1`) using `k = 2 ^ Nat.log 2 ((n - 8 * d) / (2 * d)) ≥ 8`.

## References

* [J. Håstad, *On the size of weights for threshold gates*][Hastad1994]
* [S. Muroga, *Threshold Logic and Its Applications*][Muroga1971]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [V. V. Podolskii, *Perceptrons of Large Weight*][Podolskii2009]
* [V. V. Podolskii, *Lower Bound on Weights of Large Degree Threshold Functions*][Podolskii2013]
-/

namespace Cslib.BitString

open Finset Matrix
open scoped BigOperators
open BoundaryElimination.Internal

private theorem exists_ptf_varB_unitMargin_ge {d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) :
    ∃ (g : (VarB d t → Bool) → Bool) (S : Finset (VarB d t)),
      IsPTF d g ∧
      #S = d ∧
      ∀ q : (VarB d t → Bool) → ℝ,
        IsUnitMarginPTF d g q →
        (((2 ^ t / 4 : ℕ) : ℝ) ^ (d * (2 ^ t) ^ d)) / (2 : ℝ) ^ d ≤
          |fourierCoeff q S| := by
  let bVec : RowB d t → ℚ := fun r => if 0 ≤ cVec d t r then 1 else -1
  let wStar : ColB d t → ℚ := solveB d t bVec
  obtain ⟨eps, heps_pos, heps_lt_one, hgB_ptf⟩ := exists_nonvanishing_varB_ptf wStar
  let PQ : (VarB d t → Bool) → ℚ := fun Z => (∑ j : ColB d t, wStar j * PhiQ Z j) + eps
  let gB : (VarB d t → Bool) → Bool := fun Z => decide (PQ Z < 0)
  have hgB_orbit (r : RowB d t) (g : GSign d) (σ : GSwap d) :
      signVal (gB (actSwap σ (actSign g (rowInput hd r)))) =
        signVal (chiSign g) * (bVec r : ℝ) := by
    have hval : ∑ j : ColB d t, wStar j * PhiQ (actSwap σ (actSign g (rowInput hd r))) j =
        sgnQ (chiSign g) * bVec r := by
      calc ∑ j : ColB d t, wStar j * PhiQ (actSwap σ (actSign g (rowInput hd r))) j
          = sgnQ (chiSign g) * (matA (t := t) hd).mulVec wStar r := by
            simp only [PhiQ_actSwap, PhiQ_actSign, Matrix.mulVec, dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [matA]
            ring
        _ = sgnQ (chiSign g) * bVec r := by rw [matA_mulVec_solveB]
    have hpm : sgnQ (chiSign g) * bVec r = 1 ∨ sgnQ (chiSign g) * bVec r = -1 := by
      by_cases hc : 0 ≤ cVec d t r <;> cases chiSign g <;> simp [bVec, hc, sgnQ]
    rcases hpm with h1 | h1
    · have hpos : ¬ PQ (actSwap σ (actSign g (rowInput hd r))) < 0 := by
        simp only [PQ, hval, h1]
        linarith
      simp only [gB, hpos, decide_false, ← sgnQ_cast]
      exact_mod_cast h1.symm
    · have hneg : PQ (actSwap σ (actSign g (rowInput hd r))) < 0 := by
        simp only [PQ, hval, h1]
        linarith
      simp only [gB, hneg, decide_true, ← sgnQ_cast]
      exact_mod_cast h1.symm
  refine ⟨gB, targetSet d t, hgB_ptf, card_targetSet d t, fun q hq => ?_⟩
  have hmargin (r : RowB d t) :
      1 ≤ (bVec r : ℝ) * ∑ j : ColB d t, (matA (t := t) hd r j : ℝ) * wTilde q j := by
    rw [show ∑ j : ColB d t, (matA (t := t) hd r j : ℝ) * wTilde q j =
        qTilde q (rowInput hd r) from by
      rw [qTilde_eq_sum_wTilde hq.left]
      exact Finset.sum_congr rfl fun _ _ => by simp only [matA, PhiR, mul_comm]]
    simp only [qTilde, mul_expect]
    refine (expect_const Finset.univ_nonempty (1 : ℝ)).symm.le.trans (expect_le_expect fun g _ =>
      (expect_const Finset.univ_nonempty (1 : ℝ)).symm.le.trans (expect_le_expect fun σ _ => ?_))
    rw [← mul_assoc, mul_comm (bVec r : ℝ), ← hgB_orbit r g σ]
    exact hq.right _
  have hlower : |(cVec d t .cyc : ℝ)| ≤ fourierCoeff q (targetSet d t) := by
    calc |(cVec d t .cyc : ℝ)|
        ≤ ∑ r : RowB d t, |(cVec d t r : ℝ)| :=
          Finset.single_le_sum (fun r _ => abs_nonneg (cVec d t r : ℝ)) (Finset.mem_univ RowB.cyc)
      _ ≤ ∑ r : RowB d t, (cVec d t r : ℝ) *
            ∑ j : ColB d t, (matA (t := t) hd r j : ℝ) * wTilde q j :=
          Finset.sum_le_sum fun r _ => by
            conv_rhs => rw [rat_cast_eq_abs_mul_sign_ite (cVec d t r), mul_assoc]
            exact le_mul_of_one_le_right (abs_nonneg _) (hmargin r)
      _ = fourierCoeff q (targetSet d t) := by
          rw [dual_extract_real hd (wTilde q), wTilde_targetCol hd]
  rw [← abs_cVec_cyc ht]
  exact hlower.trans (le_abs_self _)

private theorem bitPTF_lb_of_unitMargin {d k n : ℕ} (hd : 1 ≤ d) {f : (Fin n → Bool) → Bool}
    {S : Finset (Fin n)} (hSd : #S = d)
    (hf_um : ∀ q : (Fin n → Bool) → ℝ, IsUnitMarginPTF d f q →
      ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S|)
    {a : Finset (Fin n) → ℤ} {θ : ℤ} (hrep : IsBitPTFRep d f a θ) :
    ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ≤ |(a S : ℝ)| := by
  obtain ⟨q, hq, hfc⟩ := hrep.exists_isUnitMarginPTF hd
  have hLB := hf_um q hq
  have h2d : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [hfc S hSd, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d - 1))] at hLB
  have hLB' : ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 / (2 : ℝ) ^ (d - 1) ≤
      |(a S : ℝ)| / (2 : ℝ) ^ (d - 1) := by
    simpa only [one_div, inv_mul_eq_div, h2d, div_mul_eq_div_div] using hLB
  exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d - 1))).1 hLB'

public section

/-- **Original finite boundary-eliminated degree-`d` PTF weight lower bound on
`n = 2 d k + 8 d`**: for every `d ≥ 1` and `k = 2 ^ t ≥ 4` (`t ≥ 2`), there exist an explicit
degree-`d` PTF `f` on `2 * d * k + 8 * d` Boolean variables and a fixed target monomial `S`
(`#S = d`), independent of the representation, such that every real unit-margin degree-`d` PTF
representation `q` satisfies `((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ^ d ≤ |fourierCoeff q S|`, and
every `{0, 1}ⁿ`-basis integer degree-`d` PTF representation `(a, θ)` satisfies
`((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ≤ |(a S : ℝ)|`. -/
theorem exists_ptf_unitMargin_ge {d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) :
    let k := 2 ^ t
    ∃ (f : (Fin (2 * d * k + 8 * d) → Bool) → Bool) (S : Finset (Fin (2 * d * k + 8 * d))),
      IsPTF d f ∧
      #S = d ∧
      (∀ q : (Fin (2 * d * k + 8 * d) → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S|) ∧
      (∀ (a : Finset (Fin (2 * d * k + 8 * d)) → ℤ) (θ : ℤ),
        IsBitPTFRep d f a θ →
        ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ≤ |(a S : ℝ)|) := by
  intro k
  obtain ⟨g, Sg, hg_ptf, hSg, hg_lb⟩ := exists_ptf_varB_unitMargin_ge hd ht
  let e : VarB d t ≃ Fin (2 * d * k + 8 * d) := varBEquivFin d t
  let f : (Fin (2 * d * k + 8 * d) → Bool) → Bool := fun y => g fun v => y (e v)
  let S : Finset (Fin (2 * d * k + 8 * d)) := Sg.map e.toEmbedding
  have hSd : #S = d := by simpa only [S, Finset.card_map] using hSg
  have hf_um :
      ∀ q : (Fin (2 * d * k + 8 * d) → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S| := by
    intro q hq
    have hLB := hg_lb _ (hq.comp_equiv_symm e)
    rwa [fourierCoeff_comp_arrowCongr e q Sg] at hLB
  exact ⟨f, S, hg_ptf.comp_equiv e, hSd, hf_um, fun _ _ hrep =>
    bitPTF_lb_of_unitMargin hd hSd hf_um hrep⟩

/-- **Original finite all-`n` degree-`d` PTF weight lower bound for `n ≥ 24 d`**:
for every `d ≥ 1` and every integer `n ≥ 24 * d`, setting `t = Nat.log 2 ((n - 8 * d) / (2 * d))`
and `k = 2 ^ t ≥ 8` yields an explicit degree-`d` PTF on `Fin n` (padded with dummy coordinates
from the `2 * d * k + 8 * d`-variable construction) and a single target set `S` (`#S = d`)
satisfying `2 * d * k + 8 * d ≤ n`, `n - 8 * d < 4 * d * k`, and the same unit-margin and integer
bit-basis lower bounds for every representation. -/
theorem exists_ptf_all_n_unitMargin_ge {d n : ℕ} (hd : 1 ≤ d) (hn : 24 * d ≤ n) :
    let t := Nat.log 2 ((n - 8 * d) / (2 * d))
    let k := 2 ^ t
    ∃ (f : (Fin n → Bool) → Bool) (S : Finset (Fin n)),
      IsPTF d f ∧
      #S = d ∧
      2 * d * k + 8 * d ≤ n ∧
      n - 8 * d < 4 * d * k ∧
      8 ≤ k ∧
      (∀ q : (Fin n → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S|) ∧
      (∀ (a : Finset (Fin n) → ℤ) (θ : ℤ),
        IsBitPTFRep d f a θ →
        ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / 2 ≤ |(a S : ℝ)|) := by
  intro t k
  set m : ℕ := (n - 8 * d) / (2 * d)
  have h2d_pos : 0 < 2 * d := by omega
  have hm_ge : 8 ≤ m := (Nat.le_div_iff_mul_le h2d_pos).2 (by omega)
  have ht : 3 ≤ t := Nat.le_log_of_pow_le (by norm_num) hm_ge
  have hk_ge : 8 ≤ k := (by norm_num : 8 = 2 ^ 3).trans_le (Nat.pow_le_pow_right (by norm_num) ht)
  have hk_le_m : k ≤ m := Nat.pow_log_le_self 2 (by omega)
  have hle : 2 * d * k + 8 * d ≤ n := by
    have := (Nat.mul_le_mul_left (2 * d) hk_le_m).trans (Nat.mul_div_le (n - 8 * d) (2 * d))
    omega
  have hlt : n - 8 * d < 4 * d * k := by
    have hm_lt : m < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    have h2k : m + 1 ≤ 2 * k := by
      have : 2 ^ (t + 1) = 2 * k := pow_succ' 2 t
      omega
    have hrem : (n - 8 * d) % (2 * d) < 2 * d := Nat.mod_lt _ h2d_pos
    have hdivmod : 2 * d * m + (n - 8 * d) % (2 * d) = n - 8 * d :=
      Nat.div_add_mod (n - 8 * d) (2 * d)
    have hmul_le : 2 * d * (m + 1) ≤ 4 * d * k :=
      (Nat.mul_le_mul_left (2 * d) h2k).trans_eq (by ring)
    have hstrict : n - 8 * d < 2 * d * (m + 1) := by
      rw [Nat.mul_add, mul_one]
      omega
    exact hstrict.trans_le hmul_le
  obtain ⟨f0, S0, hf0_ptf, hS0, hf0_um, _⟩ :=
    exists_ptf_unitMargin_ge (t := t) hd (Nat.le_trans (by decide) ht)
  let f : (Fin n → Bool) → Bool := padDummy hle f0
  let S : Finset (Fin n) := S0.map (Fin.castLEEmb hle)
  have hSd : #S = d := by simpa only [S, Finset.card_map] using hS0
  have hf_um :
      ∀ q : (Fin n → Bool) → ℝ,
        IsUnitMarginPTF d f q →
        ((k / 4 : ℕ) : ℝ) ^ (d * k ^ d) / (2 : ℝ) ^ d ≤ |fourierCoeff q S| := by
    intro q hq
    obtain ⟨q', hq', hfc⟩ := exists_isUnitMarginPTF_of_padDummy hle hq
    have hLB := hf0_um q' hq'
    rwa [hfc S0] at hLB
  exact ⟨f, S, hf0_ptf.padDummy hle, hSd, hle, hlt, hk_ge, hf_um, fun _ _ hrep =>
    bitPTF_lb_of_unitMargin hd hSd hf_um hrep⟩

end

/-- Tight hypothesis boundary at `d = 1, t = 2` (`k = 4, n = 16`): `exists_ptf_unitMargin_ge`
witnesses a degree-`1` LTF `f` and singleton monomial `S` whose Fourier and `{0, 1}ⁿ` bit-basis
coefficients satisfy `1 / 2 ≤ |fourierCoeff q S|` and `1 / 2 ≤ |(a S : ℝ)|` (forcing `a S ≠ 0`). -/
private example :
    ∃ (f : (Fin 16 → Bool) → Bool) (S : Finset (Fin 16)),
      IsPTF 1 f ∧
      #S = 1 ∧
      (∀ q : (Fin 16 → Bool) → ℝ,
        IsUnitMarginPTF 1 f q →
        (1 / 2 : ℝ) ≤ |fourierCoeff q S|) ∧
      (∀ (a : Finset (Fin 16) → ℤ) (θ : ℤ),
        IsBitPTFRep 1 f a θ →
        (1 / 2 : ℝ) ≤ |(a S : ℝ)|) := by
  obtain ⟨f, S, hptf, hS, hum, hbit⟩ :=
    exists_ptf_unitMargin_ge (d := 1) (t := 2) le_rfl le_rfl
  refine ⟨f, S, hptf, hS, fun q hq => ?_, fun a θ hrep => ?_⟩
  · simpa [show (((2 ^ 2 / 4 : ℕ) : ℝ) ^ (1 * (2 ^ 2) ^ 1) / (2 : ℝ) ^ 1) = (1 / 2 : ℝ) by
      norm_num] using hum q hq
  · simpa [show (((2 ^ 2 / 4 : ℕ) : ℝ) ^ (1 * (2 ^ 2) ^ 1) / 2) = (1 / 2 : ℝ) by
      norm_num] using hbit a θ hrep

/-- Padding boundary at `d = 2, n = 79` (`31` dummy coordinates): `(79 - 16) / 4 = 15` rounds down
to `t = Nat.log 2 15 = 3`, `k = 8`, exercising `48 ≤ 79` and the tight upper bound
`79 - 16 = 63 < 64 = 4 * 2 * 8` alongside the transferred real (`2 ^ 126`) and `{0, 1}ⁿ` bit-basis
(`2 ^ 127`) coefficient bounds from `exists_ptf_all_n_unitMargin_ge`. -/
private example :
    ∃ (f : (Fin 79 → Bool) → Bool) (S : Finset (Fin 79)),
      IsPTF 2 f ∧
      #S = 2 ∧
      2 * 2 * 8 + 8 * 2 ≤ 79 ∧
      79 - 8 * 2 < 4 * 2 * 8 ∧
      (∀ q : (Fin 79 → Bool) → ℝ,
        IsUnitMarginPTF 2 f q →
        (2 : ℝ) ^ 126 ≤ |fourierCoeff q S|) ∧
      (∀ (a : Finset (Fin 79) → ℤ) (θ : ℤ),
        IsBitPTFRep 2 f a θ →
        (2 : ℝ) ^ 127 ≤ |(a S : ℝ)|) := by
  obtain ⟨f, S, hptf, hS, hle, hlt, -, hum, hbit⟩ :=
    exists_ptf_all_n_unitMargin_ge (d := 2) (n := 79) (by decide) (by decide)
  have ht : Nat.log 2 ((79 - 8 * 2) / (2 * 2)) = 3 := by decide
  have hk : 2 ^ Nat.log 2 ((79 - 8 * 2) / (2 * 2)) = 8 := by
    rw [ht]
    norm_num
  refine ⟨f, S, hptf, hS, hk ▸ hle, hk ▸ hlt, fun q hq => ?_, fun a θ hrep => ?_⟩
  · have hnum1 : (((2 ^ Nat.log 2 ((79 - 8 * 2) / (2 * 2)) / 4 : ℕ) : ℝ) ^
      (2 * (2 ^ Nat.log 2 ((79 - 8 * 2) / (2 * 2))) ^ 2) / (2 : ℝ) ^ 2) = (2 : ℝ) ^ 126 := by
      rw [ht]
      norm_num
    simpa [hnum1] using hum q hq
  · have hnum2 : (((2 ^ Nat.log 2 ((79 - 8 * 2) / (2 * 2)) / 4 : ℕ) : ℝ) ^
      (2 * (2 ^ Nat.log 2 ((79 - 8 * 2) / (2 * 2))) ^ 2) / 2) = (2 : ℝ) ^ 127 := by
      rw [ht]
      norm_num
    simpa [hnum2] using hbit a θ hrep

end Cslib.BitString
