/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.LevelWeight
public import CslibFrontier.Foundations.BooleanAnalysis.Monotone
public import CslibFrontier.Foundations.BooleanAnalysis.Noise
public import CslibFrontier.Foundations.BooleanAnalysis.PolynomialThreshold
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ArcsinSeries
import CslibFrontier.Foundations.BooleanAnalysis.Decomposition
import CslibFrontier.Foundations.BooleanAnalysis.KhintchineKahane
import CslibFrontier.Foundations.BooleanAnalysis.Majority
import CslibFrontier.Foundations.BooleanAnalysis.MajorityFourier
import CslibFrontier.Foundations.BooleanAnalysis.NoiseSensitivityInfluence
import CslibFrontier.Foundations.BooleanAnalysis.Unate
import CslibFrontier.Foundations.Data.BitString.AgreeExpect
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp global Peres bounds and finite-dimension optimality of majority

This module sharpens Peres's noise-sensitivity theorem for linear threshold functions
(`BitString.IsPTF 1`) [Peres2004] [ODonnell2014] and characterizes when the majority function
maximizes noise sensitivity on a fixed number of bits.

## Main results

* **Part A (Exact central-binomial Peres bound):**
  `Cslib.BitString.totalInfluence_majority_eq_card_mul_centralBinom`,
  `Cslib.BitString.IsUnate.totalInfluence_le_card_mul_centralBinom`
  [O'Donnell, Exercise 2.5(b) and Theorem 2.33][ODonnell2014],
  `Cslib.BitString.IsPTF.noiseSensitivity_inv_le_centralBinom`, and
  `Cslib.BitString.IsPTF.noiseSensitivity_le_centralBinom_floor` [Peres2004].
* **Part B (Sharp global constants on `[0, 1 / 2]`):**
  `Cslib.BitString.noiseSensitivity_div_antitone`,
  `Cslib.BitString.IsPTF.le_levelWeight_zero_add_mul_levelWeight_one`
  [LatalaOleszkiewicz1994] [ODonnell2014],
  `Cslib.BitString.IsPTF.noiseSensitivity_le_one_add_two_mul_div_four`,
  `Cslib.BitString.IsPTF.noiseSensitivity_le_five_sqrt_seven_div_sixteen_mul`
  (improving `√(3 / 2)` to `5 * √7 / 16`), and
  `Cslib.BitString.inv_sqrt_two_le_of_forall_isPTF_one_noiseSensitivity_le`.
* **Part C (Finite-dimension majority optimality and counterexamples):**
  `Cslib.BitString.noiseSensitivity_le_majority_one`,
  `Cslib.BitString.noiseSensitivity_le_majority_three`,
  `Cslib.BitString.noiseSensitivity_majority_even_lt_dictator`,
  `Cslib.BitString.weightedMajorityCounterexample`,
  `Cslib.BitString.isPTF_one_weightedMajorityCounterexample`,
  `Cslib.BitString.levelWeight_one_majority_sub_weightedMajorityCounterexample`,
  `Cslib.BitString.noiseSensitivity_weightedMajorityCounterexample_one_sub_majority`,
  `Cslib.BitString.exists_noiseSensitivity_majority_lt_weightedMajorityCounterexample`, and
  `Cslib.BitString.not_exists_universal_maximizer_isPTF_one`.

## References

* [R. Latała, K. Oleszkiewicz, *On the best constant in the Khinchin–Kahane
  inequality*][LatalaOleszkiewicz1994]
* [R. O'Donnell, *Analysis of Boolean Functions*][ODonnell2014]
* [Y. Peres, *Noise stability of weighted majority*][Peres2004]
-/

public section

namespace Cslib.BitString

open Finset Function
open scoped BigOperators

section Helpers

private theorem monotone_of_forall_update_false_le_true {ι : Type*} [Finite ι] [DecidableEq ι]
    {h : (ι → Bool) → Bool} (hh : ∀ x i, h (update x i false) ≤ h (update x i true)) :
    Monotone h := by
  cases nonempty_fintype ι
  intro x y hxy
  suffices ∀ (S : Finset ι) (u : ι → Bool), u ≤ y → (∀ i ∉ S, u i = y i) → h u ≤ h y from
    this univ x hxy fun _ hi => absurd (mem_univ _) hi
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun u _ hS => (funext fun i => hS i (notMem_empty i)) ▸ le_rfl
  | insert i S _ ih =>
    intro u huy hS
    have hstep : h u ≤ h (update u i (y i)) := by
      cases hu : u i <;> cases hy : y i
      · rw [← hu, update_eq_self]
      · simpa only [← hu, update_eq_self] using hh u i
      · have := huy i
        simp_all [Bool.le_iff_imp]
      · rw [← hu, update_eq_self]
    exact hstep.trans <| ih (update u i (y i))
      (fun j => by by_cases hji : j = i <;> simp [hji, huy j]) fun j hj => by
        by_cases hji : j = i
        · simp [hji]
        · simp [hji, hS j (by simp [hji, hj])]

private theorem IsUnate.exists_monotone_comp_add {ι : Type*} [Finite ι] [DecidableEq ι]
    {g : (ι → Bool) → Bool} (hg : IsUnate g) : ∃ z : ι → Bool, Monotone fun x => g (x + z) := by
  classical
  let z : ι → Bool := fun i => decide (¬ ∀ x, g (update x i false) ≤ g (update x i true))
  refine ⟨z, monotone_of_forall_update_false_le_true fun x i => ?_⟩
  have hupd (b : Bool) : update x i b + z = update (x + z) i (b ^^ z i) := funext fun j => by
    by_cases hji : j = i <;> simp [hji, Bool.add_eq_xor]
  rw [hupd false, hupd true]
  by_cases hpos : ∀ y, g (update y i false) ≤ g (update y i true)
  · rw [show z i = false from decide_eq_false (not_not.2 hpos), Bool.false_xor, Bool.true_xor]
    exact hpos _
  · rw [show z i = true from decide_eq_true hpos, Bool.false_xor, Bool.true_xor]
    exact (hg i).resolve_left hpos _

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sq_fourierCoeff_comp_add (g : (ι → Bool) → Bool) (z : ι → Bool) (S : Finset ι) :
    fourierCoeff (fun x => signVal (g (x + z))) S ^ 2 =
      fourierCoeff (fun x => signVal (g x)) S ^ 2 := by
  rw [fourierCoeff_comp_add (fun x => signVal (g x)) z S, mul_pow, sq, chi_mul_self, one_mul]

private theorem totalInfluence_comp_add (g : (ι → Bool) → Bool) (z : ι → Bool) :
    totalInfluence (fun x => signVal (g (x + z))) = totalInfluence (fun x => signVal (g x)) := by
  simp only [totalInfluence_eq_sum_card_mul_fourierCoeff_sq, sq_fourierCoeff_comp_add]

private theorem noiseSensitivity_comp_add (δ : ℝ) (g : (ι → Bool) → Bool) (z : ι → Bool) :
    noiseSensitivity δ (fun x => g (x + z)) = noiseSensitivity δ g := by
  simp only [noiseSensitivity_eq_sum, sq_fourierCoeff_comp_add]

private theorem totalInfluence_comp_arrowCongr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (g : (κ → Bool) → ℝ) :
    totalInfluence (fun y : ι → Bool => g fun j => y (e.symm j)) = totalInfluence g := by
  simp only [totalInfluence, influence_comp_arrowCongr]
  exact Equiv.sum_comp e fun j => influence j g

private theorem choose_two_mul_sub_one_div_pow (s : ℕ) :
    ((2 * s + 1).choose s : ℝ) / 2 ^ (2 * s + 1) =
      ((2 * (s + 1)).choose (s + 1) : ℝ) / 4 ^ (s + 1) := by
  have hch : (2 * (s + 1)).choose (s + 1) = 2 * (2 * s + 1).choose s := by
    have h := Nat.add_one_mul_choose_eq (2 * s + 1) s
    rw [show 2 * s + 1 + 1 = 2 * (s + 1) by omega] at h
    nlinarith
  have hpow : (4 : ℝ) ^ (s + 1) = 2 * (2 : ℝ) ^ (2 * s + 1) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    ring
  rw [hch, hpow]
  push_cast
  ring

private theorem centralBinom_div_four_pow_mul_sqrt_antitone :
    Antitone fun k : ℕ => (((2 * k).choose k : ℝ) / 4 ^ k) * √(2 * (k : ℝ) + 1) := by
  refine antitone_nat_of_succ_le fun k => ?_
  simp only [← Nat.centralBinom_eq_two_mul_choose]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.centralBinom_div_four_pow_succ, mul_pow, div_pow, mul_assoc,
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  push_cast
  nlinarith [sq_nonneg ((Nat.centralBinom k : ℝ) / 4 ^ k), Nat.cast_nonneg (α := ℝ) k]

end Helpers

/-! ### Part A: Sharp unate influence and exact central-binomial Peres bound -/

/-- **Exact total influence of majority** [O'Donnell, Theorem 2.33 and Theorem 5.19][ODonnell2014]:
for every `m : ℕ`, `I[Maj_m] = m * C(2 ⌊m / 2⌋, ⌊m / 2⌋) / 4 ^ ⌊m / 2⌋`. -/
theorem totalInfluence_majority_eq_card_mul_centralBinom (m : ℕ) :
    totalInfluence (fun x : BitString m => signVal (majority m x)) =
      (m : ℝ) * ((2 * (m / 2)).choose (m / 2) : ℝ) / 4 ^ (m / 2) := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · cases r with
    | zero => simp [totalInfluence]
    | succ s =>
      rw [show 2 * (s + 1) / 2 = s + 1 by omega,
        totalInfluence_eq_sum_fourierCoeff_singleton_of_monotone monotone_majority]
      have hderiv (i : Fin (2 * (s + 1))) (x : BitString (2 * (s + 1))) :
          derivative i (fun y => signVal (majority (2 * (s + 1)) y)) x =
            if #{l ∈ univ.erase i | x l = true} = s then 1 else 0 := by
        have ht : weight (update x i true) = weight (update x i false) + 1 := by
          rw [← weight_update_true (x := update x i false) (i := i) (by simp), update_idem]
        rw [derivative, card_filter_erase_eq_weight_update_false, majority, threshold_apply,
          threshold_apply, ht, show (2 * (s + 1) + 1) / 2 = s + 1 by omega]
        simp only [signVal, decide_eq_true_eq]
        split_ifs <;> first | omega | norm_num
      simp only [fourierCoeff_singleton_eq_expect_derivative, hderiv, expect_ite_card_filter_eq,
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
        show 2 * (s + 1) - 1 = 2 * s + 1 by omega, choose_two_mul_sub_one_div_pow,
        sum_const, nsmul_eq_mul, mul_div_assoc]
  · rw [show (2 * r + 1) / 2 = r by omega,
      totalInfluence_eq_sum_fourierCoeff_singleton_of_monotone monotone_majority]
    simp only [fourierCoeff_signVal_majority_singleton, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_div_assoc]

/-- **Sharp total influence bound for unate Boolean functions**
[O'Donnell, Exercise 2.5(b) and Theorem 2.33][ODonnell2014]: every unate Boolean function on `ι`
has total influence at most `I[Maj_{|ι|}] = |ι| * C(2 ⌊|ι| / 2⌋, ⌊|ι| / 2⌋) / 4 ^ ⌊|ι| / 2⌋`. -/
theorem IsUnate.totalInfluence_le_card_mul_centralBinom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → Bool) → Bool} (hg : IsUnate g) :
    totalInfluence (fun x => signVal (g x)) ≤
      (Fintype.card ι : ℝ) * ((2 * (Fintype.card ι / 2)).choose (Fintype.card ι / 2) : ℝ) /
        4 ^ (Fintype.card ι / 2) := by
  obtain ⟨z, hz⟩ := hg.exists_monotone_comp_add
  let e := Fintype.equivFin ι
  let h : BooleanFunction (Fintype.card ι) := fun y => g ((fun i => y (e i)) + z)
  have hh : Monotone h := fun _ _ hy => hz fun i => hy (e i)
  rw [← totalInfluence_comp_add g z,
    show (fun x => signVal (g (x + z))) = fun x => signVal (h fun j => x (e.symm j)) from
      funext fun _ => by simp only [h, Equiv.symm_apply_apply],
    totalInfluence_comp_arrowCongr e fun y => signVal (h y)]
  exact (totalInfluence_le_majority_of_monotone hh).trans_eq
    (totalInfluence_majority_eq_card_mul_centralBinom _)

/-- **Exact central-binomial Peres bound at `δ = 1 / m`** [Peres2004] [ODonnell2014]: every linear
threshold function `f` satisfies `NS_{1/m}[f] ≤ C(2 ⌊m / 2⌋, ⌊m / 2⌋) / 4 ^ ⌊m / 2⌋` for `m ≥ 1`. -/
theorem IsPTF.noiseSensitivity_inv_le_centralBinom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f) {m : ℕ} (hm : 1 ≤ m) :
    noiseSensitivity (m : ℝ)⁻¹ f ≤ ((2 * (m / 2)).choose (m / 2) : ℝ) / 4 ^ (m / 2) := by
  have : NeZero m := ⟨by omega⟩
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [noiseSensitivity_inv_eq_expect_totalInfluence _ _ (by omega)]
  refine (mul_le_mul_of_nonneg_left (expect_le univ_nonempty fun z _ =>
    expect_le univ_nonempty fun π _ => by
      simpa only [Fintype.card_fin] using
        (hf.comp_add_comp z π).isUnate.totalInfluence_le_card_mul_centralBinom)
    (inv_nonneg.2 hmpos.le)).trans_eq ?_
  field_simp

/-- **Exact central-binomial Peres bound with floor** [Peres2004] [ODonnell2014]: for every linear
threshold function `f` and `0 < δ ≤ 1 / 2`,
`NS_δ[f] ≤ C(2 ⌊⌊1 / δ⌋ / 2⌋, ⌊⌊1 / δ⌋ / 2⌋) / 4 ^ ⌊⌊1 / δ⌋ / 2⌋`. -/
theorem IsPTF.noiseSensitivity_le_centralBinom_floor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    noiseSensitivity δ f ≤
      ((2 * (⌊δ⁻¹⌋₊ / 2)).choose (⌊δ⁻¹⌋₊ / 2) : ℝ) / 4 ^ (⌊δ⁻¹⌋₊ / 2) := by
  set m := ⌊δ⁻¹⌋₊
  have hm2 : 2 ≤ m := Nat.le_floor <| by
    rw [Nat.cast_ofNat, le_inv_comm₀ two_pos hδ]
    linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  exact (noiseSensitivity_mono ((le_inv_comm₀ hδ hmpos).2 (Nat.floor_le (inv_nonneg.2 hδ.le)))
    (one_div (2 : ℝ) ▸ inv_anti₀ two_pos (by exact_mod_cast hm2)) f).trans
    (hf.noiseSensitivity_inv_le_centralBinom (by omega))

/-! ### Part B: Sharp global constants for all `δ ∈ [0, 1 / 2]` -/

/-- **Sublinearity of noise sensitivity on `(0, 1 / 2]`**: for every Boolean function `f`,
`δ ↦ NS_δ[f] / δ` is antitone on `(0, 1 / 2]`. -/
theorem noiseSensitivity_div_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (h₁₂ : δ₁ ≤ δ₂) (hδ₂ : δ₂ ≤ 1 / 2) :
    noiseSensitivity δ₂ f / δ₂ ≤ noiseSensitivity δ₁ f / δ₁ := by
  have hδ₂_pos : 0 < δ₂ := hδ₁.trans_le h₁₂
  rw [noiseSensitivity_eq_sum, noiseSensitivity_eq_sum, sum_div, sum_div]
  refine sum_le_sum fun S _ => ?_
  have hterm (δ : ℝ) (hδ : 0 < δ) :
      (1 - (1 - 2 * δ) ^ #S) / 2 * fourierCoeff (fun x => signVal (f x)) S ^ 2 / δ =
        (∑ j ∈ range #S, (1 - 2 * δ) ^ j) * fourierCoeff (fun x => signVal (f x)) S ^ 2 := by
    have hfac := geom_sum_mul_neg (1 - 2 * δ) #S
    rw [show 1 - (1 - 2 * δ) = 2 * δ by ring] at hfac
    rw [← hfac]
    field_simp
  rw [hterm δ₂ hδ₂_pos, hterm δ₁ hδ₁]
  exact mul_le_mul_of_nonneg_right
    (sum_le_sum fun j _ => pow_le_pow_left₀ (by linarith) (by linarith) j) (sq_nonneg _)

/-- **Weighted Szarek–Fourier level-`≤ 1` bound for linear threshold functions**
[LatalaOleszkiewicz1994] [ODonnell2014]: every linear threshold function `f` (balanced or
unbalanced) satisfies `ρ / 2 ≤ W^0[f] + ρ * W^1[f]` for all `ρ ∈ [0, 1]`. -/
theorem IsPTF.le_levelWeight_zero_add_mul_levelWeight_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ρ / 2 ≤
      levelWeight 0 (fun x => signVal (f x)) + ρ * levelWeight 1 (fun x => signVal (f x)) := by
  obtain ⟨ℓ, hℓT, hpos⟩ := hf
  have hKK := expect_sq_le_two_mul_expect_abs_sq_of_mem_lowDegree_one <|
    mem_lowDegree_iff_fourierCoeff_eq_zero.2 fun S hS =>
      hℓT S fun h => (mem_filter.1 h).2.not_gt hS
  have hℓsq_pos : 0 < 𝔼 x, ℓ x ^ 2 :=
    Fintype.expect_sq_pos fun h => (hpos 0).ne' (by rw [h, Pi.zero_apply, mul_zero])
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  set b : ℝ := fourierCoeff ℓ ∅
  set a : ι → ℝ := fun i => fourierCoeff ℓ {i}
  have hsum (g : (ι → Bool) → ℝ) :
      𝔼 x, g x * ℓ x = fourierCoeff g ∅ * b + ∑ i, fourierCoeff g {i} * a i := by
    have hsplit : ({S : Finset ι | #S ≤ 1} : Finset (Finset ι)) =
        insert ∅ (univ.image fun i : ι => ({i} : Finset ι)) := by
      ext S
      simp [Nat.le_one_iff_eq_zero_or_eq_one, card_eq_one, eq_comm]
    rw [expect_mul_eq_sum_of_fourierCoeff_eq_zero hℓT g, hsplit, sum_insert (by simp),
      sum_image fun _ _ _ _ h => singleton_injective h]
  have hinner : 𝔼 x, |ℓ x| = fourierCoeff F ∅ * b + ∑ i, fourierCoeff F {i} * a i := by
    rw [expect_congr rfl fun x _ => (signVal_mul_eq_abs (fun y => (hpos y).le) x).symm, hsum F]
  have hnorm : 𝔼 x, ℓ x ^ 2 = b ^ 2 + ∑ i, a i ^ 2 := by
    simpa only [sq] using hsum ℓ
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Option ι))
    (fun o => o.elim (fourierCoeff F ∅) fun i => √ρ * fourierCoeff F {i})
    (fun o => o.elim (√ρ * b) a)
  simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, mul_pow,
    Real.sq_sqrt hρ0] at hcs
  have huv :
      fourierCoeff F ∅ * (√ρ * b) + ∑ i, √ρ * fourierCoeff F {i} * a i = √ρ * 𝔼 x, |ℓ x| := by
    rw [hinner, mul_add, mul_sum]
    exact congrArg₂ (· + ·) (by ring) (sum_congr rfl fun _ _ => by ring)
  rw [huv, mul_pow, Real.sq_sqrt hρ0, ← mul_sum, ← levelWeight_one, fourierCoeff_empty,
    ← levelWeight_zero F] at hcs
  have hW0 : 0 ≤ levelWeight 0 F + ρ * levelWeight 1 F :=
    add_nonneg (levelWeight_nonneg 0 F) (mul_nonneg hρ0 (levelWeight_nonneg 1 F))
  have hle : ρ * b ^ 2 + ∑ i, a i ^ 2 ≤ 𝔼 x, ℓ x ^ 2 := by
    rw [hnorm]
    nlinarith [sq_nonneg b]
  linarith [le_of_mul_le_mul_right (show ρ * (𝔼 x, ℓ x ^ 2) ≤
    2 * (levelWeight 0 F + ρ * levelWeight 1 F) * (𝔼 x, ℓ x ^ 2) by
    nlinarith [mul_le_mul_of_nonneg_left hle hW0]) hℓsq_pos]

/-- **Unbalanced-safe Szarek noise-sensitivity bound for linear threshold functions**
[LatalaOleszkiewicz1994] [ODonnell2014]: every linear threshold function `f` satisfies
`NS_δ[f] ≤ (1 + 2 * δ) / 4` for all `δ ∈ [0, 1 / 2]`. -/
theorem IsPTF.noiseSensitivity_le_one_add_two_mul_div_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} (hf : IsPTF 1 f) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    noiseSensitivity δ f ≤ (1 + 2 * δ) / 4 := by
  set ρ : ℝ := 1 - 2 * δ
  set F : (ι → Bool) → ℝ := fun x => signVal (f x)
  have hW_le : levelWeight 0 F + ρ * levelWeight 1 F ≤ noiseStability ρ F := by
    rw [noiseStability_eq_sum_levelWeight]
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with hcard | hcard
    · simp [hcard, levelWeight_eq_zero_of_card_lt (by omega : Fintype.card ι < 1)]
    · refine (le_of_eq
        (by rw [sum_pair (by decide : (0 : ℕ) ≠ 1), pow_zero, one_mul, pow_one])).trans
        (sum_le_sum_of_subset_of_nonneg (fun k hk => by
          simp only [mem_insert, mem_singleton, mem_range] at hk ⊢
          omega) fun k _ _ => mul_nonneg (pow_nonneg (by linarith) k) (levelWeight_nonneg k F))
  rw [noiseSensitivity_eq_noiseStability]
  linarith [(hf.le_levelWeight_zero_add_mul_levelWeight_one (ρ := ρ)
    (by linarith) (by linarith)).trans hW_le]

/-- **Sharp global Peres bound**: every linear threshold function `f` satisfies
`NS_δ[f] ≤ (5 * √7 / 16) * √δ` for all `δ ∈ [0, 1 / 2]`, sharpening the `√(3 / 2)` global constant
in `CslibFrontier.Foundations.BooleanAnalysis.Peres` [Peres2004] [LatalaOleszkiewicz1994]
[ODonnell2014]. -/
theorem IsPTF.noiseSensitivity_le_five_sqrt_seven_div_sixteen_mul {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : (ι → Bool) → Bool} (hf : IsPTF 1 f) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1 / 2) :
    noiseSensitivity δ f ≤ 5 * √7 / 16 * √δ := by
  rcases hδ0.eq_or_lt with rfl | hδ
  · simp
  rcases le_or_gt (1 / 6 : ℝ) δ with hδ6 | hδ6
  · refine (hf.noiseSensitivity_le_one_add_two_mul_div_four hδ.le hδ1).trans ?_
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [div_pow, mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7),
      Real.sq_sqrt hδ.le]
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 6 * δ - 1 by linarith)
      (show (0 : ℝ) ≤ 1 - 2 * δ by linarith)]
  · set k : ℕ := ⌊δ⁻¹⌋₊ / 2
    set c : ℕ → ℝ := fun j => ((2 * j).choose j : ℝ) / 4 ^ j
    have hk3 : 3 ≤ k := (Nat.le_div_iff_mul_le two_pos).2 <| Nat.le_floor <| by
      norm_num
      exact (le_inv_comm₀ (by norm_num) hδ).2 (by linarith)
    have h2k1_le_δ : ((2 * (k + 1) : ℕ) : ℝ)⁻¹ ≤ δ := by
      rw [inv_le_comm₀ (by positivity) hδ]
      exact (Nat.lt_floor_add_one δ⁻¹).le.trans
        (by exact_mod_cast (by omega : ⌊δ⁻¹⌋₊ + 1 ≤ 2 * (k + 1)))
    have hc_k : noiseSensitivity δ f ≤ c k := hf.noiseSensitivity_le_centralBinom_floor hδ hδ1
    have hc_k1 : noiseSensitivity δ f ≤ δ * (2 * (k : ℝ) + 1) * c k := by
      have hanti := noiseSensitivity_div_antitone f (by positivity) h2k1_le_δ hδ1
      have hinv := hf.noiseSensitivity_inv_le_centralBinom (m := 2 * (k + 1)) (by omega)
      simp only [show 2 * (k + 1) / 2 = k + 1 by omega] at hinv
      have hrec : ((2 * (k + 1) : ℕ) : ℝ) * c (k + 1) = (2 * (k : ℝ) + 1) * c k := by
        simp only [c, ← Nat.centralBinom_eq_two_mul_choose, Real.centralBinom_div_four_pow_succ]
        push_cast
        field_simp
      rw [div_inv_eq_mul, mul_comm, div_le_iff₀ hδ] at hanti
      nlinarith [mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg (α := ℝ) (2 * (k + 1)))]
    have hdk : c k * √(2 * (k : ℝ) + 1) ≤ 5 * √7 / 16 :=
      (centralBinom_div_four_pow_mul_sqrt_antitone hk3).trans_eq <| by
        simp only [Nat.cast_ofNat, show (2 * 3).choose 3 = 20 by decide]
        norm_num
        ring
    rcases le_or_gt (noiseSensitivity δ f) 0 with hns | hns
    · exact hns.trans (by positivity)
    · refine (le_of_sq_le_sq ?_ (by positivity)).trans
        (mul_le_mul_of_nonneg_right hdk (Real.sqrt_nonneg δ))
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hδ.le]
      nlinarith [mul_le_mul hc_k hc_k1 hns.le (by positivity)]

/-- **Global constant lower bound**: any universal constant `C` such that `NS_δ[f] ≤ C * √δ` for
all linear threshold functions `f` and all `δ ∈ [0, 1 / 2]` satisfies `(√2)⁻¹ ≤ C`, attained at
`δ = 1 / 2` by the 1-bit dictator [ODonnell2014]. -/
theorem inv_sqrt_two_le_of_forall_isPTF_one_noiseSensitivity_le {C : ℝ}
    (hC : ∀ (n : ℕ) (f : BooleanFunction n), IsPTF 1 f →
      ∀ δ, 0 ≤ δ → δ ≤ 1 / 2 → noiseSensitivity δ f ≤ C * √δ) :
    (√2)⁻¹ ≤ C := by
  have hd_ns : noiseSensitivity (1 / 2) (fun x : BitString 1 => false ^^ x 0) = 1 / 2 := by
    rw [noiseSensitivity_eq_noiseStability, show (1 : ℝ) - 2 * (1 / 2) = 0 by ring,
      noiseStability_zero, ← fourierCoeff_empty, fourierCoeff_signVal_xor]
    simp
  have hle := hC 1 (fun x => false ^^ x 0) (isPTF_one_xor false 0) (1 / 2) (by norm_num) le_rfl
  rw [hd_ns, one_div, Real.sqrt_inv] at hle
  refine le_of_mul_le_mul_right ?_ (inv_pos.2 (Real.sqrt_pos.2 two_pos))
  rw [← mul_inv, Real.mul_self_sqrt zero_le_two]
  exact hle

/-! ### Part C: Finite-dimension majority optimality and infinite counterexample family -/

section FiniteDimensionHelpers

private def signInt (b : Bool) : ℤ := if b then -1 else 1
private theorem signInt_cast (b : Bool) : (signInt b : ℝ) = signVal b := by
  cases b <;> norm_num [signInt]

private def b3 (a b c : Bool) : BitString 3 := Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))

private theorem b3_zero (a b c : Bool) : b3 a b c 0 = a := rfl
private theorem b3_one (a b c : Bool) : b3 a b c 1 = b := rfl
private theorem b3_two (a b c : Bool) : b3 a b c 2 = c := rfl

private theorem sum_fin_three_bool (F : BitString 3 → ℝ) :
    ∑ x : BitString 3, F x =
      F (b3 false false false) + F (b3 false false true) +
      F (b3 false true false) + F (b3 false true true) +
      F (b3 true false false) + F (b3 true false true) +
      F (b3 true true false) + F (b3 true true true) := by
  simp only [Fin.sum_univ_cons_bool, Fintype.sum_subsingleton _ Fin.elim0, b3]
  ring

private theorem forty_eight_le_monotone_three_sq
    (b0 b1 b2 b3' b4 b5 b6 b7 : Bool)
    (h1 : b0 ≤ b1) (h2 : b0 ≤ b2) (h3 : b0 ≤ b4)
    (h4 : b1 ≤ b3') (h5 : b1 ≤ b5) (h6 : b2 ≤ b3')
    (h7 : b2 ≤ b6) (h8 : b4 ≤ b5) (h9 : b4 ≤ b6)
    (h10 : b3' ≤ b7) (h11 : b5 ≤ b7) (h12 : b6 ≤ b7) :
    (48 : ℤ) ≤
      (signInt b0 + signInt b1 + signInt b2 + signInt b3' +
        signInt b4 + signInt b5 + signInt b6 + signInt b7) ^ 2 +
      (signInt b0 + signInt b1 + signInt b2 + signInt b3' -
        signInt b4 - signInt b5 - signInt b6 - signInt b7) ^ 2 +
      (signInt b0 + signInt b1 - signInt b2 - signInt b3' +
        signInt b4 + signInt b5 - signInt b6 - signInt b7) ^ 2 +
      (signInt b0 - signInt b1 + signInt b2 - signInt b3' +
        signInt b4 - signInt b5 + signInt b6 - signInt b7) ^ 2 := by
  revert b0 b1 b2 b3' b4 b5 b6 b7 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  decide

private theorem three_fourths_le_levelWeight_zero_add_one_of_monotone {h : BooleanFunction 3}
    (hh : Monotone h) :
    3 / 4 ≤ levelWeight 0 (fun x => signVal (h x)) + levelWeight 1 (fun x => signVal (h x)) := by
  have hm {a₁ b₁ c₁ a₂ b₂ c₂ : Bool} (h1 : a₁ ≤ a₂ := by decide) (h2 : b₁ ≤ b₂ := by decide)
      (h3 : c₁ ≤ c₂ := by decide) : h (b3 a₁ b₁ c₁) ≤ h (b3 a₂ b₂ c₂) :=
    hh fun i => by fin_cases i <;> assumption
  have hreal := Int.cast_le (R := ℝ).2 <| forty_eight_le_monotone_three_sq
    (h (b3 false false false)) (h (b3 false false true)) (h (b3 false true false))
    (h (b3 false true true)) (h (b3 true false false)) (h (b3 true false true))
    (h (b3 true true false)) (h (b3 true true true))
    hm hm hm hm hm hm hm hm hm hm hm hm
  simp only [Int.cast_ofNat, Int.cast_add, Int.cast_sub, Int.cast_pow, signInt_cast] at hreal
  rw [levelWeight_zero, ← fourierCoeff_empty, levelWeight_one, Fin.sum_univ_three]
  simp only [fourierCoeff_eq_sum, chi_empty, chi_singleton, mul_one, Fintype.card_fin,
    sum_fin_three_bool, b3_zero, b3_one, b3_two, signVal_false, signVal_true]
  nlinarith

private theorem expect_ite_card_filter_and_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S T : Finset ι} (hST : Disjoint S T) (a b : ℕ) :
    (𝔼 x : ι → Bool,
      if #{j ∈ S | x j = true} = a ∧ #{j ∈ T | x j = true} = b then (1 : ℝ) else 0) =
      ((#S).choose a : ℝ) / 2 ^ #S * (((#T).choose b : ℝ) / 2 ^ #T) := by
  let e := Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)
  let f : (ι → Bool) → ℝ := fun x => if #{j ∈ S | x j = true} = a then 1 else 0
  let g : (ι → Bool) → ℝ := fun x => if #{j ∈ T | x j = true} = b then 1 else 0
  let f₀ : ({j : ι // j ∈ S} → Bool) → ℝ := fun y => f (e.symm (y, fun _ => false))
  let g₀ : ({j : ι // j ∉ S} → Bool) → ℝ := fun z => g (e.symm (fun _ => false, z))
  have hf (y : {j : ι // j ∈ S} → Bool) (z : {j : ι // j ∉ S} → Bool) :
      f (e.symm (y, z)) = f₀ y :=
    congrArg (fun s => if #s = a then (1 : ℝ) else 0) <| filter_congr fun _ hj => by simp [e, hj]
  have hg (y : {j : ι // j ∈ S} → Bool) (z : {j : ι // j ∉ S} → Bool) :
      g (e.symm (y, z)) = g₀ z :=
    congrArg (fun s => if #s = b then (1 : ℝ) else 0) <|
      filter_congr fun _ hj => by simp [e, Finset.disjoint_right.1 hST hj]
  have hprod (x : ι → Bool) :
      (if #{j ∈ S | x j = true} = a ∧ #{j ∈ T | x j = true} = b then (1 : ℝ) else 0) =
        f x * g x := by
    simp only [f, g]
    split_ifs <;> simp_all
  have hsplit : (𝔼 x : ι → Bool, f x * g x) = (𝔼 x, f x) * (𝔼 x, g x) := by
    rw [← Fintype.expect_equiv e.symm (fun p => f (e.symm p) * g (e.symm p)) _ fun _ => rfl,
      ← Fintype.expect_equiv e.symm (fun p => f (e.symm p)) _ fun _ => rfl,
      ← Fintype.expect_equiv e.symm (fun p => g (e.symm p)) _ fun _ => rfl]
    simp only [Fintype.expect_prod_type, hf, hg, ← mul_expect, ← expect_mul, Fintype.expect_const]
  rw [expect_congr rfl fun x _ => hprod x, hsplit, expect_ite_card_filter_eq S a,
    expect_ite_card_filter_eq T b]

private def sumBoolFun : ∀ {n : ℕ}, (BitString n → ℤ) → ℤ
  | 0, F => F Fin.elim0
  | _ + 1, F =>
      sumBoolFun (fun y => F (Fin.cons false y)) + sumBoolFun (fun y => F (Fin.cons true y))

private theorem sum_eq_sumBoolFun : ∀ {n : ℕ} (F : BitString n → ℤ),
    ∑ x : BitString n, F x = sumBoolFun F
  | 0, F => by simp only [sumBoolFun, Fintype.sum_subsingleton _ Fin.elim0]
  | _ + 1, F => by rw [Fin.sum_univ_cons_bool, sumBoolFun, sum_eq_sumBoolFun, sum_eq_sumBoolFun]

end FiniteDimensionHelpers

/-- **Optimality of majority on 1 bit**: every unate Boolean function on 1 bit has noise
sensitivity at most that of `majority 1` for all `δ ∈ [0, 1 / 2]`. -/
theorem noiseSensitivity_le_majority_one {f : BooleanFunction 1} (hf : IsUnate f)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    noiseSensitivity δ f ≤ noiseSensitivity δ (majority 1) := by
  have _ := And.intro hf hδ1
  set ρ : ℝ := 1 - 2 * δ
  have hstab (g : BooleanFunction 1) : noiseStability ρ (fun x => signVal (g x)) =
      levelWeight 0 (fun x => signVal (g x)) + ρ * levelWeight 1 (fun x => signVal (g x)) := by
    simp [noiseStability_eq_sum_levelWeight, sum_range_succ]
  have hsum (g : BooleanFunction 1) :
      levelWeight 0 (fun x => signVal (g x)) + levelWeight 1 (fun x => signVal (g x)) = 1 := by
    simpa [sum_range_succ] using sum_levelWeight_signVal g
  have h0 : levelWeight 0 (fun x => signVal (majority 1 x)) = 0 :=
    levelWeight_signVal_majority_of_even 0 (by decide)
  rw [noiseSensitivity_eq_noiseStability, noiseSensitivity_eq_noiseStability, hstab, hstab]
  nlinarith [hsum f, hsum (majority 1), levelWeight_nonneg 0 (fun x => signVal (f x))]

/-- **Optimality of majority on 3 bits**: every unate Boolean function on 3 bits has noise
sensitivity at most that of `majority 3` for all `δ ∈ [0, 1 / 2]`. -/
theorem noiseSensitivity_le_majority_three {f : BooleanFunction 3} (hf : IsUnate f)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    noiseSensitivity δ f ≤ noiseSensitivity δ (majority 3) := by
  obtain ⟨z, hz⟩ := hf.exists_monotone_comp_add
  rw [← noiseSensitivity_comp_add δ f z, noiseSensitivity_eq_noiseStability,
    noiseSensitivity_eq_noiseStability]
  set h : BooleanFunction 3 := fun x => f (x + z)
  set ρ : ℝ := 1 - 2 * δ
  set W : ℕ → ℝ := fun j => levelWeight j (fun x => signVal (h x))
  have hM_stab : noiseStability ρ (fun x => signVal (majority 3 x)) =
      3 / 4 * ρ + 1 / 4 * ρ ^ 3 := by
    rw [noiseStability_eq_sum_levelWeight, Fintype.card_fin]
    simp only [sum_range_succ, sum_range_zero, zero_add,
      levelWeight_signVal_majority_of_even 1 (k := 0) (by decide),
      levelWeight_signVal_majority_of_even 1 (k := 2) (by decide),
      levelWeight_signVal_majority_of_odd 1 0, levelWeight_signVal_majority_of_odd 1 1]
    norm_num [Nat.choose]
    ring
  have hh_stab : noiseStability ρ (fun x => signVal (h x)) =
      W 0 + ρ * W 1 + ρ ^ 2 * W 2 + ρ ^ 3 * W 3 := by
    simp [noiseStability_eq_sum_levelWeight, sum_range_succ, W]
  have hh_sum : W 0 + W 1 + W 2 + W 3 = 1 := by
    simpa [sum_range_succ, W] using sum_levelWeight_signVal h
  have h01 : 3 / 4 ≤ W 0 + W 1 := three_fourths_le_levelWeight_zero_add_one_of_monotone hz
  have hw0 : 0 ≤ W 0 := levelWeight_nonneg 0 _
  have hw2 : 0 ≤ W 2 := levelWeight_nonneg 2 _
  have hdiff : noiseStability ρ (fun x => signVal (h x)) -
      noiseStability ρ (fun x => signVal (majority 3 x)) =
      (1 - ρ) * (W 0 + (W 0 + W 1 - 3 / 4) * ρ + (W 0 + W 1 + W 2 - 3 / 4) * ρ ^ 2) := by
    rw [hh_stab, hM_stab]
    linear_combination ρ ^ 3 * hh_sum
  have hpos : 0 ≤ W 0 + (W 0 + W 1 - 3 / 4) * ρ + (W 0 + W 1 + W 2 - 3 / 4) * ρ ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ W 0 + W 1 - 3 / 4 by linarith) (show 0 ≤ ρ by linarith),
      mul_nonneg (show 0 ≤ W 0 + W 1 + W 2 - 3 / 4 by linarith) (sq_nonneg ρ)]
  linarith [mul_nonneg (show 0 ≤ 1 - ρ by linarith) hpos]

/-- **Suboptimality of majority on even dimensions**: for every `m ≥ 1`, `majority (2 * m)` is
unbalanced (ties break toward `true`), so a dictator strictly beats it at `δ = 1 / 2`. -/
theorem noiseSensitivity_majority_even_lt_dictator {m : ℕ} (hm : 1 ≤ m) :
    noiseSensitivity (1 / 2) (majority (2 * m)) <
      noiseSensitivity (1 / 2) (fun x : BitString (2 * m) => x ⟨0, by omega⟩) := by
  have hmaj : noiseSensitivity (1 / 2) (majority (2 * m)) =
      1 / 2 - 1 / 2 * (((2 * m).choose m : ℝ) / 4 ^ m) ^ 2 := by
    rw [noiseSensitivity_eq_noiseStability, show (1 : ℝ) - 2 * (1 / 2) = 0 by ring,
      noiseStability_zero, ← fourierCoeff_empty, fourierCoeff_signVal_majority_two_mul_empty,
      neg_sq]
  have hdict : noiseSensitivity (1 / 2) (fun x : BitString (2 * m) => x ⟨0, by omega⟩) = 1 / 2 := by
    rw [show (fun x : BitString (2 * m) => x ⟨0, by omega⟩) =
        fun x => false ^^ x ⟨0, by omega⟩ from funext fun _ => (Bool.false_xor _).symm,
      noiseSensitivity_eq_noiseStability, show (1 : ℝ) - 2 * (1 / 2) = 0 by ring,
      noiseStability_zero, ← fourierCoeff_empty, fourierCoeff_signVal_xor]
    simp
  have hch : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  rw [hmaj, hdict]
  nlinarith [sq_pos_of_pos (show (0 : ℝ) < ((2 * m).choose m : ℝ) / 4 ^ m by positivity)]

/-- The odd weighted-majority counterexample on `2 * k + 3` bits:
`f_{2k+3}(x) = sgn(x₁ + x₂ + x₃ + 2 ∑_{i ≥ 4} xᵢ)` (with `false ↦ +1`, `true ↦ -1`, and `< 0`
mapped to `true`). For every `k ≥ 1`, this linear threshold function has strictly larger noise
sensitivity than `majority (2 * k + 3)` for all `δ` sufficiently close to `1 / 2`. -/
@[expose] def weightedMajorityCounterexample (k : ℕ) : BooleanFunction (2 * k + 3) :=
  fun x => decide (∑ i : Fin (2 * k + 3),
    (if i.val < 3 then (1 : ℤ) else 2) * (if x i then -1 else 1) < 0)

section CounterexampleAnalysis

private def wmcSum (k : ℕ) (x : BitString (2 * k + 3)) : ℤ :=
  ∑ i : Fin (2 * k + 3), (if i.val < 3 then (1 : ℤ) else 2) * (if x i then -1 else 1)

private def wmcHead (k : ℕ) : Finset (Fin (2 * k + 3)) := univ.filter fun j => j.val < 3
private def wmcTail (k : ℕ) : Finset (Fin (2 * k + 3)) := univ.filter fun j => ¬ j.val < 3

private theorem card_wmcHead (k : ℕ) : #(wmcHead k) = 3 := by
  rw [show wmcHead k = {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} by
    ext j
    simp only [wmcHead, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
    omega]
  simp [Fin.ext_iff]

private theorem card_wmcTail (k : ℕ) : #(wmcTail k) = 2 * k := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 * k + 3))))
    fun j : Fin (2 * k + 3) => j.val < 3
  change #(wmcHead k) + #(wmcTail k) = #(univ : Finset (Fin (2 * k + 3))) at h
  rw [card_wmcHead, card_univ, Fintype.card_fin] at h
  omega

private theorem disjoint_wmcHead_wmcTail (k : ℕ) : Disjoint (wmcHead k) (wmcTail k) :=
  disjoint_filter.2 fun _ _ h1 h2 => h2 h1

private theorem sum_signInt_eq_card_sub_two_mul {ι : Type*} (S : Finset ι) (x : ι → Bool) :
    ∑ j ∈ S, (if x j then (-1 : ℤ) else 1) = (#S : ℤ) - 2 * (#{j ∈ S | x j = true} : ℤ) := by
  have hterm (j : ι) :
      (if x j then (-1 : ℤ) else 1) = 1 - 2 * (if x j = true then (1 : ℤ) else 0) := by
    cases x j <;> norm_num
  simp only [hterm, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← mul_sum, sum_boole]

private theorem sum_wmc_head_subset {k : ℕ} {S : Finset (Fin (2 * k + 3))} (hS : S ⊆ wmcHead k)
    (x : BitString (2 * k + 3)) :
    ∑ j ∈ S, (if j.val < 3 then (1 : ℤ) else 2) * (if x j then -1 else 1) =
      (#S : ℤ) - 2 * (#{j ∈ S | x j = true} : ℤ) :=
  (sum_congr rfl fun _ hj => by simp [(mem_filter.1 (hS hj)).2]).trans
    (sum_signInt_eq_card_sub_two_mul S x)

private theorem sum_wmc_tail_subset {k : ℕ} {S : Finset (Fin (2 * k + 3))} (hS : S ⊆ wmcTail k)
    (x : BitString (2 * k + 3)) :
    ∑ j ∈ S, (if j.val < 3 then (1 : ℤ) else 2) * (if x j then -1 else 1) =
      2 * ((#S : ℤ) - 2 * (#{j ∈ S | x j = true} : ℤ)) := by
  rw [← sum_signInt_eq_card_sub_two_mul, mul_sum]
  exact sum_congr rfl fun _ hj => by simp [(mem_filter.1 (hS hj)).2]

private theorem wmcSum_ne_zero (k : ℕ) (x : BitString (2 * k + 3)) : wmcSum k x ≠ 0 := by
  have hsplit : wmcSum k x =
      (∑ i ∈ wmcHead k, (if i.val < 3 then (1 : ℤ) else 2) * (if x i then -1 else 1)) +
      (∑ i ∈ wmcTail k, (if i.val < 3 then (1 : ℤ) else 2) * (if x i then -1 else 1)) :=
    (sum_filter_add_sum_filter_not univ (fun i : Fin (2 * k + 3) => i.val < 3) _).symm
  rw [hsplit, sum_wmc_head_subset subset_rfl, sum_wmc_tail_subset subset_rfl, card_wmcHead]
  omega

private theorem isOdd_weightedMajorityCounterexample (k : ℕ) :
    IsOdd (weightedMajorityCounterexample k) := fun x => by
  have hneg : wmcSum k (x + fun _ => true) = -wmcSum k x := by
    rw [wmcSum, wmcSum, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    change _ * (if x i ^^ true then -1 else 1) = _
    cases x i <;> simp
  have hne := wmcSum_ne_zero k x
  change decide (wmcSum k (x + fun _ => true) < 0) = !decide (wmcSum k x < 0)
  rw [hneg]
  by_cases h : wmcSum k x < 0 <;> simp [h] <;> omega

private theorem levelWeight_wmc_of_even (k : ℕ) {j : ℕ} (hj : Even j) :
    levelWeight j (fun x => signVal (weightedMajorityCounterexample k x)) = 0 :=
  sum_eq_zero fun S hS => by
    rw [(isOdd_weightedMajorityCounterexample k).fourierCoeff_of_even ((mem_filter.1 hS).2 ▸ hj),
      zero_pow two_ne_zero]

private theorem derivative_signVal_wmc (k : ℕ) (i : Fin (2 * k + 3))
    (x : BitString (2 * k + 3)) :
    derivative i (fun y => signVal (weightedMajorityCounterexample k y)) x =
      if -(if i.val < 3 then (1 : ℤ) else 2) <
          (∑ j ∈ univ.erase i, (if j.val < 3 then (1 : ℤ) else 2) * (if x j then -1 else 1)) ∧
        (∑ j ∈ univ.erase i, (if j.val < 3 then (1 : ℤ) else 2) * (if x j then -1 else 1)) <
          (if i.val < 3 then (1 : ℤ) else 2)
      then 1 else 0 := by
  set w : Fin (2 * k + 3) → ℤ := fun j => if j.val < 3 then 1 else 2
  set R : ℤ := ∑ j ∈ univ.erase i, w j * (if x j then -1 else 1)
  have hupd (b : Bool) : wmcSum k (update x i b) = R + w i * (if b then -1 else 1) := by
    rw [wmcSum, ← add_sum_erase _ _ (mem_univ i), update_self, add_comm]
    exact congrArg (· + _) (sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)])
  have hne_f := hupd false ▸ wmcSum_ne_zero k (update x i false)
  have hne_t := hupd true ▸ wmcSum_ne_zero k (update x i true)
  have hwpos : 0 < w i := by
    simp only [w]
    split_ifs <;> norm_num
  rw [derivative]
  change (signVal (decide (wmcSum k (update x i false) < 0)) -
      signVal (decide (wmcSum k (update x i true) < 0))) / 2 =
    if -w i < R ∧ R < w i then 1 else 0
  rw [hupd false, hupd true]
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg] at hne_f hne_t ⊢
  simp only [signVal, decide_eq_true_eq]
  split_ifs <;> first | omega | norm_num

private theorem fourierCoeff_wmc_head (k : ℕ) {i : Fin (2 * k + 3)} (hi : i.val < 3) :
    fourierCoeff (fun x => signVal (weightedMajorityCounterexample k x)) {i} =
      (((2 * k).choose k : ℝ) / 4 ^ k) / 2 := by
  rw [fourierCoeff_singleton_eq_expect_derivative]
  have hiH : i ∈ wmcHead k := mem_filter.2 ⟨mem_univ i, hi⟩
  have hcardH : #((wmcHead k).erase i) = 2 := by rw [card_erase_of_mem hiH, card_wmcHead]
  have hdisj : Disjoint ((wmcHead k).erase i) (wmcTail k) :=
    (disjoint_wmcHead_wmcTail k).mono_left (erase_subset i _)
  have hunion : (univ : Finset (Fin (2 * k + 3))).erase i = (wmcHead k).erase i ∪ wmcTail k := by
    ext j
    simp only [mem_erase, mem_univ, and_true, true_and, mem_union, wmcHead, wmcTail, mem_filter]
    grind
  have hpt (x : BitString (2 * k + 3)) :
      derivative i (fun y => signVal (weightedMajorityCounterexample k y)) x =
        if #{j ∈ (wmcHead k).erase i | x j = true} = 1 ∧ #{j ∈ wmcTail k | x j = true} = k
        then 1 else 0 := by
    rw [derivative_signVal_wmc, ite_eq_left hi, hunion, sum_union hdisj,
      sum_wmc_head_subset (erase_subset i _), sum_wmc_tail_subset subset_rfl, hcardH, card_wmcTail]
    have ha_le : #{j ∈ (wmcHead k).erase i | x j = true} ≤ 2 :=
      (card_filter_le _ _).trans_eq hcardH
    refine if_congr ?_ rfl rfl
    omega
  simp only [hpt, expect_ite_card_filter_and_eq hdisj 1 k, hcardH, card_wmcTail,
    show (2 : ℕ).choose 1 = 2 by decide, show (2 : ℝ) ^ (2 * k) = 4 ^ k by
      rw [pow_mul]
      norm_num]
  ring

private theorem fourierCoeff_wmc_tail (k : ℕ) {i : Fin (2 * k + 3)} (hi : ¬ i.val < 3) :
    fourierCoeff (fun x => signVal (weightedMajorityCounterexample k x)) {i} =
      ((2 * k).choose k : ℝ) / 4 ^ k := by
  have hk1 : 1 ≤ k := by omega
  rw [fourierCoeff_singleton_eq_expect_derivative]
  have hiT : i ∈ wmcTail k := mem_filter.2 ⟨mem_univ i, hi⟩
  have hcardT : #((wmcTail k).erase i) = 2 * k - 1 := by rw [card_erase_of_mem hiT, card_wmcTail]
  have hdisj : Disjoint (wmcHead k) ((wmcTail k).erase i) :=
    (disjoint_wmcHead_wmcTail k).mono_right (erase_subset i _)
  have hunion : (univ : Finset (Fin (2 * k + 3))).erase i = wmcHead k ∪ (wmcTail k).erase i := by
    ext j
    simp only [mem_erase, mem_univ, and_true, true_and, mem_union, wmcHead, wmcTail, mem_filter]
    grind
  let I (a b : ℕ) (x : BitString (2 * k + 3)) : ℝ :=
    if #{j ∈ wmcHead k | x j = true} = a ∧ #{j ∈ (wmcTail k).erase i | x j = true} = b
    then 1 else 0
  have hpt (x : BitString (2 * k + 3)) :
      derivative i (fun y => signVal (weightedMajorityCounterexample k y)) x =
        I 0 k x + I 1 k x + I 2 (k - 1) x + I 3 (k - 1) x := by
    rw [derivative_signVal_wmc, ite_eq_right hi, hunion, sum_union hdisj,
      sum_wmc_head_subset subset_rfl, sum_wmc_tail_subset (erase_subset i _), card_wmcHead,
      hcardT, show ((2 * k - 1 : ℕ) : ℤ) = 2 * (k : ℤ) - 1 by omega]
    have ha_le : #{j ∈ wmcHead k | x j = true} ≤ 3 :=
      (card_filter_le _ _).trans_eq (card_wmcHead k)
    simp only [I]
    split_ifs <;> first | omega | norm_num
  simp only [hpt, I, expect_add_distrib, expect_ite_card_filter_and_eq hdisj, card_wmcHead, hcardT]
  obtain ⟨s, rfl⟩ : ∃ s, k = s + 1 := ⟨k - 1, by omega⟩
  have hsymm : (2 * s + 1).choose (s + 1) = (2 * s + 1).choose s := by
    rw [← Nat.choose_symm (by omega : s ≤ 2 * s + 1), show 2 * s + 1 - s = s + 1 by omega]
  rw [show 2 * (s + 1) - 1 = 2 * s + 1 by omega, show s + 1 - 1 = s by omega, hsymm,
    choose_two_mul_sub_one_div_pow s]
  norm_num [Nat.choose]
  ring

private theorem levelWeight_one_wmc (k : ℕ) :
    levelWeight 1 (fun x => signVal (weightedMajorityCounterexample k x)) =
      (2 * (k : ℝ) + 3 / 4) * (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2 := by
  rw [levelWeight_one, ← sum_filter_add_sum_filter_not univ fun i : Fin (2 * k + 3) => i.val < 3]
  trans (∑ _i ∈ wmcHead k, ((((2 * k).choose k : ℝ) / 4 ^ k) / 2) ^ 2) +
      ∑ _i ∈ wmcTail k, (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2
  · exact congrArg₂ (· + ·)
      (sum_congr rfl fun _ hi => by rw [fourierCoeff_wmc_head k (mem_filter.1 hi).2])
      (sum_congr rfl fun _ hi => by rw [fourierCoeff_wmc_tail k (mem_filter.1 hi).2])
  · rw [sum_const, sum_const, card_wmcHead, card_wmcTail, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

end CounterexampleAnalysis

/-- `weightedMajorityCounterexample k` is a linear threshold function (`IsPTF 1`). -/
theorem isPTF_one_weightedMajorityCounterexample (k : ℕ) :
    IsPTF 1 (weightedMajorityCounterexample k) := by
  refine isPTF_iff.2 ⟨fun x => (wmcSum k x : ℝ), fun S hS => ?_, fun x => ?_⟩
  · have heq : (fun x : BitString (2 * k + 3) => (wmcSum k x : ℝ)) =
        ∑ i : Fin (2 * k + 3), (if i.val < 3 then (1 : ℝ) else 2) • chi ℝ {i} := funext fun x => by
      simp only [wmcSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, chi_singleton,
        Int.cast_sum, Int.cast_mul]
      refine sum_congr rfl fun i _ => congrArg₂ (· * ·) (by split_ifs <;> norm_num) (signInt_cast _)
    exact fourierCoeff_eq_zero_of_mem_lowDegree (heq ▸ Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (by simpa only [card_singleton] using chi_mem_lowDegree (F := ℝ) {i}))
      hS
  · have hne := wmcSum_ne_zero k x
    change 0 < signVal (decide (wmcSum k x < 0)) * (wmcSum k x : ℝ)
    by_cases hlt : wmcSum k x < 0
    · simp only [hlt, decide_true, signVal_true, neg_one_mul, Left.neg_pos_iff]
      exact_mod_cast hlt
    · simp only [hlt, decide_false, signVal_false, one_mul]
      exact_mod_cast (by omega : 0 < wmcSum k x)

/-- **Exact degree-one Fourier weight gap between majority and `weightedMajorityCounterexample k`**:
for every `k : ℕ`,
`W^1[Maj_{2k+3}] - W^1[f_{2k+3}] = (k² / (4 (k + 1)²)) * (C(2k, k) / 4^k)²`. -/
theorem levelWeight_one_majority_sub_weightedMajorityCounterexample (k : ℕ) :
    levelWeight 1 (fun x => signVal (majority (2 * k + 3) x)) -
        levelWeight 1 (fun x => signVal (weightedMajorityCounterexample k x)) =
      (k : ℝ) ^ 2 / (4 * ((k : ℝ) + 1) ^ 2) * (((2 * k).choose k : ℝ) / 4 ^ k) ^ 2 := by
  have hmaj : levelWeight 1 (fun x => signVal (majority (2 * k + 3) x)) =
      (2 * (k : ℝ) + 3) * (((2 * (k + 1)).choose (k + 1) : ℝ) / 4 ^ (k + 1)) ^ 2 := by
    have h := levelWeight_signVal_majority_of_odd (k + 1) 0
    simp only [mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, Nat.choose_one_right,
      div_one, one_mul] at h
    convert h using 2
    push_cast
    ring
  rw [hmaj, levelWeight_one_wmc]
  simp only [← Nat.centralBinom_eq_two_mul_choose, Real.centralBinom_div_four_pow_succ]
  have : (k : ℝ) + 1 ≠ 0 := by positivity
  have : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **Exact `n = 5` noise-sensitivity difference**:
`NS_δ[f₅] - NS_δ[Maj₅] = (1 / 128) (1 - 2 δ) (1 - (1 - 2 δ)²) (1 - 5 (1 - 2 δ)²)`, which is
strictly positive for `δ ∈ ((1 - 1 / √5) / 2, 1 / 2)`. -/
theorem noiseSensitivity_weightedMajorityCounterexample_one_sub_majority (δ : ℝ) :
    noiseSensitivity δ (weightedMajorityCounterexample 1) - noiseSensitivity δ (majority 5) =
      1 / 128 * (1 - 2 * δ) * (1 - (1 - 2 * δ) ^ 2) * (1 - 5 * (1 - 2 * δ) ^ 2) := by
  let G : BitString 5 → ℝ := fun x => signVal (weightedMajorityCounterexample 1 x)
  have hG1 : levelWeight 1 G = 11 / 16 := (levelWeight_one_wmc 1).trans (by norm_num [Nat.choose])
  have hG5 : levelWeight 5 G = 1 / 16 := by
    have hfilt : (univ.filter fun S : Finset (Fin 5) => #S = 5) = {univ} := by
      ext S
      simpa using card_eq_iff_eq_univ (s := S)
    let f5 : BitString 5 → ℤ := fun x =>
      signInt (decide (signInt (x 0) + signInt (x 1) + signInt (x 2) +
        2 * signInt (x 3) + 2 * signInt (x 4) < 0)) *
        (signInt (x 0) * signInt (x 1) * signInt (x 2) * signInt (x 3) * signInt (x 4))
    have hcoeff : fourierCoeff G univ = ((sumBoolFun f5 : ℤ) : ℝ) / 32 := by
      rw [← sum_eq_sumBoolFun, fourierCoeff_eq_sum, Fintype.card_fin,
        show (2 : ℝ) ^ 5 = 32 by norm_num, Int.cast_sum]
      refine congrArg (· / 32) (sum_congr rfl fun x _ => ?_)
      simp only [G, f5, chi_eq_prod_signVal, Fin.prod_univ_five, Int.cast_mul, signInt_cast]
      congr 2
      unfold weightedMajorityCounterexample
      congr 1
      rw [Fin.sum_univ_five]
      norm_num [signInt]
    rw [levelWeight, hfilt, sum_singleton, hcoeff, div_pow, ← Int.cast_pow,
      show sumBoolFun f5 ^ 2 = 64 by decide]
    norm_num
  have hG3 : levelWeight 3 G = 1 / 4 := by
    have htot := sum_levelWeight_signVal (weightedMajorityCounterexample 1)
    simp only [Fintype.card_fin, sum_range_succ, sum_range_zero, zero_add,
      levelWeight_wmc_of_even 1 (j := 0) (by decide),
      levelWeight_wmc_of_even 1 (j := 2) (by decide),
      levelWeight_wmc_of_even 1 (j := 4) (by decide)] at htot
    linarith [hG1, hG5]
  rw [noiseSensitivity_eq_noiseStability, noiseSensitivity_eq_noiseStability,
    noiseStability_eq_sum_levelWeight, noiseStability_eq_sum_levelWeight]
  simp only [Fintype.card_fin, sum_range_succ, sum_range_zero, zero_add,
    levelWeight_wmc_of_even 1 (j := 0) (by decide),
    levelWeight_wmc_of_even 1 (j := 2) (by decide),
    levelWeight_wmc_of_even 1 (j := 4) (by decide),
    levelWeight_signVal_majority_of_even 2 (k := 0) (by decide),
    levelWeight_signVal_majority_of_even 2 (k := 2) (by decide),
    levelWeight_signVal_majority_of_even 2 (k := 4) (by decide),
    levelWeight_signVal_majority_of_odd 2 0, levelWeight_signVal_majority_of_odd 2 1,
    levelWeight_signVal_majority_of_odd 2 2]
  rw [show levelWeight 1 (fun x => signVal (weightedMajorityCounterexample 1 x)) = 11 / 16 from hG1,
    show levelWeight 3 (fun x => signVal (weightedMajorityCounterexample 1 x)) = 1 / 4 from hG3,
    show levelWeight 5 (fun x => signVal (weightedMajorityCounterexample 1 x)) = 1 / 16 from hG5]
  norm_num [Nat.choose]
  ring

/-- **Failure of majority optimality for every odd `n = 2 k + 3 ≥ 5`**:
`weightedMajorityCounterexample k` strictly beats `majority (2 * k + 3)` on a nonempty open
interval `(δ₀, 1 / 2)`. -/
theorem exists_noiseSensitivity_majority_lt_weightedMajorityCounterexample {k : ℕ} (hk : 1 ≤ k) :
    ∃ δ₀ ∈ Set.Ioo (0 : ℝ) (1 / 2),
      ∀ δ ∈ Set.Ioo δ₀ (1 / 2),
        noiseSensitivity δ (majority (2 * k + 3)) <
          noiseSensitivity δ (weightedMajorityCounterexample k) := by
  let M : BitString (2 * k + 3) → ℝ := fun x => signVal (majority (2 * k + 3) x)
  let G : BitString (2 * k + 3) → ℝ := fun x => signVal (weightedMajorityCounterexample k x)
  set Δ : ℝ := levelWeight 1 M - levelWeight 1 G
  have hΔ_pos : 0 < Δ := by
    rw [show Δ = levelWeight 1 M - levelWeight 1 G from rfl,
      levelWeight_one_majority_sub_weightedMajorityCounterexample k]
    have : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
    positivity
  set r : ℝ := min (1 / 2) (Δ / 2)
  refine ⟨(1 - r) / 2, ⟨by linarith [min_le_left (1 / 2) (Δ / 2)],
    by linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 0 < Δ / 2)]⟩, fun δ hδ => ?_⟩
  set ρ : ℝ := 1 - 2 * δ
  have hρ_pos : 0 < ρ := by linarith [hδ.2]
  have hρ_lt1 : ρ < 1 := by linarith [hδ.1, min_le_left (1 / 2) (Δ / 2)]
  have hM_ge : ρ * levelWeight 1 M ≤ noiseStability ρ M := by
    rw [noiseStability_eq_sum_levelWeight, Fintype.card_fin]
    simpa only [pow_one] using single_le_sum (f := fun j => ρ ^ j * levelWeight j M)
      (fun j _ => mul_nonneg (pow_nonneg hρ_pos.le j) (levelWeight_nonneg j M))
      (mem_range.2 (by omega : 1 < 2 * k + 3 + 1))
  have hG_le : noiseStability ρ G ≤ ρ * levelWeight 1 G + ρ ^ 3 := by
    rw [noiseStability_eq_sum_levelWeight, Fintype.card_fin,
      ← sum_range_add_sum_Ico _ (by omega : 3 ≤ 2 * k + 3 + 1)]
    have hlow : ∑ j ∈ range 3, ρ ^ j * levelWeight j G = ρ * levelWeight 1 G := by
      simp only [sum_range_succ, sum_range_zero, zero_add, G,
        levelWeight_wmc_of_even k (j := 0) (by decide),
        levelWeight_wmc_of_even k (j := 2) (by decide)]
      ring
    have htail : ∑ j ∈ Ico 3 (2 * k + 3 + 1), ρ ^ j * levelWeight j G ≤ ρ ^ 3 :=
      (sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le (mem_Ico.1 hj).1)
        (levelWeight_nonneg j G)).trans <| by
          rw [← mul_sum]
          refine (mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg (fun _ hj => mem_range.2 (mem_Ico.1 hj).2)
              fun _ _ _ => levelWeight_nonneg _ G) (pow_nonneg hρ_pos.le 3)).trans_eq ?_
          rw [show ∑ i ∈ range (2 * k + 3 + 1), levelWeight i G = 1 by
              simpa only [Fintype.card_fin] using
                sum_levelWeight_signVal (weightedMajorityCounterexample k),
            mul_one]
    linarith
  have hρ2 : ρ ^ 2 < Δ := by
    nlinarith [hδ.1, min_le_left (1 / 2) (Δ / 2), min_le_right (1 / 2) (Δ / 2)]
  rw [noiseSensitivity_eq_noiseStability, noiseSensitivity_eq_noiseStability]
  nlinarith [mul_pos hρ_pos (show 0 < Δ - ρ ^ 2 by linarith)]

private theorem mul_one_sub_mul_totalInfluence_le_noiseSensitivity {ι : Type*} [Fintype ι]
    [DecidableEq ι] (f : (ι → Bool) → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    δ * (1 - 2 * (Fintype.card ι : ℝ) * δ) * totalInfluence (fun x => signVal (f x)) ≤
      noiseSensitivity δ f := by
  rw [noiseSensitivity_eq_sum, totalInfluence_eq_sum_card_mul_fourierCoeff_sq, mul_sum]
  refine sum_le_sum fun S _ => ?_
  have hfac := geom_sum_mul_neg (1 - 2 * δ) #S
  rw [show (1 - (1 - 2 * δ) ^ #S) / 2 = δ * ∑ j ∈ range #S, (1 - 2 * δ) ^ j by
    linarith [show 1 - (1 - 2 * δ) = 2 * δ by ring]]
  have hsum : (#S : ℝ) * (1 - 2 * (Fintype.card ι : ℝ) * δ) ≤
      ∑ j ∈ range #S, (1 - 2 * δ) ^ j := by
    rw [show (#S : ℝ) * (1 - 2 * (Fintype.card ι : ℝ) * δ) =
      ∑ _j ∈ range #S, (1 - 2 * (Fintype.card ι : ℝ) * δ) by
        rw [sum_const, card_range, nsmul_eq_mul]]
    refine sum_le_sum fun j hj => ?_
    have hj_le : (j : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (mem_range.1 hj).le.trans (card_le_univ S)
    nlinarith [one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ 1 - 2 * δ by linarith) j]
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hδ0)
    (sq_nonneg (fourierCoeff (fun x => signVal (f x)) S))
  linarith

/-- **Non-existence of a universal finite-dimension LTF maximizer of noise sensitivity**: for every
odd dimension `2 * k + 3 ≥ 5`, no linear threshold function on `2 * k + 3` bits maximizes `NS_δ`
simultaneously for all `δ ∈ (0, 1 / 2)` (small `δ` forces equivalence to `majority (2 * k + 3)`,
whereas `weightedMajorityCounterexample k` beats `majority (2 * k + 3)` near `δ = 1 / 2`). -/
theorem not_exists_universal_maximizer_isPTF_one {k : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ f : BooleanFunction (2 * k + 3), IsPTF 1 f ∧
      ∀ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ g : BooleanFunction (2 * k + 3), IsPTF 1 g →
        noiseSensitivity δ g ≤ noiseSensitivity δ f := by
  rintro ⟨f, hf, hmax⟩
  have hI_le :
      totalInfluence (fun x : BitString (2 * k + 3) => signVal (majority (2 * k + 3) x)) ≤
        totalInfluence (fun x : BitString (2 * k + 3) => signVal (f x)) := by
    by_contra hlt
    push Not at hlt
    set IM := totalInfluence (fun x : BitString (2 * k + 3) => signVal (majority (2 * k + 3) x))
    set IF := totalInfluence (fun x : BitString (2 * k + 3) => signVal (f x))
    have hIM_pos : 0 < IM := by
      dsimp only [IM]
      rw [totalInfluence_majority_eq_card_mul_centralBinom]
      have := Nat.choose_pos (show (2 * k + 3) / 2 ≤ 2 * ((2 * k + 3) / 2) by omega)
      positivity
    set δ : ℝ := min (1 / 4) ((IM - IF) / (4 * ((2 * k + 3 : ℕ) : ℝ) * IM))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hδ_lt_half : δ < 1 / 2 := (min_le_left _ _).trans_lt (by norm_num)
    have h1 := mul_one_sub_mul_totalInfluence_le_noiseSensitivity (majority (2 * k + 3))
      hδ_pos.le hδ_lt_half.le
    rw [Fintype.card_fin] at h1
    have h2 := hmax δ ⟨hδ_pos, hδ_lt_half⟩ (majority (2 * k + 3))
      (isPTF_one_threshold (2 * k + 3) ((2 * k + 3 + 1) / 2))
    have h3 := noiseSensitivity_le_mul_totalInfluence (by linarith : δ ≤ 1) f
    have h5 : (1 - 2 * ((2 * k + 3 : ℕ) : ℝ) * δ) * IM ≤ IF :=
      le_of_mul_le_mul_left (by linarith) hδ_pos
    have h6 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((2 * k + 3 : ℕ) : ℝ) * IM)).1
      (min_le_right _ _ : δ ≤ _)
    nlinarith
  obtain ⟨z, hz⟩ := hf.isUnate.exists_monotone_comp_add
  have hh_eq_maj : (fun x => f (x + z)) = majority (2 * k + 3) :=
    (sum_fourierCoeff_singleton_eq_majority_iff ⟨k + 1, by omega⟩ _).1 <| by
      rw [← totalInfluence_eq_sum_fourierCoeff_singleton_of_monotone hz,
        ← totalInfluence_eq_sum_fourierCoeff_singleton_of_monotone monotone_majority]
      exact le_antisymm (totalInfluence_le_majority_of_monotone hz)
        ((totalInfluence_comp_add f z).symm ▸ hI_le)
  obtain ⟨δ₀, hδ₀, hlt⟩ := exists_noiseSensitivity_majority_lt_weightedMajorityCounterexample hk
  have hle_f := hmax ((δ₀ + 1 / 2) / 2) ⟨by linarith [hδ₀.1, hδ₀.2], by linarith [hδ₀.2]⟩
    (weightedMajorityCounterexample k) (isPTF_one_weightedMajorityCounterexample k)
  rw [← noiseSensitivity_comp_add _ f z, hh_eq_maj] at hle_f
  linarith [hlt ((δ₀ + 1 / 2) / 2) ⟨by linarith [hδ₀.2], by linarith [hδ₀.2]⟩]

end Cslib.BitString
