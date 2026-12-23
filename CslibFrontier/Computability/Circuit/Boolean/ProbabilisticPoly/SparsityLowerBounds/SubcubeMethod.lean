/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.ProbabilisticPoly.SparsityLowerBounds.Basic
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Foundations.BooleanAnalysis.LowDegree.SchwartzZippel
import CslibFrontier.Foundations.Combinatorics.SmallSubsets
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared subcube restriction and averaging infrastructure for sparsity lower bounds

Internal proof infrastructure shared by the `AND_m`, `DISJ_n`, and `COMP_n` probabilistic
polynomial lower bounds of [AlmanChattopadhyayWilliams2025]:

1. **Restriction degree bounds:** `eval_restrict_mem_lowDegree` bounds the Boolean multilinear
   degree of an `MvPolynomial` restricted along a map fixing coordinates outside a live set to
   constants (or zero) and assigning each live coordinate an affine function of a single bit.
2. **Uniform `k`-subset shrinkage combinatorics:** `card_powersetCard_inter_ge_le`,
   `card_powersetCard_subset_le`, and the Stirling-free bound `choose_le_pow_of_three_mul_le`.
3. **Subcube Schwartz–Zippel and averaging:** `sum_err_ge_two_pow_sub_of_lowDegree`,
   `sum_subcube_errInd_le`, and scaling helpers connecting subcube error mass to worst-case error.
4. **Asymptotic parameter arithmetic:** `floor_half_ge_third`, `term1_exp_le_quarter`, and
   `sparsity_le_mul_rpow_r` used to turn finite tradeoffs into exponential lower bounds.

## Implementation notes

* This module is imported privately by `AndLowerBound` and `DisjCompLowerBounds` and is not
  re-exported by the top-level `SparsityLowerBounds` umbrella, keeping internal combinatorial
  and scaling helpers out of the public lower-bound API.
* All Schwartz–Zippel lower bounds work over an arbitrary commutative ring `R` via
  `Cslib.BitString.card_ne_zero_ge_of_mem_lowDegree`, requiring no field or domain assumptions.

## References

* [J. Alman, A. Chattopadhyay, and R. R. Williams, *Sparsity Lower Bounds for Probabilistic
  Polynomials*][AlmanChattopadhyayWilliams2025]
-/

public section

namespace Cslib.Circuits.Boolean.ProbabilisticPoly

open Finset BitString MvPolynomial

section RestrictionDegree

variable {R : Type*} [CommRing R]

/-- A univariate affine function of a single bit coordinate lies in `BitString.lowDegree R τ 1`,
and any nonnegative power of it remains in `BitString.lowDegree R τ 1`. -/
private theorem affine_bit_pow_mem_lowDegree {τ : Type*} (c₀ c₁ : R) (j : τ) (k : ℕ) :
    (fun z : τ → Bool => (encodeBit c₀ c₁ (z j)) ^ k) ∈ lowDegree R τ 1 := by
  have hfun : (fun z : τ → Bool => (encodeBit c₀ c₁ (z j)) ^ k) =
      (fun _ => c₀ ^ k) + (c₁ ^ k - c₀ ^ k) • (fun z => bitVal R (z j)) := by
    funext z
    cases hz : z j <;> simp [hz, encodeBit]
  rw [hfun]
  exact Submodule.add_mem _ (const_mem_lowDegree 1 (c₀ ^ k))
    (Submodule.smul_mem _ _ (bitVal_mem_lowDegree j))

/-- Evaluating a single `MvPolynomial` monomial `α` along a coordinate restriction where every
variable outside `live` is constant and every variable in `live` is an affine function of a single
coordinate of `τ` produces a function in `BitString.lowDegree R τ #(α.support ∩ live)`. -/
private theorem eval_monomial_restrict_mem_lowDegree {σ τ : Type*} [DecidableEq σ]
    (g : σ → (τ → Bool) → R) (live : Finset σ)
    (hconst : ∀ v ∉ live, ∃ c : R, g v = fun _ => c)
    (hlive : ∀ v ∈ live, ∃ (c₀ c₁ : R) (j : τ), g v = fun z => encodeBit c₀ c₁ (z j))
    (α : σ →₀ ℕ) :
    (fun z : τ → Bool => ∏ v ∈ α.support, (g v z) ^ (α v)) ∈
      lowDegree R τ #(α.support ∩ live) := by
  -- Split the monomial product into constant coordinates (`α.support \ live`) and live coordinates.
  have hsplit : (fun z : τ → Bool => ∏ v ∈ α.support, (g v z) ^ (α v)) =
      (fun z => ∏ v ∈ α.support \ live, (g v z) ^ (α v)) *
        (fun z => ∏ v ∈ α.support ∩ live, (g v z) ^ (α v)) := by
    funext z
    simp only [Pi.mul_apply]
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter α.support live), Finset.sdiff_union_inter]
  rw [hsplit]
  have h0 : (fun z : τ → Bool => ∏ v ∈ α.support \ live, (g v z) ^ (α v)) ∈ lowDegree R τ 0 := by
    have hprod : (fun z : τ → Bool => ∏ v ∈ α.support \ live, (g v z) ^ (α v)) =
        ∏ v ∈ α.support \ live, (fun z => (g v z) ^ (α v)) := by
      funext z
      simp only [Finset.prod_apply]
    rw [hprod]
    have hmem := prod_mem_lowDegree (R := R) (ι := τ) (α.support \ live) (a := 0)
      (f := fun v z => (g v z) ^ (α v)) fun v hv => by
        obtain ⟨c, hc⟩ := hconst v (mem_sdiff.1 hv).2
        rw [hc]
        exact const_mem_lowDegree 0 (c ^ α v)
    simpa only [mul_zero] using hmem
  have h1 : (fun z : τ → Bool => ∏ v ∈ α.support ∩ live, (g v z) ^ (α v)) ∈
      lowDegree R τ #(α.support ∩ live) := by
    have hprod : (fun z : τ → Bool => ∏ v ∈ α.support ∩ live, (g v z) ^ (α v)) =
        ∏ v ∈ α.support ∩ live, (fun z => (g v z) ^ (α v)) := by
      funext z
      simp only [Finset.prod_apply]
    rw [hprod]
    have hmem := prod_mem_lowDegree (R := R) (ι := τ) (α.support ∩ live) (a := 1)
      (f := fun v z => (g v z) ^ (α v)) fun v hv => by
        obtain ⟨c₀, c₁, j, hj⟩ := hlive v (mem_inter.1 hv).2
        rw [hj]
        exact affine_bit_pow_mem_lowDegree c₀ c₁ j (α v)
    simpa only [mul_one] using hmem
  simpa only [zero_add] using mul_mem_lowDegree h0 h1

/-- If every monomial `α ∈ p.support` either vanishes under `g` or has at most `d` variables in
`live`, then evaluating `p` at `g · z` lies in `BitString.lowDegree R τ d`. -/
theorem eval_restrict_mem_lowDegree {σ τ : Type*} [DecidableEq σ]
    (p : MvPolynomial σ R) (g : σ → (τ → Bool) → R) (live : Finset σ)
    (hconst : ∀ v ∉ live, ∃ c : R, g v = fun _ => c)
    (hlive : ∀ v ∈ live, ∃ (c₀ c₁ : R) (j : τ), g v = fun z => encodeBit c₀ c₁ (z j))
    (d : ℕ)
    (hdeg : ∀ α ∈ p.support,
      (∃ v ∈ α.support, ∀ z, g v z = 0) ∨ #(α.support ∩ live) ≤ d) :
    (fun z : τ → Bool => MvPolynomial.eval (fun v => g v z) p) ∈ lowDegree R τ d := by
  have heq : (fun z : τ → Bool => MvPolynomial.eval (fun v => g v z) p) =
      ∑ α ∈ p.support, p.coeff α • (fun z => ∏ v ∈ α.support, (g v z) ^ (α v)) := by
    funext z
    rw [MvPolynomial.eval_eq]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [heq]
  refine sum_mem_lowDegree p.support fun α hα => Submodule.smul_mem _ _ ?_
  rcases hdeg α hα with ⟨v, hv, hv0⟩ | hle
  · have hzero : (fun z : τ → Bool => ∏ w ∈ α.support, (g w z) ^ (α w)) = fun _ => 0 := by
      funext z
      refine Finset.prod_eq_zero hv ?_
      rw [hv0 z]
      exact zero_pow (Finsupp.mem_support_iff.1 hv)
    rw [hzero]
    exact const_mem_lowDegree d 0
  · exact lowDegree_mono hle (eval_monomial_restrict_mem_lowDegree g live hconst hlive α)

end RestrictionDegree

section SubsetCombinatorics

/-- Exact binomial ratio inequality in `ℕ`:
`Nat.choose (m - r) (k - r) * m ^ r ≤ k ^ r * Nat.choose m k` for all `r ≤ k ≤ m`. -/
private theorem choose_sub_mul_pow_le (m k r : ℕ) (hrk : r ≤ k) (hkm : k ≤ m) :
    Nat.choose (m - r) (k - r) * m ^ r ≤ k ^ r * Nat.choose m k := by
  have hdesc := Nat.descFactorial_mul_pow_le hkm r
  have hid : Nat.choose (m - r) (k - r) * m.descFactorial r =
      Nat.choose m k * k.descFactorial r := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    calc (m - r).choose (k - r) * (r.factorial * m.choose r)
        = r.factorial * (m.choose r * (m - r).choose (k - r)) := by ring
      _ = r.factorial * (m.choose k * k.choose r) := by rw [← Nat.choose_mul hrk]
      _ = m.choose k * (r.factorial * k.choose r) := by ring
  have hmul : m.descFactorial r * (Nat.choose (m - r) (k - r) * m ^ r) ≤
      m.descFactorial r * (k ^ r * Nat.choose m k) := by
    calc m.descFactorial r * (Nat.choose (m - r) (k - r) * m ^ r)
        = (Nat.choose (m - r) (k - r) * m.descFactorial r) * m ^ r := by ring
      _ = Nat.choose m k * (k.descFactorial r * m ^ r) := by
          rw [hid]
          ring
      _ ≤ Nat.choose m k * (k ^ r * m.descFactorial r) := Nat.mul_le_mul_left _ hdesc
      _ = m.descFactorial r * (k ^ r * Nat.choose m k) := by ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.descFactorial_pos.mpr (by omega))

/-- Uniform `k`-subset intersection bound: the number of `k`-subsets `A ⊆ Fin m` meeting `V` in at
least `r` elements satisfies
`#{A | r ≤ #(V ∩ A)} * m ^ r ≤ Nat.choose (#V) r * k ^ r * Nat.choose m k`. -/
theorem card_powersetCard_inter_ge_le {m k r : ℕ} (V : Finset (Fin m)) :
    #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => r ≤ #(V ∩ A)) * m ^ r ≤
      Nat.choose (#V) r * k ^ r * Nat.choose m k := by
  by_cases hkm : k ≤ m
  swap
  · have hemp : (univ : Finset (Fin m)).powersetCard k = ∅ :=
      Finset.powersetCard_eq_empty.2 (by simpa using Nat.lt_of_not_ge hkm)
    simp [hemp]
  by_cases hrk : r ≤ k
  swap
  · have hemp : ((univ : Finset (Fin m)).powersetCard k |>.filter fun A => r ≤ #(V ∩ A)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A hA
      have hcard : #A = k := (mem_powersetCard.1 hA).2
      have hle : #(V ∩ A) ≤ #A := Finset.card_le_card inter_subset_right
      omega
    simp [hemp]
  have hcount :
      #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => r ≤ #(V ∩ A)) ≤
        ∑ T ∈ V.powersetCard r,
          #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => T ⊆ A) := by
    have hsub :
        ((univ : Finset (Fin m)).powersetCard k |>.filter fun A => r ≤ #(V ∩ A)) ⊆
          (V.powersetCard r).biUnion fun T =>
            ((univ : Finset (Fin m)).powersetCard k |>.filter fun A => T ⊆ A) := by
      intro A hA
      simp only [mem_filter, mem_biUnion, mem_powersetCard] at hA ⊢
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hA.2
      exact ⟨T, ⟨hTsub.trans inter_subset_left, hTcard⟩, hA.1, hTsub.trans inter_subset_right⟩
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hsum :
      ∑ T ∈ V.powersetCard r,
          #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => T ⊆ A) =
        Nat.choose (#V) r * Nat.choose (m - r) (k - r) := by
    calc ∑ T ∈ V.powersetCard r,
            #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => T ⊆ A)
        = ∑ _T ∈ V.powersetCard r, Nat.choose (m - r) (k - r) := by
          refine Finset.sum_congr rfl fun T hT => ?_
          have hcard : #T = r := (mem_powersetCard.1 hT).2
          rw [Finset.card_powersetCard_filter_subset (subset_univ T) (hcard.le.trans hrk),
            Finset.card_univ, Fintype.card_fin, hcard]
      _ = Nat.choose (#V) r * Nat.choose (m - r) (k - r) := by
          rw [Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  calc #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => r ≤ #(V ∩ A)) * m ^ r
      ≤ (Nat.choose (#V) r * Nat.choose (m - r) (k - r)) * m ^ r :=
        Nat.mul_le_mul_right _ (hsum ▸ hcount)
    _ = Nat.choose (#V) r * (Nat.choose (m - r) (k - r) * m ^ r) := by ring
    _ ≤ Nat.choose (#V) r * (k ^ r * Nat.choose m k) :=
        Nat.mul_le_mul_left _ (choose_sub_mul_pow_le m k r hrk hkm)
    _ = Nat.choose (#V) r * k ^ r * Nat.choose m k := by ring

/-- Uniform `k`-subset containment bound: if `r ≤ #V`, the number of `k`-subsets `A ⊆ Fin m`
containing `V` satisfies `#{A | V ⊆ A} * m ^ r ≤ k ^ r * Nat.choose m k`. -/
theorem card_powersetCard_subset_le {m k r : ℕ} (V : Finset (Fin m))
    (hrV : r ≤ #V) :
    #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => V ⊆ A) * m ^ r ≤
      k ^ r * Nat.choose m k := by
  by_cases hkm : k ≤ m
  swap
  · have hemp : (univ : Finset (Fin m)).powersetCard k = ∅ :=
      Finset.powersetCard_eq_empty.2 (by simpa using Nat.lt_of_not_ge hkm)
    simp [hemp]
  by_cases hrk : r ≤ k
  swap
  · have hemp : ((univ : Finset (Fin m)).powersetCard k |>.filter fun A => V ⊆ A) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro A hA hsub
      have hcard : #A = k := (mem_powersetCard.1 hA).2
      have hle : #V ≤ #A := Finset.card_le_card hsub
      omega
    simp [hemp]
  obtain ⟨T, hTV, hTcard⟩ := Finset.exists_subset_card_eq hrV
  have hle :
      #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => V ⊆ A) ≤
        #((univ : Finset (Fin m)).powersetCard k |>.filter fun A => T ⊆ A) :=
    Finset.card_le_card fun A hA => by
      simp only [mem_filter] at hA ⊢
      exact ⟨hA.1, hTV.trans hA.2⟩
  rw [Finset.card_powersetCard_filter_subset (subset_univ T) (hTcard.le.trans hrk),
    Finset.card_univ, Fintype.card_fin, hTcard] at hle
  exact (Nat.mul_le_mul_right _ hle).trans (choose_sub_mul_pow_le m k r hrk hkm)

/-- Elementary Stirling-free upper bound `(Nat.choose D r : ℝ) * r ^ r ≤ (3 * D) ^ r`. -/
private theorem choose_mul_pow_le_three_pow (D r : ℕ) :
    (Nat.choose D r : ℝ) * (r : ℝ) ^ r ≤ (3 * (D : ℝ)) ^ r := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos r)
  have hdesc : (Nat.factorial r : ℝ) * (Nat.choose D r : ℝ) ≤ (D : ℝ) ^ r := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose D r).symm.le.trans
      (Nat.descFactorial_le_pow D r)
  have hexp : (r : ℝ) ^ r / (Nat.factorial r : ℝ) ≤ (3 : ℝ) ^ r := by
    have hr_nn : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    exact (Real.pow_div_factorial_le_exp (r : ℝ) hr_nn r).trans
      (by real_log [show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]])
  calc (Nat.choose D r : ℝ) * (r : ℝ) ^ r
      = ((Nat.factorial r : ℝ) * (Nat.choose D r : ℝ)) * ((r : ℝ) ^ r / (Nat.factorial r : ℝ)) := by
        field_simp [hfac_pos.ne']
    _ ≤ (D : ℝ) ^ r * (3 : ℝ) ^ r :=
        mul_le_mul hdesc hexp (by positivity) (by positivity)
    _ = (3 * (D : ℝ)) ^ r := by rw [← mul_pow, mul_comm]

/-- Stirling-free binomial bound: if `3 * D ≤ B * r`, then `(Nat.choose D r : ℝ) ≤ B ^ r`. -/
theorem choose_le_pow_of_three_mul_le {D r : ℕ} {B : ℝ}
    (hDB : 3 * (D : ℝ) ≤ B * (r : ℝ)) :
    (Nat.choose D r : ℝ) ≤ B ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 hr
  have hmul : (Nat.choose D r : ℝ) * (r : ℝ) ^ r ≤ B ^ r * (r : ℝ) ^ r :=
    (choose_mul_pow_le_three_pow D r).trans
      ((pow_le_pow_left₀ (by positivity) hDB r).trans_eq (mul_pow B (r : ℝ) r))
  exact le_of_mul_le_mul_right hmul (pow_pos hr_pos r)

end SubsetCombinatorics

section SubcubeAveraging

variable {R : Type*} [CommRing R]

/-- Shared Schwartz–Zippel error lower bound on a `k`-dimensional subcube `ι → Bool`: if
`Q ∈ lowDegree R ι (r - 1)` is nonzero at `z₀`, and every `z ≠ z₀` with `Q z ≠ 0` satisfies
`err z = 1`, then `2 ^ (k - r) ≤ ∑ z, err z`. -/
theorem sum_err_ge_two_pow_sub_of_lowDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k r : ℕ} (hcard : Fintype.card ι = k) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    {Q : (ι → Bool) → R} (hQ : Q ∈ lowDegree R ι (r - 1))
    {z₀ : ι → Bool} (hQz₀ : Q z₀ ≠ 0)
    {err : (ι → Bool) → ℝ} (herr01 : ∀ z, err z = 0 ∨ err z = 1)
    (herr_of : ∀ z, z ≠ z₀ → Q z ≠ 0 → err z = 1) :
    (2 : ℝ) ^ (k - r) ≤ ∑ z : ι → Bool, err z := by
  classical
  have hsz : 2 ^ (k - (r - 1)) ≤ #(univ.filter fun z : ι → Bool => Q z ≠ 0) := by
    have h := card_ne_zero_ge_of_mem_lowDegree hQ ⟨z₀, hQz₀⟩
    rw [hcard] at h
    convert h
  have hsub :
      ((univ.filter fun z : ι → Bool => Q z ≠ 0).erase z₀) ⊆
        (univ.filter fun z : ι → Bool => err z = 1) := by
    intro z hz
    rcases mem_erase.1 hz with ⟨hz_ne, hz_filt⟩
    exact mem_filter.2 ⟨mem_univ _, herr_of z hz_ne (mem_filter.1 hz_filt).2⟩
  have h1 : 2 ^ (k - r) + 1 ≤ 2 ^ (k - (r - 1)) := by
    have hexp : k - (r - 1) = (k - r) + 1 := by omega
    rw [hexp, pow_succ]
    have hpos : 1 ≤ 2 ^ (k - r) := Nat.one_le_two_pow
    omega
  have h2 := Finset.card_sub_one_le_card_erase
    (s := univ.filter fun z : ι → Bool => Q z ≠ 0) (a := z₀)
  have hcard_err : 2 ^ (k - r) ≤ #(univ.filter fun z : ι → Bool => err z = 1) := by
    have h3 : 2 ^ (k - r) ≤ #((univ.filter fun z : ι → Bool => Q z ≠ 0).erase z₀) := by omega
    exact h3.trans (Finset.card_le_card hsub)
  have hsum_eq : ∑ z : ι → Bool, err z = (#(univ.filter fun z : ι → Bool => err z = 1) : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rcases herr01 z with h0 | h1
    · rw [h0, ite_eq_right (by norm_num), Nat.cast_zero]
    · rw [h1, ite_eq_left rfl, Nat.cast_one]
  rw [hsum_eq]
  exact_mod_cast hcard_err

/-- Shared subcube average-error upper bound: for any family `lift` of `k`-subcubes, summing the
error indicator of `P` over `A ∈ powersetCard k`, `z : A → Bool`, and `ω : P.Seed` is at most
`#subs * 2 ^ k * ε`. -/
theorem sum_subcube_errInd_le {σ : Type*} {a b : R} {f : (σ → Bool) → Bool}
    {m k : ℕ} {ε : ℝ} (P : ProbPoly R σ) (herr : P.ComputesWithError a b f ε)
    (lift : (A : Finset (Fin m)) → (A → Bool) → (σ → Bool)) :
    open Classical in
    ∑ A ∈ (univ : Finset (Fin m)).powersetCard k, ∑ z : A → Bool, ∑ ω : P.Seed,
      P.weight ω *
        (if MvPolynomial.eval (encodeBits a b (lift A z)) (P.poly ω) = encodeBit a b (f (lift A z))
          then (0 : ℝ) else 1) ≤
      (#((univ : Finset (Fin m)).powersetCard k) : ℝ) * (2 : ℝ) ^ k * ε := by
  classical
  calc ∑ A ∈ (univ : Finset (Fin m)).powersetCard k, ∑ z : A → Bool, ∑ ω : P.Seed,
          P.weight ω *
            (if MvPolynomial.eval (encodeBits a b (lift A z)) (P.poly ω) =
                encodeBit a b (f (lift A z)) then (0 : ℝ) else 1)
      = ∑ A ∈ (univ : Finset (Fin m)).powersetCard k, ∑ z : A → Bool,
          P.errorProb a b f (lift A z) := by
        refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun z _ => ?_
        simp only [ProbPoly.errorProb]
        refine Finset.sum_congr rfl fun ω _ => by split_ifs <;> ring
    _ ≤ ∑ _A ∈ (univ : Finset (Fin m)).powersetCard k, ∑ _z : _ → Bool, ε :=
        Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun z _ => herr (lift A z)
    _ = ∑ _A ∈ (univ : Finset (Fin m)).powersetCard k, (2 : ℝ) ^ k * ε := by
        refine Finset.sum_congr rfl fun A hA => ?_
        have hcardA : #A = k := (mem_powersetCard.1 hA).2
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_coe, hcardA, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    _ = (#((univ : Finset (Fin m)).powersetCard k) : ℝ) * (2 : ℝ) ^ k * ε := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Real cardinality of the family of `k`-element subsets of `Fin n`. -/
theorem card_powersetCard_fin_real (n k : ℕ) :
    (#((univ : Finset (Fin n)).powersetCard k) : ℝ) = (Nat.choose n k : ℝ) := by
  simp only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Positivity of the real count of `k`-element subsets of `Fin n` when `k ≤ n`. -/
theorem card_powersetCard_fin_pos {n k : ℕ} (hkn : k ≤ n) :
    (0 : ℝ) < (#((univ : Finset (Fin n)).powersetCard k) : ℝ) := by
  rw [card_powersetCard_fin_real]
  exact Nat.cast_pos.2 (Nat.choose_pos hkn)

/-- Constant sum over `BitString n` in `ℝ`. -/
theorem sum_const_bitString (n : ℕ) (c : ℝ) :
    ∑ _x : BitString n, c = (2 : ℝ) ^ n * c := by
  simp [Finset.sum_const]

/-- Rewriting a weighted failure indicator sum as weight times the count of failing elements. -/
theorem sum_ite_not_eq_mul_card_filter {α : Type*} (s : Finset α) (w : ℝ)
    (p : α → Prop) [DecidablePred p] :
    ∑ a ∈ s, (if p a then (0 : ℝ) else w) = w * (#(s.filter fun a => ¬ p a) : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by
    split_ifs <;> simp

/-- Interchange a weighted outer sum with an inner sum over a finite type. -/
theorem sum_weight_mul_sum_comm {α β : Type*} [Fintype β] (s : Finset α)
    (w : α → ℝ) (g : α → β → ℝ) :
    ∑ a ∈ s, w a * ∑ b : β, g a b = ∑ b : β, ∑ a ∈ s, w a * g a b := by
  calc ∑ a ∈ s, w a * ∑ b : β, g a b
      = ∑ a ∈ s, ∑ b : β, w a * g a b := Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
    _ = ∑ b : β, ∑ a ∈ s, w a * g a b := Finset.sum_comm

/-- Divide `c * m ^ r ≤ A * k ^ r * s` by `m ^ r > 0`. -/
theorem real_le_mul_div_pow {c A k m s : ℝ} {r : ℕ} (hm : 0 < m)
    (h : c * m ^ r ≤ A * k ^ r * s) :
    c ≤ A * (k / m) ^ r * s := by
  have hmr_pos : (0 : ℝ) < m ^ r := pow_pos hm r
  rw [div_pow]
  calc c = c * m ^ r / m ^ r := by field_simp [hmr_pos.ne']
    _ ≤ A * k ^ r * s / m ^ r := div_le_div_of_nonneg_right h hmr_pos.le
    _ = A * (k ^ r / m ^ r) * s := by ring

/-- Cancel `M * 2 ^ (k - r)` from a subcube averaging inequality
`M * lhs * 2 ^ (k - r) ≤ M * 2 ^ k * ε`. -/
theorem div_pow_le_of_subcube_lb {M lhs ε : ℝ} {k r : ℕ} (hM : 0 < M) (hrk : r ≤ k)
    (hlow : M * lhs * (2 : ℝ) ^ (k - r) ≤ M * (2 : ℝ) ^ k * ε) :
    lhs ≤ (2 : ℝ) ^ r * ε := by
  have hpow_split : (2 : ℝ) ^ k = (2 : ℝ) ^ r * (2 : ℝ) ^ (k - r) := by
    rw [← pow_add, Nat.add_sub_of_le hrk]
  refine le_of_mul_le_mul_right ?_ (mul_pos hM (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k - r)))
  calc lhs * (M * (2 : ℝ) ^ (k - r)) = M * lhs * (2 : ℝ) ^ (k - r) := by ring
    _ ≤ M * (2 : ℝ) ^ k * ε := hlow
    _ = (2 : ℝ) ^ r * ε * (M * (2 : ℝ) ^ (k - r)) := by
        rw [hpow_split]
        ring

end SubcubeAveraging

section AsymptoticHelpers

/-- Lower bound `e * n / (3 * c) ≤ ⌊e * n / (2 * c)⌋₊` whenever `9 ≤ e * n / (2 * c)`. -/
theorem floor_half_ge_third {e n c : ℝ} (hge : 9 ≤ e * n / (2 * c)) :
    e * n / (3 * c) ≤ (⌊e * n / (2 * c)⌋₊ : ℝ) := by
  have hfl : e * n / (2 * c) - 1 < (⌊e * n / (2 * c)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
  have h3 : e * n / (3 * c) = e * n / (2 * c) - e * n / (6 * c) := by ring
  have h6 : e * n / (6 * c) = (e * n / (2 * c)) / 3 := by ring
  linarith

/-- Shared error-term bound `((2 : ℝ) ^ r + 1) * ε ≤ 1 / 4` when `r ≤ e * n / (2 * c)`,
`8 * F ≤ 2 ^ r`, and `ε ≤ F / 2 ^ (e * n / c)`. -/
theorem term1_exp_le_quarter {r : ℕ} {e n c F ε : ℝ}
    (hr_upper : (r : ℝ) ≤ e * n / (2 * c))
    (h2r_ge : 8 * F ≤ (2 : ℝ) ^ r)
    (hε_le : ε ≤ F / (2 : ℝ) ^ (e * n / c)) :
    ((2 : ℝ) ^ r + 1) * ε ≤ 1 / 4 := by
  rcases le_or_gt ε 0 with hε0 | hε_pos
  · have hmul : ((2 : ℝ) ^ r + 1) * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hε0
    linarith
  have hF_pos : 0 < F := by
    by_contra hF
    push Not at hF
    have : ε ≤ 0 := hε_le.trans (div_nonpos_of_nonpos_of_nonneg hF (by positivity))
    linarith
  have h1 : (2 : ℝ) ^ r + 1 ≤ 2 * (2 : ℝ) ^ r := by
    linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := r)]
  have hr2 : e * n / (2 * c) = e * n / c / 2 := by ring
  exact (mul_le_mul_of_nonneg_right h1 hε_pos.le).trans (by real_log [h2r_ge, hε_le])

/-- Shared sparsity bound `S ≤ F * ((2 : ℝ) ^ (3 * d / e)) ^ r` from `S ≤ F * 2 ^ (d * n / c)`
and `e * n / (3 * c) ≤ r`. -/
theorem sparsity_le_mul_rpow_r {S r : ℕ} {d e n c F : ℝ}
    (hd : 0 < d) (he : 0 < e) (hc : 0 < c) (hF0 : 0 ≤ F)
    (hS_le : (S : ℝ) ≤ F * (2 : ℝ) ^ (d * n / c))
    (hr_lower : e * n / (3 * c) ≤ (r : ℝ)) :
    (S : ℝ) ≤ F * ((2 : ℝ) ^ (3 * d / e)) ^ r := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  refine hS_le.trans ?_
  gcongr
  · norm_num
  · calc d * n / c = (3 * d / e) * (e * n / (3 * c)) := by field_simp [he.ne', hc.ne']
      _ ≤ (3 * d / e) * (r : ℝ) := mul_le_mul_of_nonneg_left hr_lower (by positivity)

/-- Lift `(S : ℝ) ≤ a * 2 ^ (d * n / c)` to `(S : ℝ) ≤ max 1 a * 2 ^ (max 1 d * n / c)`
without sign side-conditions on `a` or `d`. -/
theorem sparsity_le_max_one_rpow {S : ℕ} {a d n c : ℝ} (hn : 0 ≤ n) (hc : 0 < c)
    (hS : (S : ℝ) ≤ a * (2 : ℝ) ^ (d * n / c)) :
    (S : ℝ) ≤ max 1 a * (2 : ℝ) ^ (max 1 d * n / c) := by
  have h1 : (S : ℝ) ≤ max 1 a * (2 : ℝ) ^ (d * n / c) :=
    hS.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hn) hc.le))
    (le_trans zero_le_one (le_max_left _ _)))

end AsymptoticHelpers

end Cslib.Circuits.Boolean.ProbabilisticPoly
