/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module

-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Probability.JohnsonLindenstrauss.Packing
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Larsen–Nelson optimal nonlinear Johnson–Lindenstrauss lower bound

This module proves the **Larsen–Nelson (FOCS 2017)** unconditional nonlinear lower bound for
Euclidean dimensionality reduction [LarsenNelson2017], matching the `O(ε⁻² log n)` upper bound in
`CslibFrontier/Probability/JohnsonLindenstrauss.lean` (`exists_linearMap_forall_norm_sq_mem_Icc`)
up to an explicit universal constant factor.

## Proof overview

1. **Hard point-set family (`hardPointSet`):**
   Fix `d₀ ≤ d`, sparsity `s = ⌊1 / (144 * ε ^ 2)⌋₊` (so `1 / √s ≥ 12 ε`), and query count
   `m = n / 2` with `1 + d₀ + m ≤ n`. Each tuple `S : Fin m → Finset (Fin d₀)` of `s`-subsets
   defines an `n`-point configuration in `EuclideanSpace ℝ (Fin d)` consisting of `0`, the first
   `d₀` standard basis vectors `eᵢ`, and the `m` unit sparse averages
   `yⱼ = (1 / √s) • ∑ i ∈ S j, eᵢ` (padded with `0` beyond index `1 + d₀ + m`).
2. **Polarization and internal-net rounding (`exists_net_separated_of_jl_embed`):**
   Given any (possibly nonlinear) map `f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k₀)`
   preserving all pairwise squared distances of `hardPointSet` within `[1 - ε, 1 + ε]`, translating
   by `f 0` yields vectors `aᵢ, vⱼ ∈ closedBall 0 √2` with `⟪aᵢ, vⱼ⟫ ≥ 10 ε` for `i ∈ S j` and
   `⟪aᵢ, vⱼ⟫ ≤ 2 ε` for `i ∉ S j`. Rounding each `aᵢ` to an internal `(ε / 2)`-net `T` of
   `closedBall 0 √2` (`exists_closedBall_internalNet`, size `≤ (10 / ε) ^ k₀`) yields
   `A : Fin d₀ → T` such that every `S j` is `(A, √2, 9 ε, 3 ε)`-separated (`IsSeparatedSubset`).
3. **Volume-packing vs. tuple counting (`exists_tuple_not_jl_embeddable`):**
   Choosing `r = (3 / 2) * ε * √(k₀ / log (16 * d₀ / s))` makes the ball-cap tail at margin `3 ε`
   equal `s / (16 * d₀)`, so `card_isSeparatedSubset_le` bounds the number of separated `s`-subsets
   for any fixed `A : Fin d₀ → T`. Comparing `|T| ^ d₀ * M ^ m` against `(d₀.choose s) ^ m` via
   `Cslib.div_pow_le_choose` and `Real.log (1 + y) ≤ y` yields a contradiction whenever
   `k₀ ≤ s * log (d₀ / s) / 10000` and `d₀ ≤ n / (100 * log (10 / ε))`, producing a single tuple
   `S` (hence a single `n`-point set `p`) with no `(1 ± ε)`-embedding into `ℝ ^ k₀`.
4. **Universal dimension lower bound via isometric padding:**
   Isometric zero-padding (`padEuclidean`, `norm_padEuclidean_sub`) rules out all `k ≤ k₀`
   simultaneously for the same point set `p`, giving `k₀ < k` for every (possibly nonlinear) map
   `f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)`.

## Main results

* `Cslib.Probability.exists_points_le_dim_of_forall_norm_sq_mem_Icc_param`: general parameterized
  Larsen–Nelson lower bound in arbitrary ambient dimension `d`.
* `Cslib.Probability.exists_points_le_dim_of_forall_norm_sq_mem_Icc`: optimal
  `Ω(ε⁻² log (ε² n))` nonlinear lower bound in `EuclideanSpace ℝ (Fin n)`.
* `Cslib.Probability.exists_points_le_dim_log_of_forall_norm_sq_mem_Icc`: optimal
  `Ω(ε⁻² log n)` nonlinear lower bound for `n ^ (-1 / 3) ≤ ε ≤ 1 / 24` and `exp 72 ≤ n`, directly
  matching `exists_linearMap_forall_norm_sq_mem_Icc`.

## References

* [K. G. Larsen and J. Nelson, *Optimality of the Johnson–Lindenstrauss
  Lemma*][LarsenNelson2017]
* [W. B. Johnson and J. Lindenstrauss, *Extensions of Lipschitz mappings into a Hilbert
  space*][JohnsonLindenstrauss1984]
-/

public section

namespace Cslib.Probability

open Finset Real
open scoped BigOperators RealInnerProductSpace

/-! ### Section 1: Hard point set and exact Euclidean distances -/

/-- Standard basis vector `e_i` embedded into `EuclideanSpace ℝ (Fin d)` for `i : Fin d₀`
(`d₀ ≤ d`). -/
private noncomputable def basisVec {d₀ : ℕ} (d : ℕ) (i : Fin d₀) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r : Fin d => if r.val = i.val then (1 : ℝ) else 0

/-- Sparse unit vector `(1 / √s) • ∑ i ∈ S, e_i` in `EuclideanSpace ℝ (Fin d)`. -/
private noncomputable def sparseVec {d₀ : ℕ} (d s : ℕ) (S : Finset (Fin d₀)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r : Fin d =>
    if hr : r.val < d₀ then if (⟨r.val, hr⟩ : Fin d₀) ∈ S then (Real.sqrt s)⁻¹ else 0 else 0

/-- The `n`-point hard configuration for a tuple `S : Fin m → Finset (Fin d₀)` (`1 + d₀ + m ≤ n`):
index `0` is `0`, indices `1, ..., d₀` are `basisVec d i`, indices `1 + d₀, ..., d₀ + m` are
`sparseVec d s (S j)`, and any remaining indices are `0`. -/
private noncomputable def hardPointSet {d₀ m n : ℕ} (d s : ℕ)
    (S : Fin m → Finset (Fin d₀)) (idx : Fin n) : EuclideanSpace ℝ (Fin d) :=
  if idx.val = 0 then 0
  else if h1 : idx.val - 1 < d₀ then basisVec d ⟨idx.val - 1, h1⟩
  else if h2 : idx.val - 1 - d₀ < m then sparseVec d s (S ⟨idx.val - 1 - d₀, h2⟩)
  else 0

private theorem norm_basisVec_sq {d₀ d : ℕ} (hd : d₀ ≤ d) (i : Fin d₀) :
    ‖basisVec d i‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [basisVec, show ∀ r : Fin d, r.val = i.val ↔ r = Fin.castLE hd i from
    fun _ => by simp [Fin.ext_iff]]

private theorem norm_sparseVec_sq {d₀ d s : ℕ} (hd : d₀ ≤ d) (hs : 1 ≤ s)
    {S : Finset (Fin d₀)} (hS : S.card = s) :
    ‖sparseVec d s S‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq,
    ← Finset.sum_subset (Finset.subset_univ (S.map (Fin.castLEEmb hd)))]
  · simp [sparseVec, Finset.sum_map, Real.sq_sqrt (Nat.cast_nonneg s), hS,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega : s ≠ 0) : (s : ℝ) ≠ 0)]
  · intro r _ hr
    by_cases hlt : r.val < d₀
    · have hnot : (⟨r.val, hlt⟩ : Fin d₀) ∉ S := fun h =>
        hr (Finset.mem_map.mpr ⟨⟨r.val, hlt⟩, h, Fin.ext rfl⟩)
      simp [sparseVec, hlt, hnot]
    · simp [sparseVec, hlt]

private theorem inner_basisVec_sparseVec {d₀ d s : ℕ} (hd : d₀ ≤ d)
    (i : Fin d₀) (S : Finset (Fin d₀)) :
    ⟪basisVec d i, sparseVec d s S⟫ = if i ∈ S then (Real.sqrt s)⁻¹ else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, basisVec, sparseVec,
    show ∀ r : Fin d, r.val = i.val ↔ r = Fin.castLE hd i from fun _ => by simp [Fin.ext_iff],
    mul_ite, i.isLt]

private theorem norm_basisVec_sub_sparseVec_sq {d₀ d s : ℕ} (hd : d₀ ≤ d) (hs : 1 ≤ s)
    (i : Fin d₀) {S : Finset (Fin d₀)} (hS : S.card = s) :
    ‖basisVec d i - sparseVec d s S‖ ^ 2 =
      if i ∈ S then 2 - 2 / Real.sqrt s else 2 := by
  rw [norm_sub_sq_real, norm_basisVec_sq hd i, norm_sparseVec_sq hd hs hS,
    inner_basisVec_sparseVec hd i S]
  by_cases hi : i ∈ S <;> simp [hi, div_eq_mul_inv] <;> ring

private theorem hardPointSet_zero {d₀ d m n : ℕ} (s : ℕ)
    (S : Fin m → Finset (Fin d₀)) (hn : 0 < n) :
    hardPointSet (n := n) d s S ⟨0, hn⟩ = 0 := by
  simp [hardPointSet]

private theorem hardPointSet_basis {d₀ d m n : ℕ} (s : ℕ)
    (S : Fin m → Finset (Fin d₀)) (hn : 1 + d₀ + m ≤ n) (i : Fin d₀) :
    hardPointSet (n := n) d s S ⟨1 + i.val, by omega⟩ = basisVec d i := by
  simp [hardPointSet]

private theorem hardPointSet_sparse {d₀ d m n : ℕ} (s : ℕ)
    (S : Fin m → Finset (Fin d₀)) (hn : 1 + d₀ + m ≤ n) (j : Fin m) :
    hardPointSet (n := n) d s S ⟨1 + d₀ + j.val, by omega⟩ = sparseVec d s (S j) := by
  simp [hardPointSet, show ¬(1 + d₀ + j.val - 1 < d₀) by omega,
    show 1 + d₀ + j.val - 1 - d₀ = j.val by omega]

/-! ### Section 2: Polarization and internal-net rounding -/

/-- If `hardPointSet d s S` admits a `(1 ± ε)`-embedding into `EuclideanSpace ℝ (Fin k)`
(`0 < ε ≤ 1 / 24`, `s = ⌊1 / (144 * ε ^ 2)⌋₊`) and `T` is an internal `(ε / 2)`-net of
`closedBall 0 √2`, then some tuple `A : Fin d₀ → EuclideanSpace ℝ (Fin k)` taking values in `T`
separates every `S j` with parameters `(√2, 9 * ε, 3 * ε)`. -/
private theorem exists_net_separated_of_jl_embed {d₀ d m n k s : ℕ}
    (hd : d₀ ≤ d) (hn : 1 + d₀ + m ≤ n) (hs : 1 ≤ s)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24) (hseps : (s : ℝ) ≤ 1 / (144 * ε ^ 2))
    {S : Fin m → Finset (Fin d₀)} (hScard : ∀ j, (S j).card = s)
    {T : Finset (EuclideanSpace ℝ (Fin k))}
    (hTcov : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ≤ Real.sqrt 2 → ∃ y ∈ T, ‖x - y‖ ≤ ε / 2)
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (hf : ∀ p₁ p₂ : Fin n,
      ‖f (hardPointSet d s S p₁) - f (hardPointSet d s S p₂)‖ ^ 2 ∈
        Set.Icc ((1 - ε) * ‖hardPointSet d s S p₁ - hardPointSet d s S p₂‖ ^ 2)
          ((1 + ε) * ‖hardPointSet d s S p₁ - hardPointSet d s S p₂‖ ^ 2)) :
    ∃ A : Fin d₀ → EuclideanSpace ℝ (Fin k),
      (∀ i, A i ∈ T) ∧ ∀ j, IsSeparatedSubset A (Real.sqrt 2) (9 * ε) (3 * ε) (S j) := by
  let p0 : Fin n := ⟨0, by omega⟩
  let pi : Fin d₀ → Fin n := fun i => ⟨1 + i.val, by omega⟩
  let pj : Fin m → Fin n := fun j => ⟨1 + d₀ + j.val, by omega⟩
  let g (q : Fin n) := f (hardPointSet d s S q) - f (hardPointSet d s S p0)
  have hunit (q : Fin n) (hq : ‖hardPointSet d s S q‖ ^ 2 = 1) :
      (1 - ε ≤ ‖g q‖ ^ 2 ∧ ‖g q‖ ^ 2 ≤ 1 + ε) ∧ ‖g q‖ ≤ Real.sqrt 2 := by
    have h := hf q p0
    simp only [g, p0, hardPointSet_zero (d := d) (n := n) s S (by omega), sub_zero, hq, mul_one,
      Set.mem_Icc] at h ⊢
    exact ⟨h, (Real.le_sqrt (norm_nonneg _) zero_le_two).mpr (by linarith)⟩
  have ha (i : Fin d₀) := hunit (pi i) (by rw [hardPointSet_basis s S hn i, norm_basisVec_sq hd])
  have hv (j : Fin m) :=
    hunit (pj j) (by rw [hardPointSet_sparse s S hn j, norm_sparseVec_sq hd hs (hScard j)])
  have hsqrt_inv : 12 * ε ≤ 1 / Real.sqrt s := by real_log [hseps]
  have hdiff (i : Fin d₀) (j : Fin m) :
      ‖g (pi i)‖ ^ 2 - 2 * ⟪g (pi i), g (pj j)⟫ + ‖g (pj j)‖ ^ 2 ∈
        Set.Icc ((1 - ε) * if i ∈ S j then 2 - 2 / Real.sqrt s else 2)
          ((1 + ε) * if i ∈ S j then 2 - 2 / Real.sqrt s else 2) := by
    simpa only [g, pi, pj, sub_sub_sub_cancel_right, hardPointSet_basis s S hn i,
      hardPointSet_sparse s S hn j, norm_basisVec_sub_sparseVec_sq hd hs i (hScard j),
      ← norm_sub_sq_real] using hf (pi i) (pj j)
  choose A hAT hAdist using fun i : Fin d₀ => hTcov (g (pi i)) (ha i).2
  have hround (i : Fin d₀) (j : Fin m) : |⟪A i, g (pj j)⟫ - ⟪g (pi i), g (pj j)⟫| ≤ ε := by
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm (A i - g (pi i)) (g (pj j))).trans <| by
      nlinarith [mul_le_mul (by simpa only [norm_sub_rev] using hAdist i)
        ((hv j).2.trans (Real.sqrt_le_iff (y := 2).mpr ⟨by norm_num, by norm_num⟩))
        (norm_nonneg _) (by positivity)]
  refine ⟨A, hAT, fun j => ⟨g (pj j), (hv j).2, fun i hi => ?_, fun i hi => ?_⟩⟩
  · have h := (hdiff i j).2
    simp only [hi, ↓reduceIte, show 2 / Real.sqrt s = 2 * (1 / Real.sqrt s) by ring] at h
    nlinarith [(ha i).1.1, (hv j).1.1, (abs_le.mp (hround i j)).1, hsqrt_inv]
  · have h := (hdiff i j).1
    simp only [hi, ↓reduceIte] at h
    linarith [(ha i).1.2, (hv j).1.2, (abs_le.mp (hround i j)).2]

/-! ### Section 3: Algebraic log-budget and tuple-counting contradiction -/

/-- From `4 ≤ s` and `1 / (144 * ε ^ 2) < s + 1`, we get `1 < 180 * s * ε ^ 2`. -/
private theorem one_lt_one_eighty_mul_sq {s : ℕ} {ε : ℝ} (hs4 : 4 ≤ s) (hε0 : 0 < ε)
    (hseps_hi : 1 / (144 * ε ^ 2) < (s : ℝ) + 1) :
    1 < 180 * (s : ℝ) * ε ^ 2 := by
  have h54 : 1 / (144 * ε ^ 2) < (5 / 4 : ℝ) * s := by cast_linarith only [hs4, hseps_hi]
  have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 144 * ε ^ 2)).mp h54
  linarith

/-- Elementary logarithm bound for the volume-packing factor:
for `1 ≤ k`, `4 ≤ s`, `exp 12 * s ≤ d₀`, `0 < ε ≤ 1 / 24`,
`s = ⌊1 / (144 * ε ^ 2)⌋₊`, and `k ≤ s * log (d₀ / s) / 10000`,
with `r = (3 / 2) * ε * √(k / log (16 * d₀ / s))`, the log of the packing upper bound in
`card_isSeparatedSubset_le` is at most `(68 / 80) * s * log (d₀ / s)`. -/
private theorem log_packing_bound_le {d₀ k s : ℕ} {ε r : ℝ}
    (hk : 1 ≤ k) (hs4 : 4 ≤ s) (hε0 : 0 < ε) (hseps_hi : 1 / (144 * ε ^ 2) < (s : ℝ) + 1)
    (hd₀ : Real.exp 12 * (s : ℝ) ≤ (d₀ : ℝ))
    (hk_le : (k : ℝ) ≤ (s : ℝ) * Real.log ((d₀ : ℝ) / s) / 10000)
    (hr_def : r = (3 / 2) * ε * Real.sqrt ((k : ℝ) / Real.log (16 * (d₀ : ℝ) / s))) :
    Real.log (2 * (2 : ℝ) ^ (s + s / 4) * Real.exp ((s : ℝ) / 4) *
      (4 * (d₀ : ℝ) / s) ^ (s / 4) * ((Real.sqrt 2 + r) / r) ^ k) ≤
      (68 / 80 : ℝ) * (s : ℝ) * Real.log ((d₀ : ℝ) / s) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have hd₀_rpos : (0 : ℝ) < d₀ := lt_of_lt_of_le (by positivity) hd₀
  set L : ℝ := Real.log ((d₀ : ℝ) / s)
  have hL_ge : (12 : ℝ) ≤ L := by real_log [L, hd₀]
  have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog16d_pos : 0 < Real.log (16 * (d₀ : ℝ) / s) := by real_log [hd₀]
  have hlog16d : Real.log (16 * (d₀ : ℝ) / s) ≤ 2 * L := by real_log [L, hlog2, hL_ge]
  have hr_pos : 0 < r := hr_def ▸ by positivity
  have hk_term : (k : ℝ) * Real.log ((Real.sqrt 2 + r) / r) ≤ (1 / 5 : ℝ) * s * L := by
    have h1 : (k : ℝ) * Real.log ((Real.sqrt 2 + r) / r) ≤
        (k : ℝ) * (Real.sqrt 2 / ((3 / 2) * ε * Real.sqrt ((k : ℝ) / (2 * L)))) := by
      refine (mul_le_mul_of_nonneg_left (by
        simpa [add_div, div_self hr_pos.ne'] using
          Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (Real.sqrt 2 + r) / r))
        (Nat.cast_nonneg k)).trans ?_
      rw [hr_def]
      gcongr
    refine h1.trans (le_of_sq_le_sq ?_ (by positivity))
    rw [mul_pow, div_pow, Real.sq_sqrt zero_le_two, mul_pow, Real.sq_sqrt (by positivity)]
    have hmul : (k : ℝ) ≤ (180 * (s : ℝ) * ε ^ 2) * ((s : ℝ) * L / 10000) := by
      nlinarith [mul_le_mul_of_nonneg_right (one_lt_one_eighty_mul_sq hs4 hε0 hseps_hi).le
        (by positivity : (0 : ℝ) ≤ (s : ℝ) * L / 10000)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (k : ℝ) * L)]
  have hsdiv4_le : ((s / 4 : ℕ) : ℝ) ≤ (s : ℝ) / 4 := by
    cast_linarith only [Nat.div_mul_le_self s 4]
  have h1 : (((s + s / 4 : ℕ) : ℝ)) * Real.log 2 ≤ (5 / 4 : ℝ) * s := by
    cast_nlinarith only [hsdiv4_le, hlog2]
  have h2 : ((s / 4 : ℕ) : ℝ) * (2 * Real.log 2 + L) ≤ (s : ℝ) / 4 * (2 + L) := by
    nlinarith [hsdiv4_le, hlog2, hL_ge]
  real_log [L, (by exact_mod_cast hs4 : (4 : ℝ) ≤ s), hL_ge, hlog2, h1, h2,
    (by nlinarith : (s : ℝ) ≤ (s : ℝ) * L / 12), hk_term]

/-- Core tuple-counting theorem: under the parameter conditions of Larsen–Nelson, there exists a
tuple `S : Fin m → Finset (Fin d₀)` of `s`-subsets whose `hardPointSet` admits **no**
`(1 ± ε)`-embedding into `EuclideanSpace ℝ (Fin k₀)`. -/
private theorem exists_tuple_not_jl_embeddable {d₀ d m n k₀ s : ℕ}
    (hd : d₀ ≤ d) (hn : 1 + d₀ + m ≤ n) (hm_pos : 0 < m)
    (hk₀ : 1 ≤ k₀) (hs4 : 4 ≤ s)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24)
    (hseps_lo : (s : ℝ) ≤ 1 / (144 * ε ^ 2))
    (hseps_hi : 1 / (144 * ε ^ 2) < (s : ℝ) + 1)
    (hd₀ : Real.exp 12 * (s : ℝ) ≤ (d₀ : ℝ))
    (hd₀_m : (d₀ : ℝ) * Real.log (10 / ε) ≤ (m : ℝ))
    (hk₀_le : (k₀ : ℝ) ≤ (s : ℝ) * Real.log ((d₀ : ℝ) / s) / 10000) :
    ∃ S : Fin m → Finset (Fin d₀),
      (∀ j, (S j).card = s) ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k₀),
        ¬ ∀ p₁ p₂ : Fin n,
          ‖f (hardPointSet d s S p₁) - f (hardPointSet d s S p₂)‖ ^ 2 ∈
            Set.Icc ((1 - ε) * ‖hardPointSet d s S p₁ - hardPointSet d s S p₂‖ ^ 2)
              ((1 + ε) * ‖hardPointSet d s S p₁ - hardPointSet d s S p₂‖ ^ 2) := by
  classical
  have hs1 : 1 ≤ s := by omega
  have hsd : s ≤ d₀ := Nat.cast_le.mp
    (by nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)] : (s : ℝ) ≤ d₀)
  have hd₀_rpos : (0 : ℝ) < d₀ := by exact_mod_cast (by omega : 0 < d₀)
  set L : ℝ := Real.log ((d₀ : ℝ) / s)
  have hL_pos : 0 < L := by real_log [L, hd₀]
  obtain ⟨T, hTcard, hTnorm, hTcov⟩ :=
    exists_closedBall_internalNet k₀ (R := Real.sqrt 2) (δ := ε / 2)
      (Real.sqrt_nonneg 2) (by positivity)
  have hTcard_le : (T.card : ℝ) ≤ (10 / ε) ^ k₀ := hTcard.trans <|
    pow_le_pow_left₀ (by positivity) (by
      rw [le_div_iff₀ hε0]
      field_simp
      linarith [(Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩ : Real.sqrt 2 ≤ 2)]) k₀
  by_contra hAll
  push Not at hAll
  set P := Finset.powersetCard s (Finset.univ : Finset (Fin d₀))
  let Ω := Fintype.piFinset fun _ : Fin m => P
  let Nets := Fintype.piFinset fun _ : Fin d₀ => T
  let Sep (A : Fin d₀ → EuclideanSpace ℝ (Fin k₀)) :=
    P.filter fun S₀ => IsSeparatedSubset A (Real.sqrt 2) (9 * ε) (3 * ε) S₀
  have hΩ_sub : Ω ⊆ Nets.biUnion fun A => Fintype.piFinset fun _ : Fin m => Sep A := fun S hS => by
    obtain ⟨f, hf⟩ := hAll S fun j => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS j)).2
    obtain ⟨A, hAT, hAsep⟩ := exists_net_separated_of_jl_embed hd hn hs1 hε0 hε1 hseps_lo
      (fun j => (Finset.mem_powersetCard.mp (Fintype.mem_piFinset.mp hS j)).2) hTcov f hf
    exact Finset.mem_biUnion.mpr ⟨A, Fintype.mem_piFinset.mpr hAT, Fintype.mem_piFinset.mpr fun j =>
      Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hS j, hAsep j⟩⟩
  have hlog16d_pos : 0 < Real.log (16 * (d₀ : ℝ) / s) := by real_log [hd₀]
  set r : ℝ := (3 / 2) * ε * Real.sqrt ((k₀ : ℝ) / Real.log (16 * (d₀ : ℝ) / s)) with hr_def
  set B : ℝ := 2 * (2 : ℝ) ^ (s + s / 4) * Real.exp ((s : ℝ) / 4) *
    (4 * (d₀ : ℝ) / s) ^ (s / 4) * ((Real.sqrt 2 + r) / r) ^ k₀
  have htail : Real.exp (-(k₀ : ℝ) * ((9 * ε - 3 * ε) / 2) ^ 2 /
      (2 * (Real.sqrt 2) ^ 2 * r ^ 2)) ≤ (s : ℝ) / (16 * d₀) := by
    rw [Real.sq_sqrt zero_le_two, hr_def, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    real_log
  have hcomb : (((d₀ : ℝ) / s) ^ s) ^ m ≤ ((10 / ε) ^ k₀) ^ d₀ * B ^ m :=
    calc (((d₀ : ℝ) / s) ^ s) ^ m ≤ ((d₀.choose s : ℝ)) ^ m :=
          pow_le_pow_left₀ (by positivity) (Cslib.div_pow_le_choose hsd) m
      _ = (Ω.card : ℝ) := by simp [Ω, P, Fintype.card_piFinset]
      _ ≤ ∑ A ∈ Nets, ((Sep A).card : ℝ) ^ m := by
        simpa only [Nat.cast_sum, Nat.cast_pow, Fintype.card_piFinset, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin] using
          (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card hΩ_sub).trans Finset.card_biUnion_le)
      _ ≤ ∑ _A ∈ Nets, B ^ m := Finset.sum_le_sum fun A hA => pow_le_pow_left₀ (Nat.cast_nonneg _)
        (card_isSeparatedSubset_le hs1 hsd A (Real.sqrt_pos.mpr zero_lt_two)
          (fun i => hTnorm (A i) (Fintype.mem_piFinset.mp hA i)) (Real.sqrt_nonneg 2) (by linarith)
          (by positivity) htail fun _ hS₀ =>
            ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS₀).1).2,
              (Finset.mem_filter.mp hS₀).2⟩) m
      _ ≤ ((10 / ε) ^ k₀) ^ d₀ * B ^ m := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nets, Fintype.card_piFinset, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
        gcongr
  have hlog_ineq : (m : ℝ) * (s : ℝ) * L ≤
      (d₀ : ℝ) * (k₀ : ℝ) * Real.log (10 / ε) + (m : ℝ) * Real.log B := by real_log [hcomb, L]
  nlinarith [mul_le_mul_of_nonneg_left hd₀_m (Nat.cast_nonneg k₀),
    mul_le_mul_of_nonneg_right hk₀_le (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left (log_packing_bound_le hk₀ hs4 hε0 hseps_hi hd₀ hk₀_le hr_def)
      (Nat.cast_nonneg m), show 0 < (m : ℝ) * ((s : ℝ) * L) by positivity]

/-! ### Section 4: Public Larsen–Nelson nonlinear lower bounds -/

private theorem jl_sparsity_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24) :
    4 ≤ ⌊1 / (144 * ε ^ 2)⌋₊ ∧
      (⌊1 / (144 * ε ^ 2)⌋₊ : ℝ) ≤ 1 / (144 * ε ^ 2) ∧
      1 / (144 * ε ^ 2) < (⌊1 / (144 * ε ^ 2)⌋₊ : ℝ) + 1 := by
  have hs4 : (4 : ℝ) ≤ 1 / (144 * ε ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact ⟨Nat.le_floor hs4, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩

private theorem one_le_log_ten_div {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24) :
    1 ≤ Real.log (10 / ε) := by
  have h10_ge : (240 : ℝ) ≤ 10 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  real_log [(by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 10 / ε)]

/-- **Larsen–Nelson optimal nonlinear Johnson–Lindenstrauss lower bound (parameterized form)**
[LarsenNelson2017]: given ambient dimension `d`, point count `n`, and distortion `0 < ε ≤ 1 / 24`,
let `s = ⌊1 / (144 * ε ^ 2)⌋₊` and `d₀ = min d ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊`.
Whenever `1 + d₀ + n / 2 ≤ n` and `exp 12 * s ≤ d₀`, there exists a single `n`-point set
`p : Fin n → EuclideanSpace ℝ (Fin d)` such that **every** (possibly nonlinear) map
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)` preserving all pairwise squared
distances within `[1 - ε, 1 + ε]` satisfies
`Real.log ((d₀ : ℝ) / s) / (2 * 10 ^ 6 * ε ^ 2) ≤ (k : ℝ)`. -/
theorem exists_points_le_dim_of_forall_norm_sq_mem_Icc_param
    {d n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24)
    (hn : 1 + min d ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ + n / 2 ≤ n)
    (hd₀ : Real.exp 12 * (⌊1 / (144 * ε ^ 2)⌋₊ : ℝ) ≤
      ((min d ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ : ℕ) : ℝ)) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin d),
      ∀ {k : ℕ} (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k)),
        (∀ i j, ‖f (p i) - f (p j)‖ ^ 2 ∈
          Set.Icc ((1 - ε) * ‖p i - p j‖ ^ 2) ((1 + ε) * ‖p i - p j‖ ^ 2)) →
        Real.log (((min d ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ : ℕ) : ℝ) /
            (⌊1 / (144 * ε ^ 2)⌋₊ : ℝ)) /
          (2 * 10 ^ 6 * ε ^ 2) ≤ (k : ℝ) := by
  set s : ℕ := ⌊1 / (144 * ε ^ 2)⌋₊
  set d₀ : ℕ := min d ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊
  set m : ℕ := n / 2
  have hd₀_le_d : d₀ ≤ d := Nat.min_le_left _ _
  obtain ⟨hs4, hseps_lo, hseps_hi⟩ := jl_sparsity_bounds hε0 hε1
  have hlog10_pos : 0 < Real.log (10 / ε) := by linarith [one_le_log_ten_div hε0 hε1]
  have hd₀_ge4 : 4 ≤ d₀ := Nat.cast_le.mp
    (by cast_nlinarith only [hs4, hd₀, Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 12)] : (4 : ℝ) ≤ d₀)
  have hd₀_m : (d₀ : ℝ) * Real.log (10 / ε) ≤ (m : ℝ) := by
    have hd₀_fl : (d₀ : ℝ) ≤ (n : ℝ) / (100 * Real.log (10 / ε)) :=
      (Nat.cast_le.mpr (Nat.min_le_right _ _)).trans (Nat.floor_le (by positivity))
    rw [le_div_iff₀ (by positivity)] at hd₀_fl
    cast_linarith only [hd₀_fl, show n ≤ 3 * m by omega]
  set L : ℝ := Real.log ((d₀ : ℝ) / s)
  have hL_pos : 0 < L := by real_log [L, hd₀]
  have hthresh : L / (2 * 10 ^ 6 * ε ^ 2) ≤ (s : ℝ) * L / 10000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right (one_lt_one_eighty_mul_sq hs4 hε0 hseps_hi).le hL_pos.le]
  set k₀ : ℕ := ⌊(s : ℝ) * L / 10000⌋₊
  by_cases hk₀_zero : k₀ = 0
  · let S₀ : Fin m → Finset (Fin d₀) := fun _ => ∅
    refine ⟨hardPointSet d s S₀, fun {k} f hf => ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have h01 := (hf ⟨1 + (⟨0, by omega⟩ : Fin d₀).val, by omega⟩ ⟨0, by omega⟩).1
      rw [Subsingleton.elim (f _) (f _), sub_self, norm_zero, zero_pow two_ne_zero,
        hardPointSet_basis s S₀ hn ⟨0, by omega⟩, hardPointSet_zero s S₀ (by omega),
        sub_zero, norm_basisVec_sq hd₀_le_d ⟨0, by omega⟩, mul_one] at h01
      linarith
    · exact hthresh.trans (by
        cast_linarith only [Nat.lt_floor_add_one ((s : ℝ) * L / 10000), hk₀_zero, hk_pos])
  · obtain ⟨S, _, hno⟩ := exists_tuple_not_jl_embeddable hd₀_le_d hn (by omega)
      (Nat.one_le_iff_ne_zero.mpr hk₀_zero) hs4 hε0 hε1 hseps_lo hseps_hi hd₀ hd₀_m
      (Nat.floor_le (by positivity))
    refine ⟨hardPointSet d s S, fun {k} f hf => hthresh.trans ?_⟩
    have hk_gt : k₀ < k := not_le.mp fun hle =>
      hno (fun x => padEuclidean k₀ (f x)) fun p₁ p₂ => by
        simpa only [norm_padEuclidean_sub hle] using hf p₁ p₂
    cast_linarith only [Nat.lt_floor_add_one ((s : ℝ) * L / 10000), hk_gt]

/-- **Larsen–Nelson optimal nonlinear Johnson–Lindenstrauss lower bound (`Ω(ε⁻² log (ε² n))` form)**
[LarsenNelson2017]: for `0 < ε ≤ 1 / 24` and `n` satisfying `exp 24 ≤ ε² n` and
`4 (log (10 / ε))² ≤ ε² n`, there exists a single `n`-point set
`p : Fin n → EuclideanSpace ℝ (Fin n)` such that **every** (possibly nonlinear) map
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)` preserving all pairwise squared
distances within `[1 - ε, 1 + ε]` satisfies
`Real.log (ε ^ 2 * n) / (4 * 10 ^ 6 * ε ^ 2) ≤ (k : ℝ)`. -/
theorem exists_points_le_dim_of_forall_norm_sq_mem_Icc
    {n : ℕ} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 24)
    (hn₁ : Real.exp 24 ≤ ε ^ 2 * (n : ℝ))
    (hn₂ : 4 * (Real.log (10 / ε)) ^ 2 ≤ ε ^ 2 * (n : ℝ)) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin n),
      ∀ {k : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)),
        (∀ i j, ‖f (p i) - f (p j)‖ ^ 2 ∈
          Set.Icc ((1 - ε) * ‖p i - p j‖ ^ 2) ((1 + ε) * ‖p i - p j‖ ^ 2)) →
        Real.log (ε ^ 2 * (n : ℝ)) / (4 * 10 ^ 6 * ε ^ 2) ≤ (k : ℝ) := by
  set s : ℕ := ⌊1 / (144 * ε ^ 2)⌋₊
  set d₀ : ℕ := min n ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊
  have hlog10_ge1 : (1 : ℝ) ≤ Real.log (10 / ε) := one_le_log_ten_div hε0 hε1
  have he2_le : ε ^ 2 ≤ 1 / 576 := by nlinarith
  have hn_pos : (0 : ℝ) < n :=
    pos_of_mul_pos_right (lt_of_lt_of_le (Real.exp_pos 24) hn₁) (sq_nonneg ε)
  have hn576 : 576 ≤ n := Nat.cast_le.mp
    (by nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 24)] : (576 : ℝ) ≤ n)
  have hfl_le_div4 : ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ ≤ n / 4 := by
    have h1 : (⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ : ℝ) ≤ (n : ℝ) / 100 :=
      (Nat.floor_le (by positivity)).trans
        (div_le_div_of_nonneg_left hn_pos.le (by positivity) (by linarith))
    have : 4 * ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ ≤ n := by cast_linarith only [h1]
    omega
  have hd₀_eq : d₀ = ⌊(n : ℝ) / (100 * Real.log (10 / ε))⌋₊ :=
    Nat.min_eq_right (hfl_le_div4.trans (Nat.div_le_self n 4))
  have hsqrt_ge_2log : 2 * Real.log (10 / ε) ≤ Real.sqrt (ε ^ 2 * (n : ℝ)) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by nlinarith)
  have hd₀_lb : (n : ℝ) / (200 * Real.log (10 / ε)) ≤ (d₀ : ℝ) := by
    rw [hd₀_eq]
    have h1 : (1 : ℝ) ≤ (n : ℝ) / (200 * Real.log (10 / ε)) :=
      (one_le_div (by positivity)).mpr (by nlinarith)
    linarith [Nat.lt_floor_add_one ((n : ℝ) / (100 * Real.log (10 / ε))),
      show (n : ℝ) / (100 * Real.log (10 / ε)) = 2 * ((n : ℝ) / (200 * Real.log (10 / ε))) by ring]
  obtain ⟨hs4, hs_le, _⟩ := jl_sparsity_bounds hε0 hε1
  have hsqrt_le_div : Real.sqrt (ε ^ 2 * (n : ℝ)) ≤ (d₀ : ℝ) / s :=
    (le_div_iff₀ (by exact_mod_cast (by omega : 0 < s))).mpr <|
      calc Real.sqrt (ε ^ 2 * (n : ℝ)) * (s : ℝ)
          ≤ Real.sqrt (ε ^ 2 * (n : ℝ)) / (144 * ε ^ 2) := by
            simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hs_le (Real.sqrt_nonneg _)
        _ ≤ (n : ℝ) / (200 * Real.log (10 / ε)) :=
            (div_le_div_iff₀ (by positivity) (by positivity)).mpr <| by
              nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ε ^ 2 * n),
                mul_le_mul_of_nonneg_left hsqrt_ge_2log (Real.sqrt_nonneg (ε ^ 2 * n))]
        _ ≤ (d₀ : ℝ) := hd₀_lb
  obtain ⟨p, hp⟩ := exists_points_le_dim_of_forall_norm_sq_mem_Icc_param (d := n) (n := n) hε0 hε1
    (by omega) ((le_div_iff₀ (by exact_mod_cast (by omega : 0 < s))).mp
      ((by real_log [hn₁] : Real.exp 12 ≤ Real.sqrt (ε ^ 2 * (n : ℝ))).trans hsqrt_le_div))
  refine ⟨p, fun {k} f hf => le_trans ?_ (hp f hf)⟩
  have : Real.log (ε ^ 2 * (n : ℝ)) / 2 ≤ Real.log ((d₀ : ℝ) / s) := by real_log [hsqrt_le_div]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)

/-- **Larsen–Nelson optimal nonlinear Johnson–Lindenstrauss lower bound (`Ω(ε⁻² log n)` form)**
[LarsenNelson2017]: for every `n ≥ exp 72` and `n ^ (-1 / 3) ≤ ε ≤ 1 / 24`, there exists a single
`n`-point set `p : Fin n → EuclideanSpace ℝ (Fin n)` such that **every** (possibly nonlinear) map
`f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)` preserving all pairwise squared
distances within `[1 - ε, 1 + ε]` satisfies
`Real.log n / (12 * 10 ^ 6 * ε ^ 2) ≤ (k : ℝ)`, matching the `24 / ε ^ 2 * Real.log n` upper bound
in `exists_linearMap_forall_norm_sq_mem_Icc` up to a universal constant factor. -/
theorem exists_points_le_dim_log_of_forall_norm_sq_mem_Icc
    {n : ℕ} {ε : ℝ} (hε1 : ε ≤ 1 / 24)
    (hεn : (n : ℝ) ^ (-(1 / 3 : ℝ)) ≤ ε)
    (hn : Real.exp 72 ≤ (n : ℝ)) :
    ∃ p : Fin n → EuclideanSpace ℝ (Fin n),
      ∀ {k : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)),
        (∀ i j, ‖f (p i) - f (p j)‖ ^ 2 ∈
          Set.Icc ((1 - ε) * ‖p i - p j‖ ^ 2) ((1 + ε) * ‖p i - p j‖ ^ 2)) →
        Real.log (n : ℝ) / (12 * 10 ^ 6 * ε ^ 2) ≤ (k : ℝ) := by
  have hn_pos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos 72) hn
  have hε0 : 0 < ε := lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hεn
  have hlogn_ge : (72 : ℝ) ≤ Real.log n := by real_log [hn]
  have hrpow_third : (n : ℝ) ^ (1 / 3 : ℝ) ≤ ε ^ 2 * (n : ℝ) := by real_log [hεn]
  have hn₂ : 4 * (Real.log (10 / ε)) ^ 2 ≤ ε ^ 2 * (n : ℝ) := by
    have hlog10_le : Real.log (10 / ε) ≤ Real.log n / 2 := by
      real_log [show (10 : ℝ) ≤ Real.exp 12 by linarith [Real.add_one_le_exp (12 : ℝ)], hεn]
    have hlog10_nn : 0 ≤ Real.log (10 / ε) := Real.log_nonneg ((le_div_iff₀ hε0).mpr (by linarith))
    have hlogsq_le : (Real.log n) ^ 2 ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by
      have h3 : (Real.log n / 6) ^ 2 / 2 ≤ Real.exp (Real.log n / 6) := by
        have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log n / 6) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
        norm_num at h
        linarith
      have h5184 : (5184 : ℝ) ≤ (Real.log n) ^ 2 := by nlinarith
      exact (show (Real.log n) ^ 2 ≤ ((Real.log n / 6) ^ 2 / 2) ^ 2 by
        nlinarith [sq_nonneg (Real.log n)]).trans (by real_log [h3])
    nlinarith [hlog10_nn, hlog10_le, hlogsq_le, hrpow_third]
  obtain ⟨p, hp⟩ := exists_points_le_dim_of_forall_norm_sq_mem_Icc hε0 hε1
    (by real_log [hrpow_third]) hn₂
  refine ⟨p, fun {k} f hf => le_trans ?_ (hp f hf)⟩
  have : Real.log n / 3 ≤ Real.log (ε ^ 2 * (n : ℝ)) := by real_log [hrpow_third]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)

end Cslib.Probability
