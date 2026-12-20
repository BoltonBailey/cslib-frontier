/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.PointerFunction.Grid
public import CslibFrontier.Computability.QueryComplexity.PointerFunction.LowerBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The pointer function and quadratic separations against unambiguous and two-sided certificates

This module re-exports the pointer-function grid model
(`CslibFrontier.Computability.QueryComplexity.PointerFunction.Grid`) and the deterministic query
lower bound (`CslibFrontier.Computability.QueryComplexity.PointerFunction.LowerBound`), proves
near-linear unambiguous `1`-certificate and two-sided certificate upper bounds, and establishes
tight polylogarithmic `D = Ω̃(UP₁²)` and `D = Ω̃(C²)` separations
[GoosPitassiWatson2018] [AmbainisBalodisBelovsLeeSanthaSmotrovs2017]:

1. **Unambiguous `1`-certificate upper bound (`UP₁(pointerFn m) ≤ m * cellBits m + m`):**
   Every `1`-input has a unique valid column (`Cslib.QueryComplexity.isValidCol_unique`), so fixing
   that column's `m` cells and its `m` pointed `0`-bits partitions `pointerFn m ⁻¹(true)` into
   pairwise disjoint subcubes of width at most `m * cellBits m + m`
   (`Cslib.QueryComplexity.unambiguousCertificateComplexityFor_pointerFn_true_le`).
2. **Two-sided certificate upper bound (`C(pointerFn m) ≤ 2 * (m + 1) * cellBits m`):**
   Every `1`-input is certified by revealing the unique valid column and its `m` pointed `0`-bits;
   every `0`-input is certified by refuting each of the `m + 1` columns in at most `2` cells
   (`Cslib.QueryComplexity.certificateComplexity_pointerFn_le`).
3. **Tight polylogarithmic `D = Ω̃(UP₁²)` and `D = Ω̃(C²)` separations:**
   `UP₁(pointerFn m)² ≤ 32 * D(pointerFn m) * (Nat.log 2 (D(pointerFn m)) + 1)²`
   (`Cslib.QueryComplexity.unambiguousCertificateComplexityFor_pointerFn_sq_le`,
   [GoosPitassiWatson2018], Theorem 5) and
   `C(pointerFn m)² ≤ 288 * D(pointerFn m) * (Nat.log 2 (D(pointerFn m)) + 1)²`
   (`Cslib.QueryComplexity.certificateComplexity_pointerFn_sq_le`), together with the asymptotic
   `rpow` separations for every `α > 1 / 2`.

## Main definitions

* `Cslib.QueryComplexity.IsUnambiguousCertificateCover`,
  `Cslib.QueryComplexity.unambiguousCertificateComplexityFor`: re-exported unambiguous
  `b`-certificate covers and complexity `UP_b(f)`.
* `Cslib.QueryComplexity.pointerFn`: re-exported direct-pointer grid Boolean function.

## Main results

* `Cslib.QueryComplexity.le_complexity_pointerFn`: `m * (m + 3) / 2 ≤ D(pointerFn m)`.
* `Cslib.QueryComplexity.unambiguousCertificateComplexityFor_pointerFn_true_le`:
  `UP₁(pointerFn m) ≤ m * cellBits m + m`.
* `Cslib.QueryComplexity.certificateComplexity_pointerFn_le`:
  `C(pointerFn m) ≤ 2 * (m + 1) * cellBits m`.
* `Cslib.QueryComplexity.unambiguousCertificateComplexityFor_pointerFn_sq_le`,
  `Cslib.QueryComplexity.certificateComplexity_pointerFn_sq_le`: explicit polylogarithmic
  quadratic separations `UP₁² ≤ 32 * D * (log₂ D + 1)²` and `C² ≤ 288 * D * (log₂ D + 1)²`.
* `Cslib.QueryComplexity.eventually_unambiguousCertificateComplexityFor_lt_complexity_rpow`,
  `Cslib.QueryComplexity.eventually_certificateComplexity_lt_complexity_rpow`: for every
  `α > 1 / 2`, eventually `(UP₁(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α` and
  `(C(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`.

## References

* [M. Göös, T. Pitassi, T. Watson, *Deterministic communication vs. partition
  number*][GoosPitassiWatson2018]
* [A. Ambainis, K. Balodis, A. Belovs, T. Lee, M. Santha, J. Smotrovs, *Separations in query
  complexity based on pointer functions*][AmbainisBalodisBelovsLeeSanthaSmotrovs2017]
-/

public section

namespace Cslib.QueryComplexity

open Finset BitString DecisionTree

/-- **Deterministic query lower bound for `pointerFn m`**: for every `m : ℕ`,
`m * (m + 3) / 2 ≤ D(pointerFn m)`. -/
theorem le_complexity_pointerFn (m : ℕ) :
    m * (m + 3) / 2 ≤ DecisionTree.complexity (pointerFn m) :=
  DecisionTree.le_complexity_iff.2 fun t ht => le_complexity_depth_pointerFn t ht

/-! ### Unambiguous 1-certificate and two-sided certificate upper bounds -/

/-- Canonical `1`-certificate bit set for a valid column `j` on input `x`: all bits of column `j`,
plus the `m` value bits pointed to by column `j`. -/
private def oneCertSet {m : ℕ} (x : BitString (pointerBits m)) (j : Fin (m + 1)) :
    Finset (Fin (pointerBits m)) :=
  (Finset.univ.biUnion fun i : Fin m => cellBitSet m i j) ∪
    (Finset.univ.image fun i : Fin m => valBit m (cellRowPtr x i j) (cellColPtr x i j))

/-- Agreement with `x` on `oneCertSet x j` preserves validity of column `j`. -/
private theorem isValidCol_of_eqOn_oneCertSet {m : ℕ} {x y : BitString (pointerBits m)}
    {j : Fin (m + 1)} (hj : IsValidCol x j)
    (hy : ∀ idx ∈ oneCertSet x j, y idx = x idx) : IsValidCol y j := by
  have hcell (i : Fin m) : ∀ idx ∈ cellBitSet m i j, y idx = x idx := fun idx hidx =>
    hy idx (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hidx⟩))
  refine ⟨fun i => (cellVal_eq_of_eqOn_cellBitSet (hcell i)).trans (hj.all_true i),
    fun i => cellColPtr_eq_of_eqOn_cellBitSet (hcell i) ▸ hj.colPtr_ne i,
    fun i₁ i₂ heq => hj.colPtr_inj (by
      dsimp only at heq
      rwa [cellColPtr_eq_of_eqOn_cellBitSet (hcell i₁),
        cellColPtr_eq_of_eqOn_cellBitSet (hcell i₂)] at heq),
    fun i => ?_⟩
  rw [cellRowPtr_eq_of_eqOn_cellBitSet (hcell i), cellColPtr_eq_of_eqOn_cellBitSet (hcell i)]
  exact (hy _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))).trans
    (hj.pointed_false i)

/-- Cardinality bound `(oneCertSet x j).card ≤ m * cellBits m + m`. -/
private theorem card_oneCertSet_le {m : ℕ} (x : BitString (pointerBits m)) (j : Fin (m + 1)) :
    (oneCertSet x j).card ≤ m * cellBits m + m := by
  refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact Finset.card_biUnion_le.trans (by simp [card_cellBitSet])
  · exact Finset.card_image_le.trans (by simp)

/-- **Near-linear unambiguous 1-certificate upper bound**: for every `m : ℕ`,
`UP₁(pointerFn m) ≤ m * cellBits m + m = O(m log m)`. -/
theorem unambiguousCertificateComplexityFor_pointerFn_true_le (m : ℕ) :
    unambiguousCertificateComplexityFor (pointerFn m) true ≤ m * cellBits m + m := by
  classical
  let oneCert : BitString (pointerBits m) → PartialAssignment (pointerBits m) := fun x =>
    if h : ∃ j : Fin (m + 1), IsValidCol x j then restrict x (oneCertSet x h.choose)
    else ofBitString x
  let 𝒞 := (Finset.univ.filter fun x : BitString (pointerBits m) => pointerFn m x = true).image
    oneCert
  refine unambiguousCertificateComplexityFor_le (𝒞 := 𝒞) ⟨?_, ?_⟩
  · intro C hC
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
    have hfx : pointerFn m x = true := (Finset.mem_filter.1 hx).2
    have hex : ∃ j : Fin (m + 1), IsValidCol x j := (pointerFn_eq_true_iff x).1 hfx
    simp only [oneCert, hex, ↓reduceDIte]
    refine ⟨by simpa [size] using card_oneCertSet_le x hex.choose, ?_⟩
    rw [← hfx, ← isCertificate_iff_forces_restrict]
    intro y hy
    rw [hfx, pointerFn_eq_true_iff]
    exact ⟨hex.choose, isValidCol_of_eqOn_oneCertSet hex.choose_spec hy⟩
  · intro y hy
    have hey : ∃ j : Fin (m + 1), IsValidCol y j := (pointerFn_eq_true_iff y).1 hy
    refine ⟨oneCert y, ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩),
      by simp [oneCert, hey, agrees_restrict_iff]⟩, ?_⟩
    rintro C ⟨hC, hA⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hC
    have hex : ∃ j : Fin (m + 1), IsValidCol x j :=
      (pointerFn_eq_true_iff x).1 (Finset.mem_filter.1 hx).2
    simp only [oneCert, hex, hey, ↓reduceDIte] at hA ⊢
    have hyx : ∀ idx ∈ oneCertSet x hex.choose, y idx = x idx := agrees_restrict_iff.1 hA
    have hj_eq : hex.choose = hey.choose :=
      isValidCol_unique (isValidCol_of_eqOn_oneCertSet hex.choose_spec hyx) hey.choose_spec
    have hset_eq : oneCertSet x hex.choose = oneCertSet y hey.choose := by
      rw [← hj_eq]
      have hcell (i : Fin m) : ∀ idx ∈ cellBitSet m i hex.choose, y idx = x idx := fun idx hidx =>
        hyx idx (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hidx⟩))
      unfold oneCertSet
      congr 1
      refine Finset.image_congr fun i _ => ?_
      rw [cellRowPtr_eq_of_eqOn_cellBitSet (hcell i), cellColPtr_eq_of_eqOn_cellBitSet (hcell i)]
    funext idx
    by_cases hidx : idx ∈ oneCertSet x hex.choose
    · simp [restrict, ← hset_eq, hidx, hyx idx hidx]
    · simp [restrict, ← hset_eq, hidx]

/-- Every `0`-input column `j` with `¬ IsValidCol x j` is refuted by a bit set of size at most
`2 * cellBits m`. -/
private theorem exists_col_refutation {m : ℕ} (x : BitString (pointerBits m)) (j : Fin (m + 1))
    (hnv : ¬ IsValidCol x j) :
    ∃ T : Finset (Fin (pointerBits m)), T.card ≤ 2 * cellBits m ∧
      ∀ y : BitString (pointerBits m), (∀ idx ∈ T, y idx = x idx) → ¬ IsValidCol y j := by
  classical
  have hpos : 1 ≤ cellBits m := by unfold cellBits; omega
  by_cases h1 : ∀ i : Fin m, cellVal x i j = true
  · by_cases h2 : ∀ i : Fin m, cellColPtr x i j ≠ j
    · by_cases h3 : Function.Injective (fun i : Fin m => cellColPtr x i j)
      · obtain ⟨i, hi⟩ : ∃ i : Fin m, cellVal x (cellRowPtr x i j) (cellColPtr x i j) = true := by
          by_contra! hall
          exact hnv ⟨h1, h2, h3, fun i => Bool.eq_false_iff.2 (hall i)⟩
        refine ⟨cellBitSet m i j ∪ {valBit m (cellRowPtr x i j) (cellColPtr x i j)}, ?_,
          fun y hy hyj => ?_⟩
        · have := Finset.card_union_le (cellBitSet m i j)
            {valBit m (cellRowPtr x i j) (cellColPtr x i j)}
          simp only [card_cellBitSet, Finset.card_singleton] at this
          omega
        · have hcell : ∀ idx ∈ cellBitSet m i j, y idx = x idx :=
            fun idx hidx => hy idx (Finset.mem_union_left _ hidx)
          have hfalse := hyj.pointed_false i
          rw [cellRowPtr_eq_of_eqOn_cellBitSet hcell,
            cellColPtr_eq_of_eqOn_cellBitSet hcell] at hfalse
          have hv : cellVal y (cellRowPtr x i j) (cellColPtr x i j) =
              cellVal x (cellRowPtr x i j) (cellColPtr x i j) :=
            hy _ (Finset.mem_union_right _ (Finset.mem_singleton_self _))
          grind
      · obtain ⟨i₁, i₂, heq, hne⟩ : ∃ i₁ i₂, cellColPtr x i₁ j = cellColPtr x i₂ j ∧ i₁ ≠ i₂ := by
          simpa [Function.Injective] using h3
        refine ⟨cellBitSet m i₁ j ∪ cellBitSet m i₂ j, ?_, fun y hy hyj => ?_⟩
        · have := Finset.card_union_le (cellBitSet m i₁ j) (cellBitSet m i₂ j)
          simp only [card_cellBitSet] at this
          omega
        · have hc₁ := cellColPtr_eq_of_eqOn_cellBitSet
            (fun idx hidx => hy idx (Finset.mem_union_left _ hidx))
          have hc₂ := cellColPtr_eq_of_eqOn_cellBitSet
            (fun idx hidx => hy idx (Finset.mem_union_right _ hidx))
          exact hne (hyj.colPtr_inj (by grind))
    · push Not at h2
      obtain ⟨i, hi⟩ := h2
      refine ⟨cellBitSet m i j, by rw [card_cellBitSet]; omega, fun y hy hyj =>
        hyj.colPtr_ne i ((cellColPtr_eq_of_eqOn_cellBitSet hy).trans hi)⟩
  · push Not at h1
    obtain ⟨i, hi⟩ := h1
    refine ⟨{valBit m i j}, by simp; omega, fun y hy hyj => ?_⟩
    exact hi ((hy _ (Finset.mem_singleton_self _)).symm.trans (hyj.all_true i))

/-- **Near-linear certificate complexity upper bound**: for every `m : ℕ`,
`C(pointerFn m) ≤ 2 * (m + 1) * cellBits m = O(m log m)`. -/
theorem certificateComplexity_pointerFn_le (m : ℕ) :
    certificateComplexity (pointerFn m) ≤ 2 * (m + 1) * cellBits m := by
  classical
  refine Finset.sup_le fun x _ => ?_
  by_cases hval : pointerFn m x = true
  · obtain ⟨jstar, hjstar⟩ := (pointerFn_eq_true_iff x).1 hval
    have hcert : IsCertificate (pointerFn m) x (oneCertSet x jstar) := fun y hy => by
      rw [hval, pointerFn_eq_true_iff]
      exact ⟨jstar, isValidCol_of_eqOn_oneCertSet hjstar hy⟩
    have hpos : 1 ≤ cellBits m := by unfold cellBits; omega
    nlinarith [card_oneCertSet_le x jstar, certificateComplexityAt_le hcert]
  · have hfalse : pointerFn m x = false := Bool.eq_false_iff.2 hval
    choose T hTcard hTref using fun j => exists_col_refutation x j
      ((pointerFn_eq_false_iff x).1 hfalse j)
    have hcert : IsCertificate (pointerFn m) x (Finset.univ.biUnion T) := fun y hy => by
      rw [hfalse, pointerFn_eq_false_iff]
      exact fun j => hTref j y fun idx hidx =>
        hy idx (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, hidx⟩)
    refine (certificateComplexityAt_le hcert).trans (Finset.card_biUnion_le.trans ?_)
    calc ∑ j : Fin (m + 1), (T j).card
        ≤ ∑ _j : Fin (m + 1), (2 * cellBits m) := by gcongr; exact hTcard _
      _ = 2 * (m + 1) * cellBits m := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring

/-! ### Tight polylogarithmic `D = Ω̃(UP₁²)` and `D = Ω̃(C²)` separations -/

/-- For `m ≥ 1`, `cellBits m` is bounded by `3 * (Nat.log 2 D(pointerFn m) + 1)`. -/
private theorem cellBits_le_three_mul_log_complexity {m : ℕ} (hm : 1 ≤ m) :
    cellBits m ≤ 3 * (Nat.log 2 (DecisionTree.complexity (pointerFn m)) + 1) := by
  have hm1_le_D : m + 1 ≤ DecisionTree.complexity (pointerFn m) := by
    have hD := le_complexity_pointerFn m
    have : 2 * (m + 1) ≤ m * (m + 3) := by nlinarith
    omega
  have h1 : Nat.clog 2 m ≤ Nat.clog 2 (m + 1) := Nat.clog_mono_right 2 (Nat.le_succ m)
  have h2 : Nat.clog 2 (m + 1) ≤ Nat.log 2 (m + 1) + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by omega) (m + 1)).le
  have h3 : Nat.log 2 (m + 1) ≤ Nat.log 2 (DecisionTree.complexity (pointerFn m)) :=
    Nat.log_mono_right hm1_le_D
  unfold cellBits
  omega

/-- For all `m : ℕ`, `m * m ≤ 2 * D(pointerFn m)`. -/
private theorem sq_le_two_mul_complexity_pointerFn (m : ℕ) :
    m * m ≤ 2 * DecisionTree.complexity (pointerFn m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hD := le_complexity_pointerFn m
    nlinarith [Nat.div_add_mod (m * (m + 3)) 2, Nat.mod_lt (m * (m + 3)) two_pos]

/-- Squaring a bound `x ≤ k * m * (Nat.log 2 D + 1)` with `m * m ≤ 2 * D`. -/
private theorem sq_le_of_le_mul_log {x m D : ℕ} (k : ℕ)
    (hx : x ≤ k * m * (Nat.log 2 D + 1)) (hsq : m * m ≤ 2 * D) :
    x ^ 2 ≤ 2 * k ^ 2 * D * (Nat.log 2 D + 1) ^ 2 := by
  calc x ^ 2 ≤ (k * m * (Nat.log 2 D + 1)) ^ 2 := by gcongr
    _ = k ^ 2 * (m * m) * (Nat.log 2 D + 1) ^ 2 := by ring
    _ ≤ k ^ 2 * (2 * D) * (Nat.log 2 D + 1) ^ 2 := by gcongr
    _ = 2 * k ^ 2 * D * (Nat.log 2 D + 1) ^ 2 := by ring

/-- **Polylogarithmic quadratic separation between deterministic query complexity and unambiguous
1-certificate complexity** ([GoosPitassiWatson2018], Theorem 5;
[AmbainisBalodisBelovsLeeSanthaSmotrovs2017], Section 1.2): for every `m : ℕ`,
`UP₁(pointerFn m)² ≤ 32 * D(pointerFn m) * (Nat.log 2 (D(pointerFn m)) + 1)²`,
i.e., `D(pointerFn m) = Ω̃(UP₁(pointerFn m)²)`. -/
theorem unambiguousCertificateComplexityFor_pointerFn_sq_le (m : ℕ) :
    unambiguousCertificateComplexityFor (pointerFn m) true ^ 2 ≤
      32 * DecisionTree.complexity (pointerFn m) *
        (Nat.log 2 (DecisionTree.complexity (pointerFn m)) + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hup : unambiguousCertificateComplexityFor (pointerFn 0) true = 0 :=
      Nat.eq_zero_of_le_zero
        (by simpa using unambiguousCertificateComplexityFor_pointerFn_true_le 0)
    simp [hup]
  · exact sq_le_of_le_mul_log 4
      (by nlinarith [cellBits_le_three_mul_log_complexity hm,
        unambiguousCertificateComplexityFor_pointerFn_true_le m])
      (sq_le_two_mul_complexity_pointerFn m)

/-- **Polylogarithmic quadratic separation between deterministic query complexity and two-sided
certificate complexity**: for every `m : ℕ`,
`C(pointerFn m)² ≤ 288 * D(pointerFn m) * (Nat.log 2 (D(pointerFn m)) + 1)²`,
i.e., `D(pointerFn m) = Ω̃(C(pointerFn m)²)`. -/
theorem certificateComplexity_pointerFn_sq_le (m : ℕ) :
    certificateComplexity (pointerFn m) ^ 2 ≤
      288 * DecisionTree.complexity (pointerFn m) *
        (Nat.log 2 (DecisionTree.complexity (pointerFn m)) + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hc : certificateComplexity (pointerFn 0) = 0 := Nat.eq_zero_of_le_zero
      (by simpa [pointerBits] using certificateComplexity_le_card (pointerFn 0))
    simp [hc]
  · exact sq_le_of_le_mul_log 12
      (by nlinarith [cellBits_le_three_mul_log_complexity hm, certificateComplexity_pointerFn_le m])
      (sq_le_two_mul_complexity_pointerFn m)

/-- Any sequence `X m` satisfying `X m ^ 2 ≤ 288 * D m * (Nat.log 2 (D m) + 1) ^ 2` with
`D m → ∞` eventually satisfies `(X m : ℝ) < (D m : ℝ) ^ α` for every `α > 1 / 2`. -/
private theorem eventually_lt_rpow_of_sq_le_mul_log_sq {X D : ℕ → ℕ}
    (hX : ∀ m, X m ^ 2 ≤ 288 * D m * (Nat.log 2 (D m) + 1) ^ 2)
    (hD_top : Filter.Tendsto D Filter.atTop Filter.atTop)
    {α : ℝ} (hα : 1 / 2 < α) :
    ∀ᶠ m in Filter.atTop, (X m : ℝ) < (D m : ℝ) ^ α := by
  set α₀ : ℝ := min α 1
  set ε : ℝ := α₀ - 1 / 2
  have hε : 0 < ε := by simp only [ε, α₀]; linarith [lt_min hα (by norm_num : (1 / 2 : ℝ) < 1)]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero.eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / 60)))
  filter_upwards [hD_top.eventually_ge_atTop (max 16 (Nat.ceil M))] with m hm
  have hd16 : 16 ≤ D m := (le_max_left ..).trans hm
  have hd_pos : (0 : ℝ) < (D m : ℝ) := by cast_linarith [hd16]
  have hlog_mul : 60 * Real.log (D m : ℝ) < (D m : ℝ) ^ ε := by
    have hbd := hM (D m : ℝ)
      ((Nat.le_ceil M).trans (by exact_mod_cast (le_max_right ..).trans hm))
    rw [div_lt_iff₀ (by positivity)] at hbd
    linarith
  have hlog2 : (Nat.log 2 (D m) : ℝ) ≤ 2 * Real.log (D m : ℝ) := by
    have hle := Real.log_le_log (by positivity)
      (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : D m ≠ 0) :
        (2 : ℝ) ^ Nat.log 2 (D m) ≤ (D m : ℝ))
    rw [Real.log_pow] at hle
    nlinarith [Real.log_two_gt_d9]
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (D m : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (by positivity)
      (by cast_linarith [hd16, Real.exp_one_lt_d9] : Real.exp 1 ≤ (D m : ℝ))
  have hX_sq : (X m : ℝ) ^ 2 ≤ 288 * (D m : ℝ) * (Nat.log 2 (D m) + 1 : ℝ) ^ 2 := by
    exact_mod_cast hX m
  have hpow_eq : (D m : ℝ) * ((D m : ℝ) ^ ε) ^ 2 = ((D m : ℝ) ^ α₀) ^ 2 := by
    rw [← Real.rpow_natCast ((D m : ℝ) ^ ε) 2, ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat,
      ← Real.rpow_one_add' hd_pos.le (by positivity : (1 : ℝ) + ε * 2 ≠ 0),
      ← Real.rpow_natCast ((D m : ℝ) ^ α₀) 2, ← Real.rpow_mul hd_pos.le, Nat.cast_ofNat]
    congr 1
    simp only [ε]
    ring
  have hα_le : (D m : ℝ) ^ α₀ ≤ (D m : ℝ) ^ α :=
    Real.rpow_le_rpow_of_exponent_le (by cast_linarith [hd16]) (min_le_left α 1)
  have hlt_sq : (X m : ℝ) ^ 2 < ((D m : ℝ) ^ α) ^ 2 := by
    nlinarith [Real.rpow_pos_of_pos hd_pos α₀,
      show (Nat.log 2 (D m) + 1 : ℝ) < (D m : ℝ) ^ ε / 20 by linarith,
      show 288 * (Nat.log 2 (D m) + 1 : ℝ) ^ 2 < ((D m : ℝ) ^ ε) ^ 2 by nlinarith]
  nlinarith [Real.rpow_pos_of_pos hd_pos α]

/-- Deterministic query complexity of `pointerFn m` tends to `∞` as `m → ∞`. -/
private theorem tendsto_complexity_pointerFn :
    Filter.Tendsto (fun m => DecisionTree.complexity (pointerFn m)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono (fun m => by
    dsimp only [id]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Nat.zero_le _
    · have hD := le_complexity_pointerFn m
      nlinarith [Nat.div_add_mod (m * (m + 3)) 2, Nat.mod_lt (m * (m + 3)) two_pos])
    Filter.tendsto_id

/-- **Asymptotic quadratic separation between deterministic query complexity and unambiguous
1-certificate complexity** ([GoosPitassiWatson2018], Theorem 5;
[AmbainisBalodisBelovsLeeSanthaSmotrovs2017], Section 1.2): for every exponent `α > 1 / 2`,
eventually `(UP₁(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`. -/
theorem eventually_unambiguousCertificateComplexityFor_lt_complexity_rpow {α : ℝ}
    (hα : 1 / 2 < α) :
    ∀ᶠ m in Filter.atTop, (unambiguousCertificateComplexityFor (pointerFn m) true : ℝ) <
      (DecisionTree.complexity (pointerFn m) : ℝ) ^ α :=
  eventually_lt_rpow_of_sq_le_mul_log_sq
    (fun m => (unambiguousCertificateComplexityFor_pointerFn_sq_le m).trans (by
      gcongr
      norm_num))
    tendsto_complexity_pointerFn hα

/-- **Asymptotic quadratic separation between deterministic query complexity and two-sided
certificate complexity**: for every exponent `α > 1 / 2`, eventually
`(C(pointerFn m) : ℝ) < (D(pointerFn m) : ℝ) ^ α`. -/
theorem eventually_certificateComplexity_lt_complexity_rpow {α : ℝ} (hα : 1 / 2 < α) :
    ∀ᶠ m in Filter.atTop, (certificateComplexity (pointerFn m) : ℝ) <
      (DecisionTree.complexity (pointerFn m) : ℝ) ^ α :=
  eventually_lt_rpow_of_sq_le_mul_log_sq
    certificateComplexity_pointerFn_sq_le tendsto_complexity_pointerFn hα

end Cslib.QueryComplexity
