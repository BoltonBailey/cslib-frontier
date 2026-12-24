/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism.Basic
public import CslibFrontier.GameTheory.ResourceAllocation.KellyMechanism.NashEquilibrium
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kelly's proportional allocation mechanism and the `3/4` efficiency theorem

This module re-exports the Kelly single-resource allocation model and competitive equilibrium theory
(`KellyMechanism.Basic`), the price-anticipating Nash equilibrium, `GAME` optimization problem,
and variational inequality (`KellyMechanism.NashEquilibrium`), and proves the headline
Johari–Tsitsiklis `3/4` worst-case efficiency guarantee and its tightness on linear-utility
instances ([JohariTsitsiklis2004]; [Johari2007], §21.2, Theorem 21.4, pp. 549–551;
[RoughgardenTardos2007], §17.2.4, Example 17.6, pp. 453–454).

## Main definitions

* `Cslib.GameTheory.KellyGame.kellyTightGame`, `Cslib.GameTheory.KellyGame.twoToOneLinearGame`:
  explicit linear tightness families approaching efficiency ratio `3/4` ([RoughgardenTardos2007],
  Example 17.6, pp. 453–454; [Johari2007], Theorem 21.4, pp. 549–551).

## Main results

* `Cslib.GameTheory.KellyGame.IsNashEquilibrium.three_fourths_welfare_le`: the Johari–Tsitsiklis
  `3/4` worst-case efficiency guarantee ([JohariTsitsiklis2004]; [Johari2007], Theorem 21.4,
  pp. 549–551).
* `Cslib.GameTheory.KellyGame.twoToOneLinearGame_spec`,
  `Cslib.GameTheory.KellyGame.exists_nash_welfare_lt_three_fourths_add`: exact `n / (2n - 1)`
  equilibrium analysis of Example 17.6 ([RoughgardenTardos2007], pp. 453–454) and tightness of `3/4`
  to within every `ε > 0` on linear utilities ([JohariTsitsiklis2004]; [Johari2007], Theorem 21.4,
  pp. 549–551).

## References

* [Johari2007]
* [JohariTsitsiklis2004]
* [Kelly1997]
* [RoughgardenTardos2007]
-/

public section

open Set

namespace Cslib.GameTheory

namespace KellyGame

variable {ι : Type*}

/-! ### Johari–Tsitsiklis `3/4` worst-case efficiency theorem (Theorem 21.4) -/

section Efficiency

variable [Fintype ι]

/-- Linear core of the Johari–Tsitsiklis `3/4` bound: under the Nash first-order conditions for
nonnegative slopes `α_i`, `3/4 · ∑_i α_i x_i ≤ ∑_i α_i d_i`. -/
private theorem linear_three_fourths_bound [Nonempty ι] {C μ : ℝ} (hC : 0 < C)
    {α d x : ι → ℝ} (hα : ∀ i, 0 ≤ α i) (hd0 : ∀ i, 0 ≤ d i) (hsum_d : ∑ i, d i = C)
    (hle : ∀ i, α i * (1 - d i / C) ≤ μ) (heq : ∀ i, 0 < d i → α i * (1 - d i / C) = μ)
    (hx0 : ∀ i, 0 ≤ x i) (hsum_x : ∑ i, x i ≤ C) :
    3 / 4 * ∑ i, α i * x i ≤ ∑ i, α i * d i := by
  classical
  obtain ⟨k, hkmax⟩ := Finite.exists_max α
  have hopt_ub : ∑ i, α i * x i ≤ α k * C :=
    calc ∑ i, α i * x i
        ≤ ∑ i, α k * x i :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hkmax i) (hx0 i)
      _ = α k * ∑ i, x i := (Finset.mul_sum ..).symm
      _ ≤ α k * C := mul_le_mul_of_nonneg_left hsum_x (hα k)
  have hterm_ge : ∀ i, μ * d i ≤ α i * d i := fun i => by
    rcases eq_or_lt_of_le (hd0 i) with h0 | hpos
    · rw [← h0, mul_zero, mul_zero]
    · have := heq i hpos
      have : 0 ≤ α i * (d i / C) := mul_nonneg (hα i) (div_nonneg (hd0 i) hC.le)
      exact mul_le_mul_of_nonneg_right (by nlinarith) (hd0 i)
  have herase : C - d k = ∑ i ∈ Finset.univ.erase k, d i := by
    linarith [Finset.add_sum_erase Finset.univ d (Finset.mem_univ k)]
  have hrest_ge : μ * (C - d k) ≤ ∑ i ∈ Finset.univ.erase k, α i * d i :=
    calc μ * (C - d k)
        = ∑ i ∈ Finset.univ.erase k, μ * d i := by rw [herase, Finset.mul_sum]
      _ ≤ ∑ i ∈ Finset.univ.erase k, α i * d i := Finset.sum_le_sum fun i _ => hterm_ge i
  set z := d k / C
  have hdk_eq : d k = C * z := by
    simp only [z]
    field_simp
  have h1z : 0 ≤ 1 - z := sub_nonneg.mpr <| (div_le_one hC).mpr <|
    hsum_d ▸ Finset.single_le_sum (fun i _ => hd0 i) (Finset.mem_univ k)
  have hrest_z : α k * C * (1 - z) ^ 2 ≤ μ * (C - d k) := by
    have hC1z : C - d k = C * (1 - z) := by
      rw [hdk_eq]
      ring
    rw [hC1z]
    have := mul_le_mul_of_nonneg_right (hle k) (mul_nonneg hC.le h1z)
    nlinarith
  have hsplit := Finset.add_sum_erase Finset.univ (fun i => α i * d i) (Finset.mem_univ k)
  have hquad : 3 / 4 ≤ z + (1 - z) ^ 2 := by nlinarith [sq_nonneg (z - 1 / 2)]
  calc 3 / 4 * ∑ i, α i * x i
      ≤ 3 / 4 * (α k * C) := by linarith
    _ ≤ (z + (1 - z) ^ 2) * (α k * C) := mul_le_mul_of_nonneg_right hquad (mul_nonneg (hα k) hC.le)
    _ = α k * (C * z) + α k * C * (1 - z) ^ 2 := by ring
    _ ≤ ∑ i, α i * d i := by
        rw [← hdk_eq]
        linarith

/-- **Johari–Tsitsiklis `3/4` worst-case efficiency theorem** ([JohariTsitsiklis2004];
[Johari2007], §21.2, Theorem 21.4): for positive capacity and admissible utilities with
`U_i(0) ≥ 0`, every price-anticipating Nash equilibrium `w` of Kelly's proportional allocation
mechanism achieves at least `3/4` of the aggregate welfare of any feasible allocation `x`. -/
theorem IsNashEquilibrium.three_fourths_welfare_le [DecidableEq ι] {G : KellyGame ι}
    (hU : ∀ i, IsAdmissibleUtility (G.utility i))
    (hU0 : ∀ i, 0 ≤ G.utility i 0) {w : ι → ℝ} (hne : G.IsNashEquilibrium w)
    {x : ι → ℝ} (hx : G.IsFeasibleAllocation x) :
    3 / 4 * G.welfare x ≤ G.welfare (G.allocation w) := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · simp [welfare]
  · have hC := hne.capacity_pos
    obtain ⟨hw, _, hle, heq⟩ := (isNashEquilibrium_iff_kkt hC hU).mp hne
    set d := G.allocation w
    set α : ι → ℝ := fun i => derivWithin (G.utility i) (Ici 0) (d i)
    have hd0 : ∀ i, 0 ≤ d i := G.allocation_nonneg hC.le hw
    have hlin := linear_three_fourths_bound hC (fun i => ((hU i).derivWithin_pos (hd0 i)).le)
      hd0 (hne.sum_allocation_eq_capacity fun j => (hU j).strictMonoOn)
      hle heq hx.1 hx.2
    have hsum_x : G.welfare x ≤ G.welfare d + ∑ i, α i * x i - ∑ i, α i * d i := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
        (hU i).le_add_derivWithin (hd0 i) (hx.1 i)
      simp only [welfare, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h ⊢
      linarith
    have hsum_0 : 0 ≤ G.welfare d - ∑ i, α i * d i := by
      simpa only [welfare, Finset.sum_sub_distrib] using
        Finset.sum_nonneg (s := Finset.univ) (f := fun i => G.utility i (d i) - α i * d i)
          fun i _ => by linarith [(hU i).le_add_derivWithin (hd0 i) le_rfl, hU0 i]
    linarith

end Efficiency

/-! ### Explicit tightness family approaching `3/4` -/

section Tightness

private theorem twoTierLinearGame_isNashEquilibrium [Fintype ι] [DecidableEq ι] (i₀ : ι)
    {a b w₀ w₁ W : ℝ} (ha : 0 < a) (hb : 0 < b) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    (hsum : w₀ + ((Fintype.card ι - 1 : ℕ) : ℝ) * w₁ = W)
    (h0_lt : w₀ < W) (h1_lt : w₁ < W)
    (hfoc₀ : a * (1 - w₀ / W) = W) (hfoc₁ : b * (1 - w₁ / W) = W) :
    (twoTierLinearGame i₀ a b).IsNashEquilibrium (fun i => if i = i₀ then w₀ else w₁) := by
  set G := twoTierLinearGame i₀ a b
  set w : ι → ℝ := fun i => if i = i₀ then w₀ else w₁
  have hW_pos : 0 < W := hw₀.trans_lt h0_lt
  have hsum_w : ∑ i, w i = W := by
    simpa [w, Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i₀⟩)] using
      (Fintype.sum_ite_mem_const ({i₀} : Finset ι) w₀ w₁).trans (by
        simpa [Nat.cast_sub (Fintype.card_pos_iff.mpr ⟨i₀⟩)] using hsum)
  have hprice : G.price w = W := by simp [price, G, twoTierLinearGame, hsum_w]
  have halloc : ∀ i, G.allocation w i = if i = i₀ then w₀ / W else w₁ / W :=
    twoTierLinearGame_allocation_twoTier i₀ a b hsum
  rw [isNashEquilibrium_iff_kkt (by simp [twoTierLinearGame])
    (twoTierLinearGame_admissible i₀ ha hb)]
  have hfoc : ∀ i, derivWithin (G.utility i) (Ici 0) (G.allocation w i) *
      (1 - G.allocation w i / G.capacity) = G.price w := fun i => by
    rw [hprice, halloc i]
    dsimp only [G, twoTierLinearGame]
    split_ifs
    · rw [derivWithin_linear (div_nonneg hw₀ hW_pos.le), div_one]
      exact hfoc₀
    · rw [derivWithin_linear (div_nonneg hw₁ hW_pos.le), div_one]
      exact hfoc₁
  refine ⟨fun i => ?_, fun i => ?_,
    fun i => (hfoc i).le, fun i _ => hfoc i⟩
  · dsimp only [w]
    split_ifs <;> assumption
  have hlt : w i < W := by
    dsimp only [w]
    split_ifs <;> assumption
  linarith [Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)]

/-- The `(n + 1)`-user linear-utility Kelly game of capacity `1` with `U_0(x) = x` and
`U_i(x) = (n / (2 n - 1)) · x` for `i ≠ 0`. For `n ≥ 2`, its unique Nash equilibrium has welfare
`3/4 + 1 / (4 (2 n - 1))` against optimal welfare `1`. -/
@[expose] noncomputable def kellyTightGame (n : ℕ) : KellyGame (Fin (n + 1)) where
  capacity := 1
  utility := fun i x => if i = 0 then x else ((n : ℝ) / (2 * (n : ℝ) - 1)) * x

/-- The explicit Nash equilibrium bid vector for `kellyTightGame n`: `w_0 = 1/4` and
`w_i = 1 / (4 n)` for `i ≠ 0`. -/
@[expose] noncomputable def kellyTightBid (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i => if i = 0 then 1 / 4 else 1 / (4 * (n : ℝ))

/-- Exact equilibrium and efficiency analysis of `kellyTightGame n` for `n ≥ 2`: admissible linear
utilities, unique Nash equilibrium `kellyTightBid n`, optimal welfare `1`, and Nash welfare
`3/4 + 1 / (4 (2 n - 1))`. -/
theorem kellyTightGame_spec {n : ℕ} (hn : 2 ≤ n) :
    (∀ i, IsAdmissibleUtility ((kellyTightGame n).utility i)) ∧
    (∀ i, (kellyTightGame n).utility i 0 = 0) ∧
    (kellyTightGame n).IsNashEquilibrium (kellyTightBid n) ∧
    (kellyTightGame n).IsSocialOptimum (Pi.single (M := fun _ => ℝ) (0 : Fin (n + 1)) 1) ∧
    (kellyTightGame n).welfare (Pi.single (M := fun _ => ℝ) (0 : Fin (n + 1)) 1) = 1 ∧
    (kellyTightGame n).welfare ((kellyTightGame n).allocation (kellyTightBid n)) =
      3 / 4 + 1 / (4 * (2 * (n : ℝ) - 1)) := by
  have h2n1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by cast_linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by cast_linarith
  have hb_pos : 0 < (n : ℝ) / (2 * (n : ℝ) - 1) := div_pos hn_pos h2n1
  have hb_le : (n : ℝ) / (2 * (n : ℝ) - 1) ≤ 1 := (div_le_one h2n1).mpr (by cast_linarith)
  have hG : kellyTightGame n = twoTierLinearGame (0 : Fin (n + 1)) 1
      ((n : ℝ) / (2 * (n : ℝ) - 1)) := by
    unfold kellyTightGame twoTierLinearGame
    congr 1
    funext i x
    split_ifs <;> ring
  rw [hG]
  have hsum : (1 / 4 : ℝ) + ((Fintype.card (Fin (n + 1)) - 1 : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) =
      1 / 2 := by
    simp only [Fintype.card_fin, Nat.add_sub_cancel]
    field_simp [hn_pos.ne']
    ring
  have hfoc₁ : ((n : ℝ) / (2 * (n : ℝ) - 1)) * (1 - 1 / (4 * (n : ℝ)) / (1 / 2)) = 1 / 2 := by
    have h1 : (1 : ℝ) - 1 / (4 * (n : ℝ)) / (1 / 2) = (2 * (n : ℝ) - 1) / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne']
      ring
    rw [h1]
    field_simp [h2n1.ne', hn_pos.ne']
    exact div_self (by linarith)
  have hne : (twoTierLinearGame (0 : Fin (n + 1)) 1 ((n : ℝ) / (2 * (n : ℝ) - 1))).IsNashEquilibrium
      (kellyTightBid n) :=
    twoTierLinearGame_isNashEquilibrium 0 zero_lt_one hb_pos (by norm_num) (by positivity) hsum
      (by norm_num) (one_div_lt_one_div_of_lt zero_lt_two (by linarith))
      (by norm_num) hfoc₁
  obtain ⟨hopt, hopt_w⟩ := twoTierLinearGame_isSocialOptimum (0 : Fin (n + 1)) zero_le_one hb_le
  have halloc : (twoTierLinearGame (0 : Fin (n + 1)) 1 ((n : ℝ) / (2 * (n : ℝ) - 1))).allocation
      (kellyTightBid n) = fun i => if i = 0 then (1 / 4 : ℝ) / (1 / 2) else
        (1 / (4 * (n : ℝ))) / (1 / 2) :=
    funext (twoTierLinearGame_allocation_twoTier 0 1 _ hsum)
  refine ⟨twoTierLinearGame_admissible 0 zero_lt_one hb_pos,
    fun i => by simp [twoTierLinearGame], hne, hopt, hopt_w, ?_⟩
  rw [halloc, twoTierLinearGame_welfare_twoTier]
  simp only [Fintype.card_fin, Nat.add_sub_cancel]
  field_simp [h2n1.ne', hn_pos.ne']
  ring

/-- **Tightness of the `3/4` efficiency bound** ([JohariTsitsiklis2004]; [Johari2007], §21.2,
Theorem 21.4): for every `ε > 0`, there exists a finite linear-utility Kelly game whose unique
Nash equilibrium achieves strictly less than `(3/4 + ε)` times the optimal social welfare. -/
theorem exists_nash_welfare_lt_three_fourths_add {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (G : KellyGame (Fin (n + 1))) (w x : Fin (n + 1) → ℝ),
      0 < G.capacity ∧
      (∀ i, IsAdmissibleUtility (G.utility i)) ∧
      (∀ i, 0 ≤ G.utility i 0) ∧
      G.IsNashEquilibrium w ∧
      G.IsSocialOptimum x ∧
      0 < G.welfare x ∧
      G.welfare (G.allocation w) < (3 / 4 + ε) * G.welfare x := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (8 * ε) + 1)
  set n := max N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  obtain ⟨hU, hU0, hne, hopt, hopt_w, hne_w⟩ := kellyTightGame_spec hn2
  refine ⟨n, kellyTightGame n, kellyTightBid n, Pi.single (M := fun _ => ℝ) 0 1,
    by simp [kellyTightGame], hU, fun i => (hU0 i).ge, hne, hopt, by linarith, ?_⟩
  rw [hopt_w, hne_w, mul_one, add_lt_add_iff_left, div_lt_iff₀ (by cast_linarith only [hn2])]
  have h2 : 1 < ((n : ℝ) - 1) * (8 * ε) :=
    (div_lt_iff₀ (by positivity)).mp (by cast_linarith only [hN, show N ≤ n from le_max_left N 2])
  nlinarith

/-- The `n`-user fixed-slope linear resource allocation game of [RoughgardenTardos2007],
Example 17.6 (pp. 453–454): capacity `1`, user `0` has utility `U_0(x) = 2 * x`, and all other
`n - 1` users have utility `U_i(x) = x`. -/
@[expose] def twoToOneLinearGame (n : ℕ) : KellyGame (Fin n) where
  capacity := 1
  utility := fun i x => if i.val = 0 then 2 * x else x

/-- The unique Nash equilibrium bid vector for `twoToOneLinearGame n` (`n ≥ 2`):
`b_0 = 2 n (n - 1) / (2 n - 1)^2` and `b_i = 2 (n - 1) / (2 n - 1)^2` for `i ≠ 0`
([RoughgardenTardos2007], Example 17.6, pp. 453–454). -/
@[expose] noncomputable def twoToOneLinearBid (n : ℕ) : Fin n → ℝ :=
  fun i =>
    if i.val = 0 then 2 * (n : ℝ) * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ^ 2
    else 2 * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ^ 2

/-- **Exact equilibrium and efficiency analysis of Example 17.6** ([RoughgardenTardos2007],
§17.2.4, pp. 453–454): for `n ≥ 2` users with `C = 1`, `U_0(x) = 2 x`, and `U_i(x) = x` (`i ≠ 0`),
the unique Nash equilibrium `twoToOneLinearBid n` allocates `n / (2n - 1)` to user `0` and
`1 / (2n - 1)` to each remaining user, attaining welfare `(3n - 1) / (2n - 1)` against optimal
welfare `2` (efficiency ratio `3 / 4 + 1 / (4 (2n - 1)) → 3 / 4`). -/
theorem twoToOneLinearGame_spec {n : ℕ} (hn : 2 ≤ n) :
    let i₀ : Fin n := ⟨0, by omega⟩
    (∀ i, IsAdmissibleUtility ((twoToOneLinearGame n).utility i)) ∧
    (twoToOneLinearGame n).IsNashEquilibrium (twoToOneLinearBid n) ∧
    (∀ w, (twoToOneLinearGame n).IsNashEquilibrium w → w = twoToOneLinearBid n) ∧
    (twoToOneLinearGame n).allocation (twoToOneLinearBid n) i₀ = (n : ℝ) / (2 * (n : ℝ) - 1) ∧
    (∀ i : Fin n, i ≠ i₀ →
      (twoToOneLinearGame n).allocation (twoToOneLinearBid n) i = 1 / (2 * (n : ℝ) - 1)) ∧
    (twoToOneLinearGame n).IsSocialOptimum (Pi.single (M := fun _ => ℝ) i₀ 1) ∧
    (twoToOneLinearGame n).welfare (Pi.single (M := fun _ => ℝ) i₀ 1) = 2 ∧
    (twoToOneLinearGame n).welfare
        ((twoToOneLinearGame n).allocation (twoToOneLinearBid n)) =
      (3 * (n : ℝ) - 1) / (2 * (n : ℝ) - 1) := by
  intro i₀
  have hden : (0 : ℝ) < 2 * (n : ℝ) - 1 := by cast_linarith
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := by cast_linarith
  have hi0_iff (i : Fin n) : i.val = 0 ↔ i = i₀ := by simp [i₀, Fin.ext_iff]
  have hG : twoToOneLinearGame n = twoTierLinearGame i₀ 2 1 := by
    unfold twoToOneLinearGame twoTierLinearGame
    congr 1
    funext i x
    simp only [hi0_iff]
    split_ifs <;> ring
  have hbid : twoToOneLinearBid n = fun i =>
      if i = i₀ then 2 * (n : ℝ) * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ^ 2
      else 2 * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ^ 2 :=
    funext fun i => by simp only [twoToOneLinearBid, hi0_iff]
  rw [hG, hbid]
  have hcard_cast : ((Fintype.card (Fin n) - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Fintype.card_fin, Nat.cast_sub (by omega), Nat.cast_one]
  set w₀ := 2 * (n : ℝ) * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ^ 2
  set w₁ := 2 * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) ^ 2
  set W := 2 * ((n : ℝ) - 1) / (2 * (n : ℝ) - 1)
  have hsum : w₀ + ((Fintype.card (Fin n) - 1 : ℕ) : ℝ) * w₁ = W := by
    rw [hcard_cast]
    dsimp only [w₀, w₁, W]
    field_simp [hden.ne']
    ring
  have hw₀_div : w₀ / W = (n : ℝ) / (2 * (n : ℝ) - 1) := by
    dsimp only [w₀, W]
    field_simp [hden.ne', hnm1.ne']
  have hw₁_div : w₁ / W = 1 / (2 * (n : ℝ) - 1) := by
    dsimp only [w₁, W]
    field_simp [hden.ne', hnm1.ne']
  have hU := twoTierLinearGame_admissible i₀ two_pos zero_lt_one
  have hw₀_lt : w₀ < W := by
    dsimp only [w₀, W]
    rw [div_lt_div_iff₀ (pow_pos hden 2) hden]
    cast_nlinarith
  have hw₁_lt : w₁ < W := by
    dsimp only [w₁, W]
    rw [div_lt_div_iff₀ (pow_pos hden 2) hden]
    cast_nlinarith
  have hfoc₀ : 2 * (1 - w₀ / W) = W := by
    rw [hw₀_div]
    dsimp only [W]
    field_simp [hden.ne']
    ring
  have hfoc₁ : 1 * (1 - w₁ / W) = W := by
    rw [hw₁_div]
    dsimp only [W]
    field_simp [hden.ne']
    ring
  have hne : (twoTierLinearGame i₀ 2 1).IsNashEquilibrium (fun i => if i = i₀ then w₀ else w₁) :=
    twoTierLinearGame_isNashEquilibrium i₀ two_pos zero_lt_one (by positivity) (by positivity) hsum
      hw₀_lt hw₁_lt hfoc₀ hfoc₁
  have huniq : ∀ w, (twoTierLinearGame i₀ 2 1).IsNashEquilibrium w →
      w = fun i => if i = i₀ then w₀ else w₁ := by
    obtain ⟨wStar, _, hwStar_uniq⟩ :=
      (existsUnique_isNashEquilibrium (G := twoTierLinearGame i₀ 2 1) (by simpa using hn)
        (by simp [twoTierLinearGame]) hU).1
    exact fun w hw => (hwStar_uniq w hw).trans (hwStar_uniq _ hne).symm
  have halloc : (twoTierLinearGame i₀ 2 1).allocation (fun i => if i = i₀ then w₀ else w₁) =
      fun i => if i = i₀ then (n : ℝ) / (2 * (n : ℝ) - 1) else 1 / (2 * (n : ℝ) - 1) :=
    funext fun i => by
      rw [twoTierLinearGame_allocation_twoTier i₀ 2 1 hsum i, hw₀_div, hw₁_div]
  obtain ⟨hopt, hopt_w⟩ := twoTierLinearGame_isSocialOptimum i₀ (a := 2) (b := 1) two_pos.le
    (by norm_num)
  refine ⟨hU, hne, huniq, by simp [halloc], fun i hi => by simp [halloc, hi], hopt, hopt_w, ?_⟩
  rw [halloc, twoTierLinearGame_welfare_twoTier, hcard_cast]
  field_simp [hden.ne']
  ring

end Tightness

end KellyGame

end Cslib.GameTheory
