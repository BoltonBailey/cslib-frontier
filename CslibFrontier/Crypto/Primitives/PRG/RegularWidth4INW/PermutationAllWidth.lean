/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.PRG.RegularWidth4INW.DyadicSpine
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Finset.Variance
import CslibFrontier.Foundations.Data.List.FoldlIdx
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Self-contained all-width permutation ROBP INW theorem

A representation-theory-free proof that the classical binary Impagliazzo–Nisan–Wigderson (INW)
generator fools every ordered **permutation** read-once branching program of arbitrary width
`W ≥ 2` and length `n ≤ 2 ^ r` to error `|A| (W - |A|) C_perm(W) λ` whenever the tower spectral
expansion satisfies `λ ≤ λ_perm(W)`, completely independent of `n`:

1. **Gap-cut orbit contraction (`normSq_sub_conjVec_ge_of_orbitProj_eq_zero`)**:
   Conjugating a sequence of `m` permutation ROBP blocks by cumulative all-zeros base permutations
   `τ_j`, every vector `v₀` orthogonal to the orbit subspace `V_{Orb(G)}` of the generated group
   `G` satisfies `‖v₀‖₂² - ‖v̂_m‖₂² ≥ (1 / (8 W³)) ‖v₀‖₂²` whenever each block's generator
   transition matrix approximates the uniform transition matrix within `η = 1 / (16 W⁴)`
   entrywise.
2. **Orbit co-rank double induction (`sum_sqrt_normSq_drop_le`)**:
   Lexicographic induction on `(k, m)` where `k = W - |Orb(G)|` is the orbit co-rank bounds the
   total `ℓ²`-drop square-root sum `∑_j √(‖v_{j-1}‖₂² - ‖v_j‖₂²) ≤ K_W(k) ‖v₀ - P_{Orb(G)} v₀‖₂`.
3. **Closure of `SR(W, Perm_W, r, C_perm(W))` (`spineReplacement_perm`) and all-width fooling
   (`inw_fools_permutation_robp`)**:
   Combining the orbit co-rank bound with Vector EML closes `SpineReplacement` by induction on `r`,
   yielding error `≤ |A| (W - |A|) C_perm(W) λ` for all ordered width-`W` permutation ROBPs.

## Main definitions

* `Cslib.Crypto.PRG.RegularWidth4INW.permConst`,
  `Cslib.Crypto.PRG.RegularWidth4INW.permLambdaMax`: explicit width-`W` permutation INW fooling
  constant and spectral threshold (characterized quantitatively by `permConst_mul_permLambdaMax`,
  `permConst_le`, and `inv_le_permLambdaMax`).

## Main results

* `Cslib.Crypto.PRG.RegularWidth4INW.spineReplacement_perm`: closure of `SpineReplacement` for
  permutation ROBPs of any width `W ≥ 2`.
* `Cslib.Crypto.PRG.RegularWidth4INW.inw_fools_permutation_robp`,
  `Cslib.Crypto.PRG.RegularWidth4INW.inw_fools_permutation_robp_bool`: all-width binary INW
  distributional fooling for ordered permutation ROBPs.

## Scope and relationship to references

* [KNP2011] (ECCC TR10-113, Section 1.3 pp. 5–6 and Section 3 Theorem 8 pp. 11–13) proves that
  the explicit INW generator fools group products over any finite group `G` (`|G| ≥ 4`, embedding
  `|G| ≤ 3` into `S_3`) in `ℓ²`-distance `‖Rnd_w - D_w^Γ‖₂ ≤ δ` via approximate-convolution
  formulas on `G` with seed length `O(log n · (|G|¹² + log(1/δ)))` and linear-space evaluation,
  which via `G = S_W` covers width-`W` permutation ROBPs. This module proves state-acceptance /
  transition-entry distributional fooling directly on `Fin W` for every `W ≥ 2` over any abstract
  `INW.Tower` with `T.AllSpectralLe lam` (`lam ≤ permLambdaMax W`) via a representation-theory-free
  orbit co-rank double induction (with `W^{O(W)}` width constant rather than `2^{O((W!)^{12})}`;
  full-group fooling for any finite group `G` follows at width `W = |G|` per Section 1.3, p. 6).
* Scope is distributional fooling against `ReadOnceProgram (2 ^ r) (Fin W) Bool`: no specific
  explicit expander family, seed-length bound, or linear-space Turing-machine evaluation
  certificate is proved here (matching `CslibFrontier.Crypto.Primitives.PRG.INW`).

## References

* [R. Impagliazzo, N. Nisan, A. Wigderson, *Pseudorandomness for network
  algorithms*][ImpagliazzoNisanWigderson1994]
* [M. Koucký, P. Nimbhorkar, P. Pudlák, *Pseudorandom Generators for Group Products*][KNP2011]
-/

public section

namespace Cslib.Crypto.PRG.RegularWidth4INW

open Cslib Cslib.BitString Cslib.BranchingPrograms Cslib.Crypto.PRG.INW Cslib.RotationMap Finset
open scoped BigOperators

/-! ### Explicit width-`W` permutation contraction constants -/

/-- Contraction factor `β_W = √(1 - 1 / (8 W³))`. -/
private noncomputable def permBeta (W : ℕ) : ℝ :=
  Real.sqrt (1 - 1 / (8 * (W : ℝ) ^ 3))

/-- Recursive orbit co-rank constant `K_W(0) = 0`, `K_W(k + 1) = (K_W(k) + 1) / (1 - β_W)`. -/
private noncomputable def permK (W : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (permK W k + 1) / (1 - permBeta W)

/-- Width-`W` permutation INW constant `C_perm(W) = (√W / 2) * K_W(W - 1)`. -/
noncomputable def permConst (W : ℕ) : ℝ :=
  Real.sqrt W / 2 * permK W (W - 1)

/-- Width-`W` spectral threshold `λ_perm(W) = 1 / (16 W⁴ (W - 1) C_perm(W))`. -/
noncomputable def permLambdaMax (W : ℕ) : ℝ :=
  1 / (16 * (W : ℝ) ^ 4 * ((W : ℝ) - 1) * permConst W)

private theorem inv_eight_cube_lt_one {W : ℕ} (hW : 2 ≤ W) :
    1 / (8 * (W : ℝ) ^ 3) < 1 := by
  have hW' : (2 : ℝ) ≤ W := by cast_linarith [hW]
  rw [div_lt_one (by positivity)]
  nlinarith [sq_nonneg ((W : ℝ) - 2)]

private theorem permBeta_pos {W : ℕ} (hW : 2 ≤ W) : 0 < permBeta W :=
  Real.sqrt_pos.mpr (sub_pos.mpr (inv_eight_cube_lt_one hW))

private theorem permBeta_lt_one {W : ℕ} (hW : 2 ≤ W) : permBeta W < 1 :=
  (Real.sqrt_lt' one_pos).mpr (by linarith [show (0 : ℝ) < 1 / (8 * (W : ℝ) ^ 3) by positivity])

private theorem one_sub_permBeta_pos {W : ℕ} (hW : 2 ≤ W) : 0 < 1 - permBeta W :=
  sub_pos.mpr (permBeta_lt_one hW)

private theorem permK_nonneg {W : ℕ} (hW : 2 ≤ W) (k : ℕ) : 0 ≤ permK W k := by
  induction k with
  | zero => simp [permK]
  | succ k ih => exact div_nonneg (by linarith) (one_sub_permBeta_pos hW).le

private theorem permK_pos {W : ℕ} (hW : 2 ≤ W) {k : ℕ} (hk : 1 ≤ k) : 0 < permK W k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact div_pos (by linarith [permK_nonneg hW m]) (one_sub_permBeta_pos hW)

private theorem permK_mono {W : ℕ} (hW : 2 ≤ W) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    permK W k₁ ≤ permK W k₂ :=
  monotone_nat_of_le_succ (fun k => by
    rw [permK, le_div_iff₀ (one_sub_permBeta_pos hW)]
    nlinarith [permBeta_pos hW, permK_nonneg hW k]) hk

private theorem permK_succ_eq {W : ℕ} (hW : 2 ≤ W) (k : ℕ) :
    permK W k + 1 + permBeta W * permK W (k + 1) = permK W (k + 1) := by
  have hmul : permK W (k + 1) * (1 - permBeta W) = permK W k + 1 :=
    div_mul_cancel₀ _ (one_sub_permBeta_pos hW).ne'
  linarith

private theorem inv_one_sub_permBeta_le {W : ℕ} (hW : 2 ≤ W) :
    1 / (1 - permBeta W) ≤ 16 * (W : ℝ) ^ 3 := by
  have hsq : permBeta W ^ 2 = 1 - 1 / (8 * (W : ℝ) ^ 3) :=
    Real.sq_sqrt (by linarith [inv_eight_cube_lt_one hW])
  have hge : 1 / (8 * (W : ℝ) ^ 3) ≤ 2 * (1 - permBeta W) := by
    nlinarith [permBeta_lt_one hW, hsq]
  rw [div_le_iff₀ (one_sub_permBeta_pos hW)]
  have hmul := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 8 * (W : ℝ) ^ 3)
  rw [mul_one_div_cancel (by positivity : 8 * (W : ℝ) ^ 3 ≠ 0)] at hmul
  linarith

private theorem permK_add_one_le {W : ℕ} (hW : 2 ≤ W) (k : ℕ) :
    permK W k + 1 ≤ (16 * (W : ℝ) ^ 3 + 1) ^ k := by
  induction k with
  | zero => simp [permK]
  | succ k ih =>
    have hbase : 1 ≤ (16 * (W : ℝ) ^ 3 + 1) ^ k :=
      one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    have hstep : permK W (k + 1) ≤ (16 * (W : ℝ) ^ 3 + 1) ^ k * (16 * (W : ℝ) ^ 3) := by
      rw [permK, div_eq_mul_one_div]
      exact mul_le_mul ih (inv_one_sub_permBeta_le hW)
        (div_nonneg zero_le_one (one_sub_permBeta_pos hW).le) (by positivity)
    rw [pow_succ]
    linarith

theorem permConst_pos {W : ℕ} (hW : 2 ≤ W) : 0 < permConst W := by
  have h1 : 0 < Real.sqrt W := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < permK W (W - 1) := permK_pos hW (by omega)
  unfold permConst
  positivity

theorem permLambdaMax_pos {W : ℕ} (hW : 2 ≤ W) : 0 < permLambdaMax W := by
  have hC := permConst_pos hW
  have : (0 : ℝ) < (W : ℝ) - 1 := by cast_linarith [hW]
  unfold permLambdaMax
  positivity

/-- Exact product identity `permConst W * permLambdaMax W = 1 / (16 W⁴ (W - 1))`, ensuring that
the fooling error at `lam = permLambdaMax W` is at most `#A * (W - #A) / (16 W⁴ (W - 1)) < 1`. -/
theorem permConst_mul_permLambdaMax {W : ℕ} (hW : 2 ≤ W) :
    permConst W * permLambdaMax W = 1 / (16 * (W : ℝ) ^ 4 * ((W : ℝ) - 1)) := by
  unfold permLambdaMax
  have hC : permConst W ≠ 0 := (permConst_pos hW).ne'
  have hW1 : (W : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by cast_linarith [hW] : (W : ℝ) ≠ 1)
  have hW0 : (W : ℝ) ≠ 0 := by positivity
  field_simp

/-- Explicit upper bound `permConst W ≤ (W / 2) * (16 W³ + 1) ^ (W - 1)`. -/
theorem permConst_le {W : ℕ} (hW : 2 ≤ W) :
    permConst W ≤ (W : ℝ) / 2 * (16 * (W : ℝ) ^ 3 + 1) ^ (W - 1) := by
  have hsqrt : Real.sqrt W ≤ W :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [show (2 : ℝ) ≤ W by exact_mod_cast hW]⟩
  exact mul_le_mul (by linarith) (by linarith [permK_add_one_le hW (W - 1)])
    (permK_nonneg hW (W - 1)) (by positivity)

/-- Explicit rational lower bound on the spectral threshold `permLambdaMax W`, allowing external
clients to discharge `lam ≤ permLambdaMax W` for concrete expanders with `lam > 0`. -/
theorem inv_le_permLambdaMax {W : ℕ} (hW : 2 ≤ W) :
    1 / (8 * (W : ℝ) ^ 5 * ((W : ℝ) - 1) * (16 * (W : ℝ) ^ 3 + 1) ^ (W - 1)) ≤
      permLambdaMax W := by
  unfold permLambdaMax
  have hW1 : (0 : ℝ) < (W : ℝ) - 1 := by cast_linarith [hW]
  have hC := permConst_pos hW
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc 16 * (W : ℝ) ^ 4 * ((W : ℝ) - 1) * permConst W
      ≤ 16 * (W : ℝ) ^ 4 * ((W : ℝ) - 1) * ((W : ℝ) / 2 * (16 * (W : ℝ) ^ 3 + 1) ^ (W - 1)) :=
        mul_le_mul_of_nonneg_left (permConst_le hW) (by positivity)
    _ = 8 * (W : ℝ) ^ 5 * ((W : ℝ) - 1) * (16 * (W : ℝ) ^ 3 + 1) ^ (W - 1) := by ring

/-! ### Elementary orbit partitions and projections on `Fin W` -/

section Orbits

variable {W : ℕ}

open Classical in
/-- The orbit of `u` under a permutation subgroup `H ≤ S_W`. -/
private noncomputable def orbitFinset (H : Subgroup (Equiv.Perm (Fin W))) (u : Fin W) :
    Finset (Fin W) :=
  univ.filter fun z => ∃ g ∈ H, g u = z

private theorem mem_orbitFinset {H : Subgroup (Equiv.Perm (Fin W))} {u z : Fin W} :
    z ∈ orbitFinset H u ↔ ∃ g ∈ H, g u = z := by
  classical
  simp [orbitFinset]

private theorem mem_orbitFinset_self (H : Subgroup (Equiv.Perm (Fin W))) (u : Fin W) :
    u ∈ orbitFinset H u :=
  mem_orbitFinset.mpr ⟨1, H.one_mem, rfl⟩

private theorem perm_mem_orbitFinset {H : Subgroup (Equiv.Perm (Fin W))} {p : Equiv.Perm (Fin W)}
    (hp : p ∈ H) {u z : Fin W} (hz : z ∈ orbitFinset H u) : p z ∈ orbitFinset H u := by
  obtain ⟨k, hk, rfl⟩ := mem_orbitFinset.mp hz
  exact mem_orbitFinset.mpr ⟨p * k, H.mul_mem hp hk, rfl⟩

private theorem orbitFinset_card_ne_zero (H : Subgroup (Equiv.Perm (Fin W))) (u : Fin W) :
    (#(orbitFinset H u) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨u, mem_orbitFinset_self H u⟩)

private theorem orbitFinset_eq_of_mem {H : Subgroup (Equiv.Perm (Fin W))} {u z : Fin W}
    (hz : z ∈ orbitFinset H u) : orbitFinset H z = orbitFinset H u := by
  obtain ⟨g, hg, rfl⟩ := mem_orbitFinset.mp hz
  ext y
  simp only [mem_orbitFinset]
  exact ⟨fun ⟨h, hh, hy⟩ => ⟨h * g, H.mul_mem hh hg, hy⟩,
    fun ⟨h, hh, hy⟩ => ⟨h * g⁻¹, H.mul_mem hh (H.inv_mem hg), by simpa using hy⟩⟩

private theorem orbitFinset_subset_of_le {H₁ H₂ : Subgroup (Equiv.Perm (Fin W))} (hle : H₁ ≤ H₂)
    (u : Fin W) : orbitFinset H₁ u ⊆ orbitFinset H₂ u := fun _ hz => by
  obtain ⟨g, hg, rfl⟩ := mem_orbitFinset.mp hz
  exact mem_orbitFinset.mpr ⟨g, hle hg, rfl⟩

private theorem orbitFinset_disjoint_or_eq (H : Subgroup (Equiv.Perm (Fin W))) (u v : Fin W) :
    Disjoint (orbitFinset H u) (orbitFinset H v) ∨ orbitFinset H u = orbitFinset H v := by
  by_cases h : Disjoint (orbitFinset H u) (orbitFinset H v)
  · exact Or.inl h
  · obtain ⟨z, hzu, hzv⟩ := Finset.not_disjoint_iff.mp h
    exact Or.inr ((orbitFinset_eq_of_mem hzu).symm.trans (orbitFinset_eq_of_mem hzv))

open Classical in
/-- Number of orbits of `H ≤ S_W` on `Fin W`. -/
private noncomputable def numOrbits (H : Subgroup (Equiv.Perm (Fin W))) : ℕ :=
  #(univ.image (orbitFinset H))

/-- Orbit co-rank `W - |Orb(H)|`. -/
private noncomputable def orbitCoRank (H : Subgroup (Equiv.Perm (Fin W))) : ℕ :=
  W - numOrbits H

private theorem numOrbits_le (H : Subgroup (Equiv.Perm (Fin W))) : numOrbits H ≤ W := by
  classical
  exact Finset.card_image_le.trans (by simp)

open Classical in
private theorem orbitCoRank_le (hW : 1 ≤ W) (H : Subgroup (Equiv.Perm (Fin W))) :
    orbitCoRank H ≤ W - 1 :=
  Nat.sub_le_sub_left (Finset.card_pos.mpr (Finset.Nonempty.image ⟨⟨0, by omega⟩, mem_univ _⟩ _)) W

private noncomputable def orbitMergeMap (H₂ : Subgroup (Equiv.Perm (Fin W))) :
    Finset (Fin W) → Finset (Fin W) :=
  fun O => if h : O.Nonempty then orbitFinset H₂ h.choose else ∅

private theorem orbitMergeMap_apply {H₁ H₂ : Subgroup (Equiv.Perm (Fin W))} (hle : H₁ ≤ H₂)
    (u : Fin W) : orbitMergeMap H₂ (orbitFinset H₁ u) = orbitFinset H₂ u := by
  have hne : (orbitFinset H₁ u).Nonempty := ⟨u, mem_orbitFinset_self H₁ u⟩
  simp only [orbitMergeMap, dite_eq_left hne]
  exact orbitFinset_eq_of_mem (orbitFinset_subset_of_le hle u hne.choose_spec)

private theorem image_orbitFinset_subset_merge {H₁ H₂ : Subgroup (Equiv.Perm (Fin W))}
    (hle : H₁ ≤ H₂) :
    univ.image (orbitFinset H₂) ⊆ (univ.image (orbitFinset H₁)).image (orbitMergeMap H₂) := by
  intro O₂ hO₂
  obtain ⟨u, _, rfl⟩ := mem_image.mp hO₂
  exact mem_image.mpr ⟨orbitFinset H₁ u, mem_image_of_mem _ (mem_univ u), orbitMergeMap_apply hle u⟩

private theorem numOrbits_anti {H₁ H₂ : Subgroup (Equiv.Perm (Fin W))} (hle : H₁ ≤ H₂) :
    numOrbits H₂ ≤ numOrbits H₁ :=
  (Finset.card_le_card (image_orbitFinset_subset_merge hle)).trans Finset.card_image_le

private theorem orbitFinset_eq_of_le_of_numOrbits_eq {H₁ H₂ : Subgroup (Equiv.Perm (Fin W))}
    (hle : H₁ ≤ H₂) (hcard : numOrbits H₁ = numOrbits H₂) (u : Fin W) :
    orbitFinset H₁ u = orbitFinset H₂ u := by
  unfold numOrbits at hcard
  have hcard_eq : #((univ.image (orbitFinset H₁)).image (orbitMergeMap H₂)) =
      #(univ.image (orbitFinset H₁)) :=
    le_antisymm Finset.card_image_le
      (hcard ▸ Finset.card_le_card (image_orbitFinset_subset_merge hle))
  have hinj := Finset.injOn_of_card_image_eq hcard_eq
  refine Finset.Subset.antisymm (orbitFinset_subset_of_le hle u) fun z hz => ?_
  have heq := hinj (mem_image_of_mem _ (mem_univ z)) (mem_image_of_mem _ (mem_univ u))
    (by rw [orbitMergeMap_apply hle, orbitMergeMap_apply hle, orbitFinset_eq_of_mem hz])
  exact heq ▸ mem_orbitFinset_self H₁ z

private theorem numOrbits_bot : numOrbits (⊥ : Subgroup (Equiv.Perm (Fin W))) = W := by
  unfold numOrbits
  have horb (u : Fin W) : orbitFinset (⊥ : Subgroup (Equiv.Perm (Fin W))) u = {u} := by
    ext z
    simp [mem_orbitFinset, eq_comm]
  rw [image_congr fun u _ => horb u, Finset.card_image_of_injective _ Finset.singleton_injective,
    card_univ, Fintype.card_fin]

private theorem orbitCoRank_eq_zero_imp {H : Subgroup (Equiv.Perm (Fin W))}
    (h0 : orbitCoRank H = 0) {g : Equiv.Perm (Fin W)} (hg : g ∈ H) : g = 1 := by
  have hnum : numOrbits H = W := by
    have := numOrbits_le H
    unfold orbitCoRank at h0
    omega
  have heq := orbitFinset_eq_of_le_of_numOrbits_eq (bot_le : (⊥ : Subgroup _) ≤ H)
    (numOrbits_bot.trans hnum.symm)
  refine Equiv.ext fun u => ?_
  obtain ⟨k, hk, hku⟩ := mem_orbitFinset.mp (heq u ▸ mem_orbitFinset.mpr ⟨g, hg, rfl⟩)
  rw [Subgroup.mem_bot.mp hk] at hku
  exact hku.symm

/-- Orthogonal projection onto the subspace `V_{Orb(H)}` of functions constant on each orbit. -/
private noncomputable def orbitProj (H : Subgroup (Equiv.Perm (Fin W))) (v : Fin W → ℝ) :
    Fin W → ℝ :=
  fun u => (∑ z ∈ orbitFinset H u, v z) / #(orbitFinset H u)

private theorem orbitProj_eq_of_mem {H : Subgroup (Equiv.Perm (Fin W))} (v : Fin W → ℝ)
    {u z : Fin W} (hz : z ∈ orbitFinset H u) : orbitProj H v z = orbitProj H v u := by
  simp only [orbitProj, orbitFinset_eq_of_mem hz]

private theorem sum_orbitFinset_eq_zero_of_orbitProj {H : Subgroup (Equiv.Perm (Fin W))}
    {v : Fin W → ℝ} (hv : orbitProj H v = 0) (u : Fin W) :
    ∑ z ∈ orbitFinset H u, v z = 0 := by
  have h0 := congrFun hv u
  simp only [orbitProj, Pi.zero_apply, div_eq_zero_iff] at h0
  exact h0.resolve_right (orbitFinset_card_ne_zero H u)

private theorem sum_orbit_sub_orbitProj (H : Subgroup (Equiv.Perm (Fin W))) (v : Fin W → ℝ)
    (u : Fin W) : ∑ z ∈ orbitFinset H u, (v z - orbitProj H v z) = 0 := by
  rw [sum_sub_distrib, sum_congr rfl fun z hz => orbitProj_eq_of_mem v hz, sum_const,
    nsmul_eq_mul, orbitProj, mul_div_cancel₀ _ (orbitFinset_card_ne_zero H u), sub_self]

private theorem sum_eq_sum_orbits (H : Subgroup (Equiv.Perm (Fin W))) (f : Fin W → ℝ) :
    ∑ u : Fin W, f u = ∑ O ∈ (by classical exact univ.image (orbitFinset H)), ∑ z ∈ O, f z := by
  classical
  conv_lhs =>
    rw [show (univ : Finset (Fin W)) = (univ.image (orbitFinset H)).biUnion id from
      Finset.ext fun u => by
        simp only [mem_biUnion, mem_image, mem_univ, true_and, id_eq, true_iff]
        exact ⟨orbitFinset H u, ⟨u, rfl⟩, mem_orbitFinset_self H u⟩]
  refine Finset.sum_biUnion fun O₁ hO₁ O₂ hO₂ hne => ?_
  obtain ⟨u₁, _, rfl⟩ := mem_image.mp hO₁
  obtain ⟨u₂, _, rfl⟩ := mem_image.mp hO₂
  exact (orbitFinset_disjoint_or_eq H u₁ u₂).resolve_right hne

private theorem sum_mul_orbitProj_eq_zero (H : Subgroup (Equiv.Perm (Fin W)))
    {w v : Fin W → ℝ} (hw : orbitProj H w = 0) :
    ∑ u : Fin W, w u * orbitProj H v u = 0 := by
  classical
  rw [sum_eq_sum_orbits H]
  refine sum_eq_zero fun O hO => ?_
  obtain ⟨u, _, rfl⟩ := mem_image.mp hO
  rw [sum_congr rfl fun z hz => congrArg (w z * ·) (orbitProj_eq_of_mem v hz), ← sum_mul,
    sum_orbitFinset_eq_zero_of_orbitProj hw u, zero_mul]

private theorem orbitProj_eq_zero_of_sub (H : Subgroup (Equiv.Perm (Fin W))) (v : Fin W → ℝ) :
    orbitProj H (fun u => v u - orbitProj H v u) = 0 := funext fun u => by
  change (∑ z ∈ orbitFinset H u, (v z - orbitProj H v z)) / #(orbitFinset H u) = 0
  rw [sum_orbit_sub_orbitProj, zero_div]

private theorem normSq_add_orbitProj (H : Subgroup (Equiv.Perm (Fin W)))
    {w : Fin W → ℝ} (v : Fin W → ℝ) (hw : orbitProj H w = 0) :
    ∑ u : Fin W, (w u + orbitProj H v u) ^ 2 =
      ∑ u : Fin W, w u ^ 2 + ∑ u : Fin W, orbitProj H v u ^ 2 := by
  simp_rw [add_sq, sum_add_distrib, mul_assoc, ← mul_sum,
    sum_mul_orbitProj_eq_zero H hw, mul_zero, add_zero]

private theorem normSq_sub_orbitProj_le (H : Subgroup (Equiv.Perm (Fin W))) (v : Fin W → ℝ) :
    ∑ u : Fin W, (v u - orbitProj H v u) ^ 2 ≤ ∑ u : Fin W, v u ^ 2 :=
  (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg (orbitProj H v _))).trans_eq <| by
    simpa only [sub_add_cancel] using (normSq_add_orbitProj H v (orbitProj_eq_zero_of_sub H v)).symm

/-- Permutation transition matrix `(1[g u = v])`. -/
private def permMat (g : Equiv.Perm (Fin W)) (u v : Fin W) : ℝ :=
  if g u = v then 1 else 0

private theorem vecMulMat_permMat (v : Fin W → ℝ) (g : Equiv.Perm (Fin W)) (z : Fin W) :
    vecMulMat v (permMat g) z = v (g.symm z) := by
  simp only [vecMulMat, permMat, mul_ite, mul_one, mul_zero, ← Equiv.eq_symm_apply,
    sum_ite_eq', mem_univ, ↓reduceIte]

private theorem vecMulMat_expect_permMat {S : Type*} [Fintype S]
    (v : Fin W → ℝ) (gs : S → Equiv.Perm (Fin W)) (z : Fin W) :
    vecMulMat v (fun u z => 𝔼 s : S, permMat (gs s) u z) z = 𝔼 s : S, v ((gs s).symm z) := by
  simp only [vecMulMat, mul_expect, ← expect_sum_comm]
  exact expect_congr rfl fun s _ => vecMulMat_permMat v (gs s) z

private theorem normSq_vecMulMat_permMat (v : Fin W → ℝ) (g : Equiv.Perm (Fin W)) :
    ∑ z : Fin W, vecMulMat v (permMat g) z ^ 2 = ∑ z : Fin W, v z ^ 2 := by
  simp_rw [vecMulMat_permMat]
  exact Equiv.sum_comp g.symm fun z => v z ^ 2

private theorem normSq_vecMulMat_expect_perm_le {S : Type*} [Fintype S] [Nonempty S]
    (v : Fin W → ℝ) (gs : S → Equiv.Perm (Fin W)) :
    ∑ z : Fin W, vecMulMat v (fun u z => 𝔼 s : S, permMat (gs s) u z) z ^ 2 ≤
      ∑ z : Fin W, v z ^ 2 := by
  simp_rw [vecMulMat_expect_permMat]
  calc ∑ z : Fin W, (𝔼 s : S, v ((gs s).symm z)) ^ 2
      ≤ ∑ z : Fin W, 𝔼 s : S, v ((gs s).symm z) ^ 2 :=
        sum_le_sum fun z _ => sq_expect_le_expect_sq univ _
    _ = 𝔼 s : S, ∑ z : Fin W, v ((gs s).symm z) ^ 2 := (expect_sum_comm ..).symm
    _ = ∑ z : Fin W, v z ^ 2 := by
        simp_rw [Equiv.sum_comp (gs _).symm fun z => v z ^ 2, Fintype.expect_const]

private theorem orbitProj_vecMulMat_expect_perm {S : Type*} [Fintype S] [Nonempty S]
    {H : Subgroup (Equiv.Perm (Fin W))} (v : Fin W → ℝ) (gs : S → Equiv.Perm (Fin W))
    (hgs : ∀ s, gs s ∈ H) :
    let P : Fin W → Fin W → ℝ := fun u z => 𝔼 s : S, permMat (gs s) u z
    orbitProj H (vecMulMat v P) = orbitProj H v ∧ vecMulMat (orbitProj H v) P = orbitProj H v := by
  refine ⟨funext fun u => ?_, funext fun z => ?_⟩
  · simp only [orbitProj, vecMulMat_expect_permMat]
    rw [← expect_sum_comm]
    congr 1
    refine (expect_congr rfl fun s _ =>
      Finset.sum_nbij' (fun z => (gs s).symm z) (fun z => gs s z)
        (fun _ hz => perm_mem_orbitFinset (H.inv_mem (hgs s)) hz)
        (fun _ hz => perm_mem_orbitFinset (hgs s) hz)
        (fun _ _ => Equiv.apply_symm_apply _ _) (fun _ _ => Equiv.symm_apply_apply _ _)
        (fun _ _ => rfl)).trans (Fintype.expect_const _)
  · rw [vecMulMat_expect_permMat]
    exact (expect_congr rfl fun s _ => orbitProj_eq_of_mem v
      (mem_orbitFinset.mpr ⟨(gs s)⁻¹, H.inv_mem (hgs s), rfl⟩)).trans (Fintype.expect_const _)

end Orbits

/-! ### Internal `PermBlock` and gap-cut orbit contraction -/

/-- A permutation ROBP block of width `W` paired with an arbitrary finite bit-string sampler, used
internally to prove orbit co-rank contraction along a dyadic spine. -/
private structure PermBlock (W : ℕ) where
  /-- Number of internal permutation layers. -/
  len : ℕ
  /-- Internal permutation transition at each layer and bit. -/
  layer : Fin len → Bool → Equiv.Perm (Fin W)
  /-- Sample space generating inputs to this block. -/
  Seed : Type
  /-- Finiteness of `Seed`. -/
  [instFintypeSeed : Fintype Seed]
  /-- Nonemptiness of `Seed`. -/
  [instNonemptySeed : Nonempty Seed]
  /-- Input bit-string sampler. -/
  sample : Seed → BitString len

attribute [instance] PermBlock.instFintypeSeed PermBlock.instNonemptySeed

namespace PermBlock

variable {W : ℕ}

/-- Forward permutation computed by block `B` on bit string `x`. -/
private def evalPerm (B : PermBlock W) (x : BitString B.len) : Equiv.Perm (Fin W) :=
  Fin.foldl B.len (fun σ i => B.layer i (x i) * σ) 1

/-- All-zeros base permutation `σ = M_B(0^{len})`. -/
private def basePerm (B : PermBlock W) : Equiv.Perm (Fin W) :=
  B.evalPerm (fun _ => false)

/-- Generator transition matrix `M̃_B(u, v) = 𝔼_s 1[B.evalPerm (B.sample s) u = v]`. -/
private noncomputable def genMat (B : PermBlock W) (u v : Fin W) : ℝ :=
  𝔼 s : B.Seed, if B.evalPerm (B.sample s) u = v then 1 else 0

/-- Uniform transition matrix `M̄_B(u, v) = 𝔼_x 1[B.evalPerm x u = v]`. -/
private noncomputable def unifMat (B : PermBlock W) (u v : Fin W) : ℝ :=
  𝔼 x : BitString B.len, if B.evalPerm x u = v then 1 else 0

/-- Cumulative all-zeros base permutation `τ_j = σ_{j-1} * ... * σ_0`. -/
private def cumBase {m : ℕ} (B : Fin m → PermBlock W) : (j : ℕ) → j ≤ m → Equiv.Perm (Fin W)
  | 0, _ => 1
  | j + 1, hj => (B ⟨j, hj⟩).basePerm * cumBase B j (Nat.le_of_lt hj)

/-- Conjugated permutation `τ_{j+1}⁻¹ * M_{L_j}(x) * τ_j` (equals `1` on `x = 0`). -/
private def conjPerm {m : ℕ} (B : Fin m → PermBlock W) (j : Fin m)
    (x : BitString (B j).len) : Equiv.Perm (Fin W) :=
  (cumBase B (j.val + 1) j.isLt).symm * (B j).evalPerm x * cumBase B j.val (Nat.le_of_lt j.isLt)

/-- Subgroup generated by all conjugated permutations across blocks `0, ..., m - 1`. -/
private def blockSubgroup {m : ℕ} (B : Fin m → PermBlock W) : Subgroup (Equiv.Perm (Fin W)) :=
  Subgroup.closure {g | ∃ (j : Fin m) (x : BitString (B j).len), g = conjPerm B j x}

/-- Evolution `v_j = v₀ M̃_0 ⋯ M̃_{j-1}` along a sequence of `m` permutation blocks. -/
private noncomputable def evolVec {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ) :
    (j : ℕ) → j ≤ m → Fin W → ℝ
  | 0, _ => v₀
  | j + 1, hj => vecMulMat (evolVec B v₀ j (Nat.le_of_lt hj)) (B ⟨j, hj⟩).genMat

/-- Conjugated evolution `v̂_j(u) = v_j(τ_j u)`. -/
private noncomputable def conjVec {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    (j : ℕ) (hj : j ≤ m) : Fin W → ℝ :=
  fun u => evolVec B v₀ j hj (cumBase B j hj u)

private theorem normSq_conjVec {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    (j : ℕ) (hj : j ≤ m) :
    ∑ u : Fin W, conjVec B v₀ j hj u ^ 2 = ∑ u : Fin W, evolVec B v₀ j hj u ^ 2 :=
  Equiv.sum_comp (cumBase B j hj) fun u => evolVec B v₀ j hj u ^ 2

private theorem conjVec_zero {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ) :
    conjVec B v₀ 0 (Nat.zero_le m) = v₀ := rfl

private theorem permMat_conjPerm {m : ℕ} (B : Fin m → PermBlock W) (j : Fin m)
    (x : BitString (B j).len) (u z : Fin W) :
    permMat (conjPerm B j x) u z =
      permMat ((B j).evalPerm x) (cumBase B j.val (Nat.le_of_lt j.isLt) u)
        (cumBase B (j.val + 1) j.isLt z) := by
  simp only [permMat, conjPerm, Equiv.Perm.mul_apply, Equiv.symm_apply_eq]

private theorem conjVec_succ {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    (j : Fin m) :
    conjVec B v₀ (j.val + 1) j.isLt =
      vecMulMat (conjVec B v₀ j.val (Nat.le_of_lt j.isLt))
        (fun u z => 𝔼 s : (B j).Seed, permMat (conjPerm B j ((B j).sample s)) u z) := by
  funext z
  simp only [conjVec, evolVec, vecMulMat, genMat]
  rw [← Equiv.sum_comp (cumBase B j.val (Nat.le_of_lt j.isLt))]
  exact sum_congr rfl fun u _ => congrArg _ (expect_congr rfl fun s _ =>
    (permMat_conjPerm B j ((B j).sample s) u z).symm)

private theorem normSq_evolVec_anti {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    (j : Fin m) :
    ∑ u : Fin W, evolVec B v₀ (j.val + 1) j.isLt u ^ 2 ≤
      ∑ u : Fin W, evolVec B v₀ j.val (Nat.le_of_lt j.isLt) u ^ 2 :=
  normSq_vecMulMat_expect_perm_le _ fun s => (B j).evalPerm ((B j).sample s)

private theorem normSq_conjVec_anti_le {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ m) :
    ∑ u : Fin W, conjVec B v₀ j hj u ^ 2 ≤ ∑ u : Fin W, conjVec B v₀ i (hij.trans hj) u ^ 2 := by
  rw [normSq_conjVec, normSq_conjVec]
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (normSq_evolVec_anti B v₀ ⟨j, hj⟩).trans (ih (by omega) (by omega))

/-- Internal cumulative bit-0 bases inside a single block `B` starting from `τ`. -/
private def innerBase (B : PermBlock W) (τ : Equiv.Perm (Fin W)) :
    (t : ℕ) → t ≤ B.len → Equiv.Perm (Fin W)
  | 0, _ => τ
  | t + 1, ht => B.layer ⟨t, ht⟩ false * innerBase B τ t (Nat.le_of_lt ht)

private theorem innerBase_eq_evalPerm_mul (B : PermBlock W) (τ : Equiv.Perm (Fin W)) :
    ∀ (t : ℕ) (ht : t ≤ B.len),
      innerBase B τ t ht =
        Fin.foldl t (fun σ i => B.layer ⟨i.val, by omega⟩ false * σ) 1 * τ
  | 0, _ => by simp [innerBase]
  | t + 1, ht => by
    rw [innerBase, innerBase_eq_evalPerm_mul B τ t (Nat.le_of_lt ht), Fin.foldl_succ_last,
      ← mul_assoc]
    rfl

private theorem innerBase_end (B : PermBlock W) (τ : Equiv.Perm (Fin W)) :
    innerBase B τ B.len le_rfl = B.basePerm * τ :=
  innerBase_eq_evalPerm_mul B τ B.len le_rfl

/-- Internal conjugated bit-1 permutation `π_t = γ_{t+1}⁻¹ * δ_{t,1} * γ_t`. -/
private def innerPi (B : PermBlock W) (τ : Equiv.Perm (Fin W)) (t : Fin B.len) :
    Equiv.Perm (Fin W) :=
  (innerBase B τ (t.val + 1) t.isLt).symm * B.layer t true *
    innerBase B τ t.val (Nat.le_of_lt t.isLt)

/-- Telescoping factorization: `γ_t⁻¹ * prefix(x, t) * τ = ∏_{s < t} π_s^{x_s}`. -/
private theorem inner_telescope (B : PermBlock W) (τ : Equiv.Perm (Fin W)) (x : BitString B.len) :
    ∀ (t : ℕ) (ht : t ≤ B.len),
      (innerBase B τ t ht).symm *
          Fin.foldl t (fun σ i => B.layer ⟨i.val, by omega⟩ (x ⟨i.val, by omega⟩) * σ) 1 * τ =
        Fin.foldl t (fun σ i =>
          (if x ⟨i.val, by omega⟩ then innerPi B τ ⟨i.val, by omega⟩ else 1) * σ) 1
  | 0, _ => by
    ext u
    simp [innerBase]
  | t + 1, ht => by
    simp only [Fin.foldl_succ_last, Fin.val_castSucc, Fin.val_last]
    rw [← inner_telescope B τ x t (Nat.le_of_lt ht)]
    set γt := innerBase B τ t (Nat.le_of_lt ht)
    set γt1 := innerBase B τ (t + 1) ht
    have hstep : γt1.symm * B.layer ⟨t, ht⟩ (x ⟨t, ht⟩) * γt =
        if x ⟨t, ht⟩ then innerPi B τ ⟨t, ht⟩ else 1 := by
      cases hx : x ⟨t, ht⟩
      · change (B.layer ⟨t, ht⟩ false * γt)⁻¹ * B.layer ⟨t, ht⟩ false * γt = 1
        simp [mul_inv_rev, mul_assoc]
      · simp only [↓reduceIte, innerPi, γt, γt1]
    rw [← hstep]
    exact Equiv.ext fun u => by simp [Equiv.Perm.mul_apply]

private theorem conjPerm_eq_foldl_innerPi {m : ℕ} (B : Fin m → PermBlock W) (j : Fin m)
    (x : BitString (B j).len) :
    conjPerm B j x = Fin.foldl (B j).len (fun σ i =>
      (if x i then innerPi (B j) (cumBase B j.val (Nat.le_of_lt j.isLt)) i else 1) * σ) 1 := by
  have htel := inner_telescope (B j) (cumBase B j.val (Nat.le_of_lt j.isLt)) x (B j).len le_rfl
  rwa [innerBase_end] at htel

private theorem innerPi_eq_conjPerm {m : ℕ} (B : Fin m → PermBlock W) (j : Fin m)
    (t : Fin (B j).len) :
    innerPi (B j) (cumBase B j.val (Nat.le_of_lt j.isLt)) t =
      conjPerm B j (fun i => decide (i = t)) := by
  set τ := cumBase B j.val (Nat.le_of_lt j.isLt)
  have hfold : ∀ (k : ℕ) (hk : k ≤ (B j).len),
      Fin.foldl k (fun σ i =>
        (if decide ((⟨i.val, by omega⟩ : Fin (B j).len) = t)
          then innerPi (B j) τ ⟨i.val, by omega⟩ else 1) * σ) 1 =
      if t.val < k then innerPi (B j) τ t else 1 := fun k => by
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      simp only [Fin.foldl_succ_last, Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_lt hk)]
      rcases lt_trichotomy t.val k with h | h | h
      · simp [Fin.ext_iff, h.ne', h, show t.val < k + 1 by omega]
      · have hfeq : (⟨k, hk⟩ : Fin (B j).len) = t := Fin.ext h.symm
        simp [hfeq, h]
      · simp [Fin.ext_iff, h.ne, not_lt.mpr h.le, show ¬ t.val < k + 1 by omega]
  rw [conjPerm_eq_foldl_innerPi]
  simpa only [t.isLt, ↓reduceIte] using (hfold (B j).len le_rfl).symm

/-- Recursive uniform internal walk `w_0 = v`, `w_{t+1}(z) = (w_t(z) + w_t(π_t⁻¹ z)) / 2`. -/
private noncomputable def innerWalk (B : PermBlock W) (τ : Equiv.Perm (Fin W)) (v : Fin W → ℝ) :
    (t : ℕ) → t ≤ B.len → Fin W → ℝ
  | 0, _ => v
  | t + 1, ht => fun z =>
      (innerWalk B τ v t (Nat.le_of_lt ht) z +
        innerWalk B τ v t (Nat.le_of_lt ht) ((innerPi B τ ⟨t, ht⟩).symm z)) / 2

private theorem innerWalk_eq_expect (B : PermBlock W) (τ : Equiv.Perm (Fin W)) (v : Fin W → ℝ) :
    ∀ (t : ℕ) (ht : t ≤ B.len) (z : Fin W),
      innerWalk B τ v t ht z =
        𝔼 x : BitString t,
          v ((Fin.foldl t (fun σ i =>
            (if x i then innerPi B τ ⟨i.val, by omega⟩ else 1) * σ) 1).symm z)
  | 0, _, z => by
    simp only [innerWalk, Fin.foldl_zero, Fintype.expect_const]
    rfl
  | t + 1, ht, z => by
    let e : Bool × BitString t ≃ BitString (t + 1) :=
      Fin.snocEquiv (fun _ : Fin (t + 1) => Bool)
    rw [innerWalk]
    dsimp only
    rw [innerWalk_eq_expect B τ v t (Nat.le_of_lt ht) z,
      innerWalk_eq_expect B τ v t (Nat.le_of_lt ht) ((innerPi B τ ⟨t, ht⟩).symm z),
      ← Fintype.expect_equiv e
        (fun p => v ((Fin.foldl (t + 1) (fun σ i =>
          (if e p i then innerPi B τ ⟨i.val, by omega⟩ else 1) * σ) 1).symm z)) _ (fun _ => rfl),
      Fintype.expect_prod_type, Fintype.expect_bool]
    have hcast (b : Bool) (x : BitString t) :
        Fin.foldl (t + 1) (fun σ i =>
          (if e (b, x) i then innerPi B τ ⟨i.val, by omega⟩ else 1) * σ) 1 =
        (if b then innerPi B τ ⟨t, ht⟩ else 1) *
          Fin.foldl t (fun σ i => (if x i then innerPi B τ ⟨i.val, by omega⟩ else 1) * σ) 1 := by
      rw [Fin.foldl_succ_last]
      simp only [e, Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc, Fin.val_castSucc,
        Fin.val_last]
    simp only [hcast, Bool.false_eq_true, ↓reduceIte, one_mul]
    rfl

private theorem innerWalk_end_eq_unif {m : ℕ} (B : Fin m → PermBlock W) (j : Fin m)
    (v : Fin W → ℝ) :
    innerWalk (B j) (cumBase B j.val (Nat.le_of_lt j.isLt)) v (B j).len le_rfl =
      vecMulMat v (fun u z => 𝔼 x : BitString (B j).len, permMat (conjPerm B j x) u z) := by
  funext z
  rw [innerWalk_eq_expect, vecMulMat_expect_permMat]
  exact expect_congr rfl fun x _ => congrArg (fun p => v (p.symm z))
    (conjPerm_eq_foldl_innerPi B j x).symm

private theorem innerWalk_normSq_drop (B : PermBlock W) (τ : Equiv.Perm (Fin W)) (v : Fin W → ℝ)
    (t : Fin B.len) :
    (∑ z : Fin W, innerWalk B τ v t.val (Nat.le_of_lt t.isLt) z ^ 2) -
      (∑ z : Fin W, innerWalk B τ v (t.val + 1) t.isLt z ^ 2) =
    (1 / 4 : ℝ) * ∑ z : Fin W,
      (innerWalk B τ v t.val (Nat.le_of_lt t.isLt) z -
        innerWalk B τ v t.val (Nat.le_of_lt t.isLt) ((innerPi B τ t).symm z)) ^ 2 := by
  set w := innerWalk B τ v t.val (Nat.le_of_lt t.isLt)
  set π := innerPi B τ t
  have hsym : ∑ z : Fin W, w (π.symm z) ^ 2 = ∑ z : Fin W, w z ^ 2 :=
    Equiv.sum_comp π.symm fun z => w z ^ 2
  have hsum : (∑ z : Fin W, w z ^ 2) - (∑ z : Fin W, ((w z + w (π.symm z)) / 2) ^ 2) =
      (1 / 4 : ℝ) * (∑ z : Fin W, (w z - w (π.symm z)) ^ 2) +
        (1 / 2 : ℝ) * ((∑ z : Fin W, w z ^ 2) - ∑ z : Fin W, w (π.symm z) ^ 2) := by sum_ring
  have hnext (z : Fin W) :
      innerWalk B τ v (t.val + 1) t.isLt z ^ 2 = ((w z + w (π.symm z)) / 2) ^ 2 := rfl
  simp_rw [hnext]
  linarith [hsum, hsym]

private theorem exists_monotone_gap {W k : ℕ} (hk2 : 2 ≤ k) (hk_le : k ≤ W)
    {a : Fin k → ℝ} (ha_span : 1 / Real.sqrt W ≤ a ⟨k - 1, by omega⟩ - a ⟨0, by omega⟩) :
    ∃ i : Fin (k - 1),
      1 / ((W : ℝ) * Real.sqrt W) ≤ a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩ := by
  by_contra hall
  push Not at hall
  let f : ℕ → ℝ := fun n => if h : n < k then a ⟨n, h⟩ else 0
  have htel : ∑ i : Fin (k - 1), (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) =
      a ⟨k - 1, by omega⟩ - a ⟨0, by omega⟩ := by
    have h1 : ∑ i : Fin (k - 1), (a ⟨i.val + 1, by omega⟩ - a ⟨i.val, by omega⟩) =
        ∑ i ∈ range (k - 1), (f (i + 1) - f i) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun i _ => by
        simp only [f, show i.val + 1 < k by omega, show i.val < k by omega, ↓reduceDIte]
    rw [h1, Finset.sum_range_sub]
    simp only [f, show k - 1 < k by omega, show 0 < k by omega, ↓reduceDIte]
  have hlt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun i _ => hall i
  rw [htel, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hk_cast : ((k - 1 : ℕ) : ℝ) ≤ W := by exact_mod_cast (by omega : k - 1 ≤ W)
  have hWne : (W : ℝ) ≠ 0 := by exact_mod_cast (by omega : W ≠ 0)
  have hbound : ((k - 1 : ℕ) : ℝ) * (1 / ((W : ℝ) * Real.sqrt W)) ≤ 1 / Real.sqrt W :=
    (mul_le_mul_of_nonneg_right hk_cast (by positivity)).trans_eq (by field_simp)
  linarith

private theorem exists_abs_ge_inv_sqrt_of_sum_sq_eq_one {W : ℕ} (hW : 2 ≤ W) (v : Fin W → ℝ)
    (hv_norm : ∑ u : Fin W, v u ^ 2 = 1) :
    ∃ u₀ : Fin W, 1 / Real.sqrt W ≤ |v u₀| := by
  by_contra hall
  push Not at hall
  have hsq (u : Fin W) : v u ^ 2 < 1 / (W : ℝ) := by
    have h2 : v u ^ 2 < (1 / Real.sqrt W) ^ 2 := by
      nlinarith [hall u, abs_nonneg (v u), sq_abs (v u),
        show (0 : ℝ) < 1 / Real.sqrt W by positivity]
    rwa [div_pow, one_pow, Real.sq_sqrt (by positivity)] at h2
  have hsum := Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun u _ => hsq u
  rw [hv_norm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr (by omega))] at hsum
  exact lt_irrefl 1 hsum

private theorem exists_orbit_gap_cut {W : ℕ} (hW : 2 ≤ W)
    (G : Subgroup (Equiv.Perm (Fin W))) (v : Fin W → ℝ)
    (hv_norm : ∑ u : Fin W, v u ^ 2 = 1) (hv_orth : orbitProj G v = 0) :
    ∃ (u₀ : Fin W) (μ g : ℝ),
      0 ≤ g ∧ 1 / (4 * (W : ℝ) ^ 3) ≤ g ^ 2 ∧
      let O := orbitFinset G u₀
      let A := O.filter fun z => μ + g ≤ v z
      let Bset := O.filter fun z => v z ≤ μ - g
      A.Nonempty ∧ Bset.Nonempty ∧ (∀ z ∈ O, z ∈ A ∨ z ∈ Bset) ∧ Disjoint A Bset := by
  obtain ⟨u₀, hu₀⟩ := exists_abs_ge_inv_sqrt_of_sum_sq_eq_one hW v hv_norm
  let O := orbitFinset G u₀
  have hk_pos : 0 < #O := Finset.card_pos.mpr ⟨u₀, mem_orbitFinset_self G u₀⟩
  let eO : Fin #O ≃ {z : Fin W // z ∈ O} := (Fintype.equivFinOfCardEq (Fintype.card_coe O)).symm
  let σO := Tuple.sort (fun i => v (eO i).val)
  let a : Fin #O → ℝ := fun i => v (eO (σO i)).val
  have ha_mono : Monotone a := Tuple.monotone_sort (fun i => v (eO i).val)
  have hsum_a : ∑ i : Fin #O, a i = 0 := by
    rw [Equiv.sum_comp σO (fun i => v (eO i).val), Equiv.sum_comp eO fun z => v z.val,
      Finset.sum_coe_sort O v, sum_orbitFinset_eq_zero_of_orbitProj hv_orth u₀]
  have ha_min : a ⟨0, hk_pos⟩ ≤ 0 := by
    by_contra hpos
    linarith [Finset.sum_pos
      (fun (i : Fin #O) _ => (lt_of_not_ge hpos).trans_le (ha_mono (Nat.zero_le i.val)))
      ⟨⟨0, hk_pos⟩, mem_univ _⟩]
  have ha_max : 0 ≤ a ⟨#O - 1, by omega⟩ := by
    by_contra hneg
    linarith [Finset.sum_neg
      (fun (i : Fin #O) _ => (ha_mono (Nat.le_sub_one_of_lt i.isLt)).trans_lt (lt_of_not_ge hneg))
      ⟨⟨#O - 1, by omega⟩, mem_univ _⟩]
  have ha_span : 1 / Real.sqrt W ≤ a ⟨#O - 1, by omega⟩ - a ⟨0, hk_pos⟩ := by
    let i₀ : Fin #O := σO.symm (eO.symm ⟨u₀, mem_orbitFinset_self G u₀⟩)
    have hi₀ : a i₀ = v u₀ := by simp only [a, Equiv.apply_symm_apply, i₀]
    rcases abs_cases (v u₀) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      linarith [hu₀, h, hi₀, ha_mono (show (⟨0, hk_pos⟩ : Fin #O) ≤ i₀ from Nat.zero_le i₀.val),
        ha_mono (show i₀ ≤ (⟨#O - 1, by omega⟩ : Fin #O) from Nat.le_sub_one_of_lt i₀.isLt)]
  have hk_ge2 : 2 ≤ #O := by
    by_contra hlt
    have : a ⟨#O - 1, by omega⟩ = a ⟨0, hk_pos⟩ := congrArg a (Fin.ext (by omega))
    linarith [show (0 : ℝ) < 1 / Real.sqrt W by positivity]
  obtain ⟨iGap, hiGap⟩ :=
    exists_monotone_gap hk_ge2 ((Finset.card_le_univ O).trans (by simp)) ha_span
  set μ := (a ⟨iGap.val, by omega⟩ + a ⟨iGap.val + 1, by omega⟩) / 2
  set g := (a ⟨iGap.val + 1, by omega⟩ - a ⟨iGap.val, by omega⟩) / 2
  have hg_ge : 1 / (2 * (W : ℝ) * Real.sqrt W) ≤ g := by
    dsimp only [g]
    linarith [hiGap,
      show 1 / (2 * (W : ℝ) * Real.sqrt W) = (1 / ((W : ℝ) * Real.sqrt W)) / 2 by ring]
  have hμg_hi : μ + g = a ⟨iGap.val + 1, by omega⟩ := by ring
  have hμg_lo : μ - g = a ⟨iGap.val, by omega⟩ := by ring
  refine ⟨u₀, μ, g, le_trans (by positivity) hg_ge,
    (pow_le_pow_left₀ (by positivity) hg_ge 2).trans_eq' (by
      rw [div_pow, one_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring),
    ⟨(eO (σO ⟨iGap.val + 1, by omega⟩)).val, mem_filter.mpr ⟨(eO _).property, hμg_hi.le⟩⟩,
    ⟨(eO (σO ⟨iGap.val, by omega⟩)).val, mem_filter.mpr ⟨(eO _).property, hμg_lo.ge⟩⟩,
    fun z hz => ?_, Finset.disjoint_left.mpr fun z hzA hzB => ?_⟩
  · let idx : Fin #O := σO.symm (eO.symm ⟨z, hz⟩)
    have hval : v z = a idx := by simp only [a, Equiv.apply_symm_apply, idx]
    by_cases hle : idx.val ≤ iGap.val
    · exact Or.inr (mem_filter.mpr ⟨hz, hval.trans_le ((ha_mono hle).trans_eq hμg_lo.symm)⟩)
    · exact Or.inl (mem_filter.mpr ⟨hz,
        hμg_hi.trans_le ((ha_mono (by omega : iGap.val + 1 ≤ idx.val)).trans_eq hval.symm)⟩)
  · linarith [(mem_filter.mp hzA).2, (mem_filter.mp hzB).2,
      lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * (W : ℝ) * Real.sqrt W)) hg_ge]

private theorem finset_inv_mem_of_mapsTo {W : ℕ} {S : Finset (Fin W)} {p : Equiv.Perm (Fin W)}
    (hp : ∀ z ∈ S, p z ∈ S) : ∀ z ∈ S, p.symm z ∈ S := by
  have hmap : S.image p = S :=
    Finset.eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
      exact hp z hz)
      (by rw [Finset.card_image_of_injective _ p.injective])
  intro z hz
  rw [← hmap] at hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  simpa only [Equiv.symm_apply_apply] using hy

private theorem perm_preserves_orbit_cut {W : ℕ} {G : Subgroup (Equiv.Perm (Fin W))}
    {u₀ : Fin W} {A Bset : Finset (Fin W)}
    (hBsub : Bset ⊆ orbitFinset G u₀)
    (hO_part : ∀ z ∈ orbitFinset G u₀, z ∈ A ∨ z ∈ Bset) (hAB_disj : Disjoint A Bset)
    {p : Equiv.Perm (Fin W)} (hp : p ∈ G) (hpresA : ∀ z ∈ A, p z ∈ A) :
    (∀ z ∈ A, p.symm z ∈ A) ∧ (∀ z ∈ Bset, p.symm z ∈ Bset) := by
  have hinvA := finset_inv_mem_of_mapsTo hpresA
  refine ⟨hinvA, finset_inv_mem_of_mapsTo fun z hz => ?_⟩
  exact (hO_part (p z) (perm_mem_orbitFinset hp (hBsub hz))).resolve_left fun hpA =>
    Finset.disjoint_left.mp hAB_disj (by simpa only [Equiv.symm_apply_apply] using hinvA (p z) hpA)
      hz

private theorem exists_crossing_block {W m : ℕ} (B : Fin m → PermBlock W)
    {u₀ : Fin W} {A Bset : Finset (Fin W)}
    (hAsub : A ⊆ orbitFinset (blockSubgroup B) u₀)
    (hBsub : Bset ⊆ orbitFinset (blockSubgroup B) u₀)
    (hA_ne : A.Nonempty) (hB_ne : Bset.Nonempty) (hAB_disj : Disjoint A Bset) :
    ∃ j : ℕ, ∃ hj : j < m, ∃ x : BitString (B ⟨j, hj⟩).len,
      ∃ z ∈ A, conjPerm B ⟨j, hj⟩ x z ∉ A := by
  by_contra hno
  push Not at hno
  let StabA : Subgroup (Equiv.Perm (Fin W)) :=
    { carrier := {p | ∀ z ∈ A, p z ∈ A}
      mul_mem' := fun ha hb z hz => ha _ (hb z hz)
      one_mem' := fun _ hz => hz
      inv_mem' := fun hp => finset_inv_mem_of_mapsTo hp }
  have hG_le : blockSubgroup B ≤ StabA := (Subgroup.closure_le _).mpr fun p hp => by
    obtain ⟨j, x, rfl⟩ := hp
    exact hno j.val j.isLt x
  obtain ⟨zA, hzA⟩ := hA_ne
  obtain ⟨zB, hzB⟩ := hB_ne
  obtain ⟨p, hp, rfl⟩ :=
    mem_orbitFinset.mp ((orbitFinset_eq_of_mem (hAsub hzA)).symm ▸ hBsub hzB)
  exact Finset.disjoint_left.mp hAB_disj (hG_le hp zA hzA) hzB

private theorem conjVec_sep_before_cross {W m : ℕ} (B : Fin m → PermBlock W)
    {u₀ : Fin W} {μ g : ℝ} {A Bset : Finset (Fin W)} {v : Fin W → ℝ}
    (hBsub : Bset ⊆ orbitFinset (blockSubgroup B) u₀)
    (hO_part : ∀ z ∈ orbitFinset (blockSubgroup B) u₀, z ∈ A ∨ z ∈ Bset)
    (hAB_disj : Disjoint A Bset)
    (hvA : ∀ z ∈ A, μ + g ≤ v z) (hvB : ∀ z ∈ Bset, v z ≤ μ - g)
    {jStarNat : ℕ} (hjStar_lt : jStarNat < m)
    (hpre_pres : ∀ (j : Fin m), j.val < jStarNat →
      ∀ (x : BitString (B j).len) (z : Fin W), z ∈ A → conjPerm B j x z ∈ A) :
    ∀ (j : ℕ) (hj : j ≤ jStarNat),
      (∀ z ∈ A, μ + g ≤ conjVec B v j (hj.trans (Nat.le_of_lt hjStar_lt)) z) ∧
      (∀ z ∈ Bset, conjVec B v j (hj.trans (Nat.le_of_lt hjStar_lt)) z ≤ μ - g)
  | 0, _ => ⟨hvA, hvB⟩
  | j + 1, hj => by
    obtain ⟨ihA, ihB⟩ := conjVec_sep_before_cross B hBsub hO_part hAB_disj hvA hvB
      hjStar_lt hpre_pres j (Nat.le_of_lt hj)
    have hj_lt : j < m := by omega
    have hcut (s : (B ⟨j, hj_lt⟩).Seed) := perm_preserves_orbit_cut hBsub hO_part hAB_disj
      (Subgroup.subset_closure ⟨⟨j, hj_lt⟩, (B ⟨j, hj_lt⟩).sample s, rfl⟩)
      (hpre_pres ⟨j, hj_lt⟩ hj ((B ⟨j, hj_lt⟩).sample s))
    simp_rw [conjVec_succ B v ⟨j, hj_lt⟩, vecMulMat_expect_permMat]
    exact ⟨fun z hz => (Fintype.expect_const (μ + g)).symm.trans_le
        (expect_le_expect fun s _ => ihA _ ((hcut s).1 z hz)),
      fun z hz => (expect_le_expect fun s _ => ihB _ ((hcut s).2 z hz)).trans_eq
        (Fintype.expect_const (μ - g))⟩

private theorem exists_innerPi_crossing {W m : ℕ} (B : Fin m → PermBlock W)
    {A : Finset (Fin W)} (jStar : Fin m) (xCross : BitString (B jStar).len) (zCross : Fin W)
    (hzCrossA : zCross ∈ A) (hcross_notA : conjPerm B jStar xCross zCross ∉ A) :
    ∃ t : ℕ, ∃ ht : t < (B jStar).len,
      ∃ z ∈ A, innerPi (B jStar) (cumBase B jStar.val (Nat.le_of_lt jStar.isLt)) ⟨t, ht⟩ z ∉ A := by
  by_contra hno
  push Not at hno
  have hfold : ∀ (k : ℕ) (hk : k ≤ (B jStar).len),
      Fin.foldl k (fun σ i => (if xCross ⟨i.val, by omega⟩ then
        innerPi (B jStar) (cumBase B jStar.val (Nat.le_of_lt jStar.isLt)) ⟨i.val, by omega⟩
        else 1) * σ) 1 zCross ∈ A := fun k => by
    induction k with
    | zero => exact fun _ => hzCrossA
    | succ k ih =>
      intro hk
      rw [Fin.foldl_succ_last, Equiv.Perm.mul_apply]
      split_ifs
      · exact hno k hk _ (ih (Nat.le_of_lt hk))
      · exact ih (Nat.le_of_lt hk)
  exact hcross_notA (conjPerm_eq_foldl_innerPi B jStar xCross ▸ hfold (B jStar).len le_rfl)

private theorem innerWalk_drop_ge_sq_of_crossing {W m : ℕ} (B : Fin m → PermBlock W)
    {u₀ : Fin W} {μ g : ℝ} (hg_nn : 0 ≤ g) {A Bset : Finset (Fin W)}
    (hAsub : A ⊆ orbitFinset (blockSubgroup B) u₀)
    (hBsub : Bset ⊆ orbitFinset (blockSubgroup B) u₀)
    (hO_part : ∀ z ∈ orbitFinset (blockSubgroup B) u₀, z ∈ A ∨ z ∈ Bset)
    (hAB_disj : Disjoint A Bset)
    (jStar : Fin m) (xCross : BitString (B jStar).len) (zCross : Fin W)
    (hzCrossA : zCross ∈ A) (hcross_notA : conjPerm B jStar xCross zCross ∉ A)
    (vPre : Fin W → ℝ) (hsepA : ∀ z ∈ A, μ + g ≤ vPre z) (hsepB : ∀ z ∈ Bset, vPre z ≤ μ - g) :
    g ^ 2 ≤ (∑ z : Fin W, vPre z ^ 2) -
      (∑ z : Fin W, innerWalk (B jStar) (cumBase B jStar.val (Nat.le_of_lt jStar.isLt))
        vPre (B jStar).len le_rfl z ^ 2) := by
  classical
  set τ := cumBase B jStar.val (Nat.le_of_lt jStar.isLt)
  let L := (B jStar).len
  let Wk : (t : ℕ) → t ≤ L → Fin W → ℝ := innerWalk (B jStar) τ vPre
  have hex_inner := exists_innerPi_crossing B jStar xCross zCross hzCrossA hcross_notA
  let tStarNat := Nat.find hex_inner
  obtain ⟨htStar_lt, uCross, huCrossA, huCross_notA⟩ := Nat.find_spec hex_inner
  let tStar : Fin L := ⟨tStarNat, htStar_lt⟩
  have hinner_inG (t : Fin L) : innerPi (B jStar) τ t ∈ blockSubgroup B := by
    rw [innerPi_eq_conjPerm B jStar t]
    exact Subgroup.subset_closure ⟨jStar, _, rfl⟩
  have hwalk_sep : ∀ (t : ℕ) (ht : t ≤ tStarNat),
      (∀ z ∈ A, μ + g ≤ Wk t (ht.trans (Nat.le_of_lt htStar_lt)) z) ∧
      (∀ z ∈ Bset, Wk t (ht.trans (Nat.le_of_lt htStar_lt)) z ≤ μ - g) := fun t => by
    induction t with
    | zero => exact fun _ => ⟨hsepA, hsepB⟩
    | succ t ih =>
      intro ht
      obtain ⟨ihA, ihB⟩ := ih (Nat.le_of_lt ht)
      obtain ⟨hinvA, hinvB⟩ := perm_preserves_orbit_cut hBsub hO_part hAB_disj
        (hinner_inG ⟨t, by omega⟩)
        (fun z hz => by_contra fun hnot => Nat.find_min hex_inner ht ⟨by omega, z, hz, hnot⟩)
      refine ⟨fun z hz => ?_, fun z hz => ?_⟩
      · dsimp only [Wk, innerWalk]
        linarith [ihA z hz, ihA _ (hinvA z hz)]
      · dsimp only [Wk, innerWalk]
        linarith [ihB z hz, ihB _ (hinvB z hz)]
  obtain ⟨hwA, hwB⟩ := hwalk_sep tStarNat le_rfl
  have huCross_B : innerPi (B jStar) τ tStar uCross ∈ Bset :=
    (hO_part _ (perm_mem_orbitFinset (hinner_inG tStar) (hAsub huCrossA))).resolve_left huCross_notA
  let f : ℕ → ℝ := fun k => if h : k ≤ L then ∑ z : Fin W, Wk k h z ^ 2 else 0
  have hstep_eq (t : Fin L) : f t.val - f (t.val + 1) =
      (1 / 4 : ℝ) * ∑ z : Fin W, (Wk t.val (Nat.le_of_lt t.isLt) z -
        Wk t.val (Nat.le_of_lt t.isLt) ((innerPi (B jStar) τ t).symm z)) ^ 2 := by
    simp only [f, Nat.le_of_lt t.isLt, Nat.succ_le_of_lt t.isLt, ↓reduceDIte]
    exact innerWalk_normSq_drop (B jStar) τ vPre t
  set u' := innerPi (B jStar) τ tStar uCross
  calc g ^ 2
      ≤ (1 / 4 : ℝ) * (Wk tStarNat (Nat.le_of_lt htStar_lt) u' -
          Wk tStarNat (Nat.le_of_lt htStar_lt) ((innerPi (B jStar) τ tStar).symm u')) ^ 2 := by
        rw [Equiv.symm_apply_apply]
        nlinarith [hwA uCross huCrossA, hwB u' huCross_B]
    _ ≤ f tStar.val - f (tStar.val + 1) := by
        rw [hstep_eq tStar]
        exact mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun z : Fin W => (Wk tStarNat (Nat.le_of_lt htStar_lt) z -
            Wk tStarNat (Nat.le_of_lt htStar_lt) ((innerPi (B jStar) τ tStar).symm z)) ^ 2)
            (fun _ _ => sq_nonneg _) (mem_univ u')) (by norm_num)
    _ ≤ ∑ t : Fin L, (f t.val - f (t.val + 1)) :=
        Finset.single_le_sum (f := fun t : Fin L => f t.val - f (t.val + 1)) (fun t _ => by
          rw [hstep_eq t]
          exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _)) (mem_univ tStar)
    _ = (∑ z : Fin W, vPre z ^ 2) - (∑ z : Fin W, Wk L le_rfl z ^ 2) := by
        rw [Fin.sum_univ_eq_sum_range (f := fun k => f k - f (k + 1)), Finset.sum_range_sub']
        simp only [f, Nat.zero_le, le_rfl, ↓reduceDIte, Wk, innerWalk]

private theorem normSq_vecMulMat_sub_le_of_entrywise {W : ℕ} {η : ℝ} (hη : 0 ≤ η)
    {vPre : Fin W → ℝ} {Phat Pbar : Fin W → Fin W → ℝ}
    (hvPre_le1 : ∑ z : Fin W, vPre z ^ 2 ≤ 1)
    (hvGen_le : ∑ z : Fin W, vecMulMat vPre Phat z ^ 2 ≤ 1)
    (hvUnif_le : ∑ z : Fin W, vecMulMat vPre Pbar z ^ 2 ≤ 1)
    (hP_diff : ∀ u z, |Phat u z - Pbar u z| ≤ η) :
    (∑ z : Fin W, vecMulMat vPre Phat z ^ 2) - (∑ z : Fin W, vecMulMat vPre Pbar z ^ 2) ≤
      2 * (W : ℝ) * η := by
  set vGen := vecMulMat vPre Phat
  set vUnif := vecMulMat vPre Pbar
  have hdiff_normSq : ∑ z : Fin W, (vGen z - vUnif z) ^ 2 ≤ ((W : ℝ) * η) ^ 2 := by
    have hcoord (z : Fin W) : (vGen z - vUnif z) ^ 2 ≤ (W : ℝ) * η ^ 2 := by
      have hsub : vGen z - vUnif z = ∑ u : Fin W, vPre u * (Phat u z - Pbar u z) := by
        simp only [vGen, vUnif, vecMulMat, ← sum_sub_distrib, mul_sub]
      rw [hsub]
      have hmat : ∑ u : Fin W, (Phat u z - Pbar u z) ^ 2 ≤ (W : ℝ) * η ^ 2 :=
        (sum_le_sum (g := fun _ => η ^ 2) fun u _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hP_diff u z) 2).trans_eq (by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])
      exact (Finset.sum_mul_sq_le_sq_mul_sq univ vPre fun u => Phat u z - Pbar u z).trans
        ((mul_le_mul hvPre_le1 hmat (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one).trans_eq
          (one_mul _))
    exact (sum_le_sum fun z _ => hcoord z).trans_eq (by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring)
  have hsum_sq : ∑ z : Fin W, (vGen z + vUnif z) ^ 2 ≤ 4 := by
    have h1 := sum_le_sum fun z (_ : z ∈ univ) =>
      show (vGen z + vUnif z) ^ 2 ≤ 2 * vGen z ^ 2 + 2 * vUnif z ^ 2 by
        nlinarith [sq_nonneg (vGen z - vUnif z)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum] at h1
    linarith
  rw [← sum_sub_distrib, show ∑ z : Fin W, (vGen z ^ 2 - vUnif z ^ 2) =
      ∑ z : Fin W, (vGen z + vUnif z) * (vGen z - vUnif z) from sum_congr rfl fun _ _ => by ring]
  have hrhs_sq : (∑ z : Fin W, (vGen z + vUnif z) * (vGen z - vUnif z)) ^ 2 ≤
      (2 * (W : ℝ) * η) ^ 2 :=
    (Finset.sum_mul_sq_le_sq_mul_sq univ (fun z => vGen z + vUnif z)
      (fun z => vGen z - vUnif z)).trans
      ((mul_le_mul hsum_sq hdiff_normSq (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans_eq
        (by ring))
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq hrhs_sq (by positivity))

/-- **Gap-Cut Orbit Contraction**: if `v₀` has zero sum on every orbit of `G = blockSubgroup B`
and every block approximates uniform within `1 / (16 W⁴)` entrywise, then
`‖v₀‖₂² - ‖v̂_m‖₂² ≥ (1 / (8 W³)) ‖v₀‖₂²`. -/
private theorem normSq_sub_conjVec_ge_of_orbitProj_eq_zero {W m : ℕ} (hW : 2 ≤ W)
    (B : Fin m → PermBlock W)
    (heta : ∀ (j : Fin m) (u v : Fin W),
      |(B j).genMat u v - (B j).unifMat u v| ≤ 1 / (16 * (W : ℝ) ^ 4))
    (v₀ : Fin W → ℝ) (horth : orbitProj (blockSubgroup B) v₀ = 0) :
    (1 / (8 * (W : ℝ) ^ 3)) * (∑ u : Fin W, v₀ u ^ 2) ≤
      (∑ u : Fin W, v₀ u ^ 2) - (∑ u : Fin W, conjVec B v₀ m le_rfl u ^ 2) := by
  set S2 := ∑ u : Fin W, v₀ u ^ 2
  have hS2_nn : 0 ≤ S2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases hS2_nn.eq_or_lt with hS0 | hSpos
  · have hle := normSq_conjVec_anti_le B v₀ (Nat.zero_le m) le_rfl
    rw [conjVec_zero, show ∑ u : Fin W, v₀ u ^ 2 = 0 from hS0.symm] at hle
    rw [← hS0, mul_zero, zero_sub]
    linarith [hle, sum_nonneg fun u (_ : u ∈ univ) => sq_nonneg (conjVec B v₀ m le_rfl u)]
  let v : Fin W → ℝ := fun u => v₀ u / Real.sqrt S2
  have hv_norm : ∑ u : Fin W, v u ^ 2 = 1 := by
    simp only [v, div_pow, ← sum_div, Real.sq_sqrt hS2_nn]
    exact div_self hSpos.ne'
  have hv_orth : orbitProj (blockSubgroup B) v = 0 := funext fun u => by
    simp only [orbitProj, Pi.zero_apply, v, ← sum_div,
      sum_orbitFinset_eq_zero_of_orbitProj horth u, zero_div]
  have hscale_evol (j : ℕ) (hj : j ≤ m) (u : Fin W) :
      evolVec B v j hj u = evolVec B v₀ j hj u / Real.sqrt S2 := by
    induction j generalizing u with
    | zero => rfl
    | succ j ih =>
      simp only [evolVec, vecMulMat, ih (Nat.le_of_lt hj), div_mul_eq_mul_div, ← sum_div]
  suffices hunit : 1 / (8 * (W : ℝ) ^ 3) ≤ 1 - ∑ u : Fin W, conjVec B v m le_rfl u ^ 2 by
    have hsc : ∑ u : Fin W, conjVec B v m le_rfl u ^ 2 =
        (∑ u : Fin W, conjVec B v₀ m le_rfl u ^ 2) / S2 := by
      rw [normSq_conjVec, normSq_conjVec]
      simp_rw [hscale_evol m le_rfl, div_pow, ← sum_div, Real.sq_sqrt hS2_nn]
    rw [hsc] at hunit
    simpa [sub_mul, div_mul_cancel₀ _ hSpos.ne'] using mul_le_mul_of_nonneg_right hunit hSpos.le
  obtain ⟨u₀, μ, g, hg_nn, hg_sq, hA_ne, hB_ne, hO_part, hAB_disj⟩ :=
    exists_orbit_gap_cut hW (blockSubgroup B) v hv_norm hv_orth
  let O := orbitFinset (blockSubgroup B) u₀
  have hex_nat :=
    exists_crossing_block B (filter_subset _ O) (filter_subset _ O) hA_ne hB_ne hAB_disj
  classical
  obtain ⟨hjStar_lt, xCross, zCross, hzCrossA, hcross_notA⟩ := Nat.find_spec hex_nat
  let jStar : Fin m := ⟨Nat.find hex_nat, hjStar_lt⟩
  obtain ⟨hsepA, hsepB⟩ := conjVec_sep_before_cross B (filter_subset _ O) hO_part hAB_disj
    (fun z hz => (mem_filter.mp hz).2) (fun z hz => (mem_filter.mp hz).2) hjStar_lt
    (fun j hj x z hz => by_contra fun hnot => Nat.find_min hex_nat hj ⟨j.isLt, x, z, hz, hnot⟩)
    jStar.val le_rfl
  set vPre := conjVec B v jStar.val (Nat.le_of_lt hjStar_lt)
  have hwalk_drop := innerWalk_drop_ge_sq_of_crossing B hg_nn (filter_subset _ O)
    (filter_subset _ O) hO_part hAB_disj jStar xCross zCross hzCrossA hcross_notA vPre hsepA hsepB
  rw [innerWalk_end_eq_unif B jStar vPre] at hwalk_drop
  have hv_le1 (k : ℕ) (hk : k ≤ m) : ∑ z : Fin W, conjVec B v k hk z ^ 2 ≤ 1 := by
    simpa only [conjVec_zero, hv_norm] using normSq_conjVec_anti_le B v (Nat.zero_le k) hk
  have hpert := (normSq_vecMulMat_sub_le_of_entrywise (η := 1 / (16 * (W : ℝ) ^ 4))
    (Pbar := fun u z => 𝔼 x : BitString (B jStar).len, permMat (conjPerm B jStar x) u z)
    (by positivity) (hv_le1 jStar.val (Nat.le_of_lt hjStar_lt))
    ((conjVec_succ B v jStar) ▸ hv_le1 (jStar.val + 1) hjStar_lt)
    (by linarith [hwalk_drop, sq_nonneg g, hv_le1 jStar.val (Nat.le_of_lt hjStar_lt)]) fun u z => by
      simp_rw [permMat_conjPerm]
      exact heta jStar _ _).trans_eq
    (show 2 * (W : ℝ) * (1 / (16 * (W : ℝ) ^ 4)) = 1 / (8 * (W : ℝ) ^ 3) by
      have hWne : (W : ℝ) ≠ 0 := by positivity
      field_simp
      ring)
  linarith [hg_sq.trans hwalk_drop, hpert, hv_le1 jStar.val (Nat.le_of_lt hjStar_lt),
    conjVec_succ B v jStar ▸ normSq_conjVec_anti_le B v hjStar_lt le_rfl,
    show 1 / (8 * (W : ℝ) ^ 3) = 1 / (4 * (W : ℝ) ^ 3) - 1 / (8 * (W : ℝ) ^ 3) by ring]

/-! ### Double induction on orbit co-rank `(k, m)` -/

/-- Squared `ℓ²`-norm drop `‖v_j‖₂² - ‖v_{j+1}‖₂²` at block `j`. -/
private noncomputable def evolDrop {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    (j : Fin m) : ℝ :=
  (∑ u : Fin W, evolVec B v₀ j.val (Nat.le_of_lt j.isLt) u ^ 2) -
    (∑ u : Fin W, evolVec B v₀ (j.val + 1) j.isLt u ^ 2)

/-- Total square-root `ℓ²`-drop sum `∑ j, √(‖v_j‖₂² - ‖v_{j+1}‖₂²)` along block sequence `B`. -/
private noncomputable def totalSqrtDrop {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ) : ℝ :=
  ∑ j : Fin m, Real.sqrt (evolDrop B v₀ j)

/-- Helper: restrict a block sequence `B : Fin m → PermBlock W` to slice `[a, a + len)`. -/
private def sliceBlocks {m : ℕ} (B : Fin m → PermBlock W) (a len : ℕ) (h : a + len ≤ m) :
    Fin len → PermBlock W :=
  fun i => B ⟨a + i.val, by omega⟩

private theorem evolVec_sliceBlocks {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    (a len : ℕ) (h : a + len ≤ m) :
    ∀ (t : ℕ) (ht : t ≤ len),
      evolVec (sliceBlocks B a len h) (evolVec B v₀ a (by omega)) t ht =
        evolVec B v₀ (a + t) (by omega)
  | 0, _ => rfl
  | t + 1, ht => by
    simp only [evolVec, sliceBlocks]
    rw [evolVec_sliceBlocks B v₀ a len h t (Nat.le_of_lt ht)]
    rfl

private theorem evolVec_sliceBlocks_zero {m : ℕ} (B : Fin m → PermBlock W) (v₀ : Fin W → ℝ)
    (len : ℕ) (h : 0 + len ≤ m) :
    ∀ (t : ℕ) (ht : t ≤ len),
      evolVec (sliceBlocks B 0 len h) v₀ t ht = evolVec B v₀ t (by omega)
  | 0, _ => rfl
  | t + 1, ht => by
    simp only [evolVec, sliceBlocks, zero_add]
    rw [evolVec_sliceBlocks_zero B v₀ len h t (Nat.le_of_lt ht)]

private theorem cumBase_sliceBlocks {m : ℕ} (B : Fin m → PermBlock W)
    (a len : ℕ) (h : a + len ≤ m) :
    ∀ (t : ℕ) (ht : t ≤ len),
      cumBase (sliceBlocks B a len h) t ht * cumBase B a (by omega) =
        cumBase B (a + t) (by omega)
  | 0, _ => by simp [cumBase]
  | t + 1, ht => by
    simp only [cumBase, sliceBlocks, mul_assoc]
    rw [cumBase_sliceBlocks B a len h t (Nat.le_of_lt ht)]
    rfl

private theorem conjPerm_sliceBlocks {m : ℕ} (B : Fin m → PermBlock W)
    (a len : ℕ) (h : a + len ≤ m) (i : Fin len) (x : BitString (B ⟨a + i.val, by omega⟩).len) :
    conjPerm (sliceBlocks B a len h) i x =
      cumBase B a (by omega) * conjPerm B ⟨a + i.val, by omega⟩ x *
        (cumBase B a (by omega)).symm := by
  set τa := cumBase B a (by omega)
  have h1 : cumBase (sliceBlocks B a len h) i.val (Nat.le_of_lt i.isLt) =
      cumBase B (a + i.val) (by omega) * τa.symm :=
    eq_mul_inv_of_mul_eq (cumBase_sliceBlocks B a len h i.val (Nat.le_of_lt i.isLt))
  have h2 : (cumBase (sliceBlocks B a len h) (i.val + 1) i.isLt).symm =
      τa * (cumBase B (a + i.val + 1) (by omega)).symm := by
    have h2' := eq_mul_inv_of_mul_eq (cumBase_sliceBlocks B a len h (i.val + 1) i.isLt)
    change (cumBase (sliceBlocks B a len h) (i.val + 1) i.isLt)⁻¹ = _
    rw [h2', mul_inv_rev, inv_inv]
    rfl
  simp only [conjPerm, h1, h2, sliceBlocks, mul_assoc]

private theorem numOrbits_conj (H : Subgroup (Equiv.Perm (Fin W))) (τ : Equiv.Perm (Fin W)) :
    numOrbits (H.map (MulAut.conj τ).toMonoidHom) = numOrbits H := by
  classical
  unfold numOrbits
  let H' := H.map (MulAut.conj τ).toMonoidHom
  have horb (u : Fin W) : orbitFinset H' (τ u) = (orbitFinset H u).image τ := by
    ext y
    simp only [mem_orbitFinset, mem_image, H', Subgroup.mem_map]
    exact ⟨fun ⟨_, ⟨g, hg, rfl⟩, hy⟩ => ⟨g u, ⟨g, hg, rfl⟩, by simpa using hy⟩,
      fun ⟨_, ⟨g, hg, rfl⟩, hy⟩ => ⟨τ * g * τ⁻¹, ⟨g, hg, rfl⟩, by simpa using hy⟩⟩
  have himg : univ.image (orbitFinset H') =
      (univ.image (orbitFinset H)).image (fun O => O.image τ) := by
    ext O'
    simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨v, hv⟩ => ⟨orbitFinset H (τ.symm v), ⟨τ.symm v, rfl⟩, by
        rw [← horb, Equiv.apply_symm_apply, hv]⟩,
      fun ⟨_, ⟨u, rfl⟩, hO⟩ => ⟨τ u, (horb u).trans hO⟩⟩
  rw [himg, Finset.card_image_of_injective _ (Finset.image_injective τ.injective)]

private theorem orbitCoRank_sliceBlocks_le {m : ℕ} (B : Fin m → PermBlock W)
    (a len : ℕ) (h : a + len ≤ m) :
    orbitCoRank (blockSubgroup (sliceBlocks B a len h)) ≤ orbitCoRank (blockSubgroup B) := by
  set τa := cumBase B a (by omega)
  have hsub : blockSubgroup (sliceBlocks B a len h) ≤
      (blockSubgroup B).map (MulAut.conj τa).toMonoidHom :=
    (Subgroup.closure_le _).mpr fun g ⟨i, x, hg⟩ => hg ▸ by
      rw [conjPerm_sliceBlocks B a len h i x]
      exact Subgroup.mem_map.mpr
        ⟨conjPerm B ⟨a + i.val, by omega⟩ x,
          Subgroup.subset_closure ⟨⟨a + i.val, by omega⟩, x, rfl⟩, rfl⟩
  have hnum : numOrbits (blockSubgroup B) ≤ numOrbits (blockSubgroup (sliceBlocks B a len h)) :=
    (numOrbits_conj (blockSubgroup B) τa).symm.trans_le (numOrbits_anti hsub)
  unfold orbitCoRank
  omega

private theorem evolVec_normSq_drop_eq_sub_orbitProj {W m : ℕ} (B : Fin m → PermBlock W)
    (v₀ : Fin W → ℝ) (j : Fin m) :
    evolDrop B v₀ j = evolDrop B (fun u => v₀ u - orbitProj (blockSubgroup B) v₀ u) j := by
  set G := blockSubgroup B
  let w₀ : Fin W → ℝ := fun u => v₀ u - orbitProj G v₀ u
  have hshift_orth : ∀ (t : ℕ) (ht : t ≤ m),
      (∀ u : Fin W, conjVec B v₀ t ht u = conjVec B w₀ t ht u + orbitProj G v₀ u) ∧
      orbitProj G (conjVec B w₀ t ht) = 0 := fun t => by
    induction t with
    | zero =>
      exact fun _ => ⟨fun u => (sub_add_cancel _ _).symm, orbitProj_eq_zero_of_sub G v₀⟩
    | succ t iht =>
      intro ht
      obtain ⟨ihs, iho⟩ := iht (Nat.le_of_lt ht)
      have hpo := (orbitProj_vecMulMat_expect_perm (H := G)
        (conjVec B w₀ t (Nat.le_of_lt ht))
        (fun s => conjPerm B ⟨t, ht⟩ ((B ⟨t, ht⟩).sample s))
        fun _ => Subgroup.subset_closure ⟨⟨t, ht⟩, _, rfl⟩).1
      have hfix := (orbitProj_vecMulMat_expect_perm (H := G) v₀
        (fun s => conjPerm B ⟨t, ht⟩ ((B ⟨t, ht⟩).sample s))
        fun _ => Subgroup.subset_closure ⟨⟨t, ht⟩, _, rfl⟩).2
      refine ⟨fun u => ?_, by rw [conjVec_succ B w₀ ⟨t, ht⟩, hpo, iho]⟩
      rw [conjVec_succ B v₀ ⟨t, ht⟩, conjVec_succ B w₀ ⟨t, ht⟩, ← hfix]
      simp only [vecMulMat, ihs, add_mul, sum_add_distrib]
  have hnorm (t : ℕ) (ht : t ≤ m) :
      ∑ u : Fin W, evolVec B v₀ t ht u ^ 2 =
        ∑ u : Fin W, evolVec B w₀ t ht u ^ 2 + ∑ u : Fin W, orbitProj G v₀ u ^ 2 := by
    obtain ⟨hs, ho⟩ := hshift_orth t ht
    rw [← normSq_conjVec B v₀ t ht, ← normSq_conjVec B w₀ t ht]
    simp_rw [hs]
    exact normSq_add_orbitProj G v₀ ho
  simp only [evolDrop, hnorm j.val (Nat.le_of_lt j.isLt), hnorm (j.val + 1) j.isLt]
  ring

private theorem sum_sqrt_normSq_drop_split {W m : ℕ} (B : Fin m → PermBlock W)
    (w₀ : Fin W → ℝ) {tStar : ℕ} (htStar_pos : 1 ≤ tStar) (htStar_le : tStar ≤ m) :
    totalSqrtDrop B w₀ =
      totalSqrtDrop (sliceBlocks B 0 (tStar - 1) (by omega)) w₀ +
      Real.sqrt (evolDrop B w₀ ⟨tStar - 1, by omega⟩) +
      totalSqrtDrop (sliceBlocks B tStar (m - tStar) (by omega))
        (evolVec B w₀ tStar htStar_le) := by
  set p := tStar - 1
  have hm_eq : m = (p + 1) + (m - tStar) := by omega
  let g : ℕ → ℝ := fun r => if h : r < m then Real.sqrt (evolDrop B w₀ ⟨r, h⟩) else 0
  have hL : totalSqrtDrop B w₀ = ∑ r ∈ range m, g r := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl fun j _ => by simp only [g, j.isLt, ↓reduceDIte]
  rw [hL, congrArg (fun n => ∑ r ∈ range n, g r) hm_eq, Finset.sum_range_add,
    Finset.sum_range_succ]
  congr 1
  · congr 1
    · rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun j _ => ?_
      simp only [g, show j.val < m by omega, ↓reduceDIte, evolDrop]
      rw [evolVec_sliceBlocks_zero B w₀ p (by omega) j.val (Nat.le_of_lt j.isLt),
        evolVec_sliceBlocks_zero B w₀ p (by omega) (j.val + 1) j.isLt]
    · simp only [g, show p < m by omega, ↓reduceDIte, p]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    have hjlt : p + 1 + j.val < m := by omega
    simp only [g, hjlt, ↓reduceDIte, evolDrop]
    rw [evolVec_sliceBlocks B w₀ tStar (m - tStar) (by omega) j.val (Nat.le_of_lt j.isLt),
      evolVec_sliceBlocks B w₀ tStar (m - tStar) (by omega) (j.val + 1) j.isLt]
    have heq0 : evolVec B w₀ (p + 1 + j.val) (Nat.le_of_lt hjlt) =
        evolVec B w₀ (tStar + j.val) (by omega) := by
      congr 1
      omega
    have heq1 : evolVec B w₀ (p + 1 + j.val + 1) hjlt =
        evolVec B w₀ (tStar + (j.val + 1)) (by omega) := by
      congr 1
      omega
    rw [heq0, heq1]

private theorem norm_evolVec_contraction_of_prefix_rank {W m : ℕ} (hW : 2 ≤ W)
    (B : Fin m → PermBlock W)
    (heta : ∀ (j : Fin m) (u v : Fin W),
      |(B j).genMat u v - (B j).unifMat u v| ≤ 1 / (16 * (W : ℝ) ^ 4))
    (w₀ : Fin W → ℝ) (hw_orth : orbitProj (blockSubgroup B) w₀ = 0)
    {tStar : ℕ} (htStar_le : tStar ≤ m)
    (hrank_eq : orbitCoRank (blockSubgroup (sliceBlocks B 0 tStar (by omega))) =
      orbitCoRank (blockSubgroup B)) :
    Real.sqrt (∑ u : Fin W, evolVec B w₀ tStar htStar_le u ^ 2) ≤
      permBeta W * Real.sqrt (∑ u : Fin W, w₀ u ^ 2) := by
  set Bpre := sliceBlocks B 0 tStar (by omega)
  have hBpre_le : blockSubgroup Bpre ≤ blockSubgroup B :=
    (Subgroup.closure_le _).mpr fun g ⟨i, x, hg⟩ => hg ▸ by
      rw [conjPerm_sliceBlocks B 0 tStar (by omega) i x]
      exact Subgroup.subset_closure ⟨⟨0 + i.val, by omega⟩, x, Equiv.ext fun _ => rfl⟩
  have hnum_eq : numOrbits (blockSubgroup Bpre) = numOrbits (blockSubgroup B) := by
    have := numOrbits_le (blockSubgroup Bpre)
    have := numOrbits_le (blockSubgroup B)
    unfold orbitCoRank at hrank_eq
    omega
  have horth_pre : orbitProj (blockSubgroup Bpre) w₀ = 0 := funext fun u => by
    simpa only [orbitProj, orbitFinset_eq_of_le_of_numOrbits_eq hBpre_le hnum_eq u] using
      congrFun hw_orth u
  have hsub41 := normSq_sub_conjVec_ge_of_orbitProj_eq_zero hW Bpre
    (fun j => heta ⟨0 + j.val, by omega⟩) w₀ horth_pre
  rw [normSq_conjVec, evolVec_sliceBlocks_zero B w₀ tStar (by omega) tStar le_rfl] at hsub41
  exact (Real.sqrt_le_sqrt (by linarith : ∑ u : Fin W, evolVec B w₀ tStar htStar_le u ^ 2 ≤
      (1 - 1 / (8 * (W : ℝ) ^ 3)) * ∑ u : Fin W, w₀ u ^ 2)).trans_eq
    (Real.sqrt_mul (by linarith [inv_eight_cube_lt_one hW]) _)

/-- **Double Induction on Orbit Co-Rank `k = W - |Orb(G)|`**:
for any `m` permutation ROBP blocks of width `W ≥ 2` with entrywise error `≤ 1 / (16 W⁴)`,
`∑ j, √(‖v_j‖₂² - ‖v_{j+1}‖₂²) ≤ K_W(k) · ‖v₀ - P_{Orb(G)} v₀‖₂`. -/
private theorem sum_sqrt_normSq_drop_le {W : ℕ} (hW : 2 ≤ W) :
    ∀ (k m : ℕ) (B : Fin m → PermBlock W),
      (∀ (j : Fin m) (u v : Fin W),
        |(B j).genMat u v - (B j).unifMat u v| ≤ 1 / (16 * (W : ℝ) ^ 4)) →
      orbitCoRank (blockSubgroup B) ≤ k →
      ∀ (v₀ : Fin W → ℝ),
        totalSqrtDrop B v₀ ≤
          permK W k * Real.sqrt (∑ u : Fin W, (v₀ u - orbitProj (blockSubgroup B) v₀ u) ^ 2) := by
  intro k
  induction k with
  | zero =>
    intro m B _ hrank v₀
    have htriv (j : Fin m) : evolDrop B v₀ j = 0 := by
      have h1 (s : (B j).Seed) : conjPerm B j ((B j).sample s) = 1 :=
        orbitCoRank_eq_zero_imp (Nat.eq_zero_of_le_zero hrank)
          (Subgroup.subset_closure ⟨j, _, rfl⟩)
      simp only [evolDrop, ← normSq_conjVec B v₀, conjVec_succ, h1, Fintype.expect_const,
        normSq_vecMulMat_permMat, sub_self]
    simp_rw [totalSqrtDrop, htriv, Real.sqrt_zero, sum_const_zero, permK, zero_mul, le_refl]
  | succ k ih_k =>
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih_m =>
      intro B heta hrank v₀
      by_cases hle_k : orbitCoRank (blockSubgroup B) ≤ k
      · exact (ih_k m B heta hle_k v₀).trans
          (mul_le_mul_of_nonneg_right (permK_mono hW (Nat.le_succ k)) (Real.sqrt_nonneg _))
      · have hrank_eq : orbitCoRank (blockSubgroup B) = k + 1 := by omega
        let w₀ : Fin W → ℝ := fun u => v₀ u - orbitProj (blockSubgroup B) v₀ u
        classical
        have hex_t : ∃ t : ℕ, ∃ ht : t ≤ m,
            orbitCoRank (blockSubgroup (sliceBlocks B 0 t (by omega))) = k + 1 :=
          ⟨m, le_rfl, (congrArg (fun C => orbitCoRank (blockSubgroup C))
            (funext fun i => by simp [sliceBlocks])).trans hrank_eq⟩
        let tStar := Nat.find hex_t
        obtain ⟨htStar_le, htStar_rank⟩ := Nat.find_spec hex_t
        have htStar_pos : 1 ≤ tStar := Nat.pos_of_ne_zero fun h0 => by
          have hbot : blockSubgroup (sliceBlocks B 0 tStar (by omega)) = ⊥ :=
            le_antisymm ((Subgroup.closure_le _).mpr fun _ ⟨i, _, _⟩ => absurd i.isLt (by omega))
              bot_le
          rw [hbot, orbitCoRank, numOrbits_bot, Nat.sub_self] at htStar_rank
          omega
        let p := tStar - 1
        have hp_rank : orbitCoRank (blockSubgroup (sliceBlocks B 0 p (by omega))) ≤ k :=
          Nat.le_of_lt_succ (lt_of_le_of_ne
            ((orbitCoRank_sliceBlocks_le B 0 p (by omega)).trans hrank)
            fun h => Nat.find_min hex_t (by omega : p < tStar) ⟨by omega, h⟩)
        have hpart1 := (ih_k p (sliceBlocks B 0 p (by omega)) (fun j => heta ⟨0 + j.val, by omega⟩)
          hp_rank w₀).trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (normSq_sub_orbitProj_le _ w₀)) (permK_nonneg hW k))
        have hpart2 : Real.sqrt (evolDrop B w₀ ⟨p, by omega⟩) ≤ Real.sqrt (∑ u : Fin W, w₀ u ^ 2) :=
          Real.sqrt_le_sqrt <| (sub_le_self _ (sum_nonneg fun _ _ => sq_nonneg _)).trans <| by
            rw [← normSq_conjVec B w₀ p (by omega)]
            simpa only [conjVec_zero] using normSq_conjVec_anti_le B w₀ (Nat.zero_le p) (by omega)
        have hcontr := norm_evolVec_contraction_of_prefix_rank hW B heta w₀
          (orbitProj_eq_zero_of_sub _ v₀) htStar_le (htStar_rank.trans hrank_eq.symm)
        have hpart3 := ((ih_m (m - tStar) (by omega) (sliceBlocks B tStar (m - tStar) (by omega))
          (fun j => heta ⟨tStar + j.val, by omega⟩)
          ((orbitCoRank_sliceBlocks_le B tStar (m - tStar) (by omega)).trans hrank)
          (evolVec B w₀ tStar htStar_le)).trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (normSq_sub_orbitProj_le _ _)) (permK_nonneg hW (k + 1)))).trans
          (mul_le_mul_of_nonneg_left hcontr (permK_nonneg hW (k + 1)))
        rw [show totalSqrtDrop B v₀ = totalSqrtDrop B w₀ from
            sum_congr rfl fun j _ =>
              congrArg Real.sqrt (evolVec_normSq_drop_eq_sub_orbitProj B v₀ j),
          sum_sqrt_normSq_drop_split B w₀ htStar_pos htStar_le, ← permK_succ_eq hW k]
        linarith [hpart1, hpart2, hpart3]

/-- Centered corollary of orbit co-rank induction: since every orbit is contained in `univ`,
subtracting any constant vector `c · 1` does not change `v₀ - orbitProj G v₀`, so
`∑_j √(‖v_j‖₂² - ‖v_{j+1}‖₂²) ≤ K_W(W - 1) · ‖v₀ - c · 1‖₂`. -/
private theorem sum_sqrt_normSq_drop_le_sub_const {W m : ℕ} (hW : 2 ≤ W) (B : Fin m → PermBlock W)
    (heta : ∀ (j : Fin m) (u v : Fin W),
      |(B j).genMat u v - (B j).unifMat u v| ≤ 1 / (16 * (W : ℝ) ^ 4))
    (v₀ : Fin W → ℝ) (c : ℝ) :
    totalSqrtDrop B v₀ ≤ permK W (W - 1) * Real.sqrt (∑ u : Fin W, (v₀ u - c) ^ 2) := by
  have hsub (u : Fin W) : v₀ u - orbitProj (blockSubgroup B) v₀ u =
      (v₀ u - c) - orbitProj (blockSubgroup B) (fun z => v₀ z - c) u := by
    simp only [orbitProj, sum_sub_distrib, sum_const, nsmul_eq_mul, sub_div,
      mul_div_cancel_left₀ c (orbitFinset_card_ne_zero _ u)]
    ring
  have hle : ∑ u : Fin W, (v₀ u - orbitProj (blockSubgroup B) v₀ u) ^ 2 ≤
      ∑ u : Fin W, (v₀ u - c) ^ 2 := by
    simp_rw [hsub]
    exact normSq_sub_orbitProj_le _ (fun z => v₀ z - c)
  exact (sum_sqrt_normSq_drop_le hW (W - 1) m B heta (orbitCoRank_le (by omega : 1 ≤ W) _) v₀).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (permK_nonneg hW (W - 1)))

end PermBlock

/-! ### Spine replacement closure and all-width permutation ROBP INW theorem -/

/-- Build a `PermBlock W` from a permutation ROBP `P` on slice `[start, start + 2^q)` with a
level-`q` INW subtower sampler. -/
private noncomputable def permBlockOfSlice {X Vq : Type} [Fintype Vq] [Nonempty Vq]
    (bit : X → Bool) {q L W : ℕ} (Tq : Tower X q Vq)
    (P : ReadOnceProgram L (Fin W) Bool) (hP : P.IsPermutation) (start : ℕ) : PermBlock W where
  len := 2 ^ q
  layer t b := Equiv.ofBijective (fun u => P.stepAt (start + t.val) u b) (by
    dsimp only [ReadOnceProgram.stepAt]
    split_ifs with h
    · exact hP ⟨start + t.val, h⟩ b
    · exact Function.bijective_id)
  Seed := Vq
  sample := projBlocks bit Tq

private theorem permBlockOfSlice_evalPerm {X Vq : Type} [Fintype Vq] [Nonempty Vq]
    (bit : X → Bool) {q L W : ℕ} (Tq : Tower X q Vq)
    (P : ReadOnceProgram L (Fin W) Bool) (hP : P.IsPermutation) (start : ℕ)
    (y : BitString (2 ^ q)) (u : Fin W) :
    (permBlockOfSlice bit Tq P hP start).evalPerm y u = Regular.detRun P.stepAt start y u := by
  rw [Regular.detRun_eq_foldlIdx, List.foldlIdx_ofFn]
  have haux : ∀ (k : ℕ) (hk : k ≤ 2 ^ q),
      Fin.foldl k (fun σ i => (permBlockOfSlice bit Tq P hP start).layer
        ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ (y ⟨i.val, by omega⟩) * σ) 1 u =
      Fin.foldl k (fun s i => P.stepAt (start + i.val) s (y ⟨i.val, by omega⟩)) u := fun k => by
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      simp only [Fin.foldl_succ_last, Fin.val_castSucc, Fin.val_last, Equiv.Perm.mul_apply,
        ih (Nat.le_of_lt hk)]
      rfl
  exact haux (2 ^ q) le_rfl

private theorem permBlockOfSlice_genMat {X Vq : Type} [Fintype Vq]
    [Nonempty Vq] (bit : X → Bool) {q L W : ℕ} (Tq : Tower X q Vq)
    (P : ReadOnceProgram L (Fin W) Bool) (hP : P.IsPermutation) (start : ℕ) (u v : Fin W) :
    (permBlockOfSlice bit Tq P hP start).genMat u v = genBlockMat bit Tq P start u v := by
  simp only [PermBlock.genMat, genBlockMat]
  exact expect_congr rfl fun s _ => by
    change (if (permBlockOfSlice bit Tq P hP start).evalPerm (projBlocks bit Tq s) u = v
      then (1 : ℝ) else 0) = _
    rw [permBlockOfSlice_evalPerm]

private theorem permBlockOfSlice_unifMat {X Vq : Type} [Fintype Vq]
    [Nonempty Vq] (bit : X → Bool) {q L W : ℕ} (Tq : Tower X q Vq)
    (P : ReadOnceProgram L (Fin W) Bool) (hP : P.IsPermutation) (start : ℕ) (u v : Fin W) :
    (permBlockOfSlice bit Tq P hP start).unifMat u v = unifBlockMat P start (2 ^ q) u v := by
  simp only [PermBlock.unifMat, unifBlockMat]
  dsimp only [permBlockOfSlice]
  exact expect_congr rfl fun y _ => by
    change (if (permBlockOfSlice bit Tq P hP start).evalPerm y u = v then (1 : ℝ) else 0) = _
    rw [permBlockOfSlice_evalPerm]

/-- Weighted acceptance indicator along the `j`-th spine distribution. -/
private noncomputable def spineStepTerm {W r : ℕ} {X V : Type} [Fintype X] [Fintype V]
    {bit : X → Bool} (hbit : IsBalancedBit bit)
    (T : Tower X r V) (P : ReadOnceProgram (2 ^ r) (Fin W) Bool)
    {mStar mHi : ℕ} (sp : DyadicSpine r mStar mHi) (v₀ : Fin W) (S₀ : Finset (Fin W))
    (h : BitString (2 ^ r) → ℝ) (j : ℕ) (x : BitString (2 ^ r)) : ℝ :=
  (∑ u : Fin W, spineDist bit hbit T P sp v₀ j u *
    (if stateRun P (sp.pref j) mStar u x ∈ S₀ then (1 : ℝ) else 0)) * h x

private theorem spineReplacement_perm_step_pointwise {W r : ℕ}
    {X V : Type} [Fintype X] [Nonempty X] [Fintype V]
    {bit : X → Bool} (hbit : IsBalancedBit bit)
    (T : Tower X r V) (P : ReadOnceProgram (2 ^ r) (Fin W) Bool)
    {mStar mHi : ℕ} (sp : DyadicSpine r mStar mHi) (v₀ : Fin W) (S₀ : Finset (Fin W))
    (h : BitString (2 ^ r) → ℝ) (j : Fin sp.len) (x : BitString (2 ^ r)) :
    let μ := spineDist bit hbit T P sp v₀
    let step := towerStepAt T (sp.exp j) (sp.exp_lt j)
    let Mgen := genBlockMat bit step.prev P (sp.pref j.val)
    let gR_raw : BitString (2 ^ r) → Fin W → ℝ := fun x z =>
      h x * centeredInd (preimage P (sp.pref (j.val + 1)) mStar x S₀) z
    spineStepTerm hbit T P sp v₀ S₀ h j.val x -
      spineStepTerm hbit T P sp v₀ S₀ h (j.val + 1) x =
      ∑ z : Fin W, (∑ a : Fin W, μ j.val a *
        ((if Regular.detRun P.stepAt (sp.pref j.val)
            (sliceBits x (sp.pref j.val) (2 ^ sp.exp j)) a = z
            then (1 : ℝ) else 0) - Mgen a z)) * gR_raw x z := by
  intro μ step Mgen gR_raw
  set Sj := preimage P (sp.pref (j.val + 1)) mStar x S₀
  let stepOf (a : Fin W) : Fin W :=
    Regular.detRun P.stepAt (sp.pref j.val) (sliceBits x (sp.pref j.val) (2 ^ sp.exp j)) a
  have hstep_run (a : Fin W) : stateRun P (sp.pref j.val) (sp.pref (j.val + 1)) a x = stepOf a := by
    unfold stateRun
    generalize hlen : sp.pref (j.val + 1) - sp.pref j.val = d
    rw [sp.pref_succ j, Nat.add_sub_cancel_left] at hlen
    subst hlen
    rfl
  let dvec (z : Fin W) : ℝ :=
    ∑ a : Fin W, μ j.val a * ((if stepOf a = z then (1 : ℝ) else 0) - Mgen a z)
  have hsum_zero : ∑ z : Fin W, dvec z = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun a _ => ?_
    rw [← mul_sum, sum_sub_distrib]
    simp only [sum_ite_eq, mem_univ, ↓reduceIte, Mgen, genBlockMat, ← expect_sum_comm,
      Fintype.expect_const, sub_self, mul_zero]
  have hcenter : ∑ z : Fin W, dvec z * gR_raw x z = (∑ z : Fin W, dvec z * indVec Sj z) * h x := by
    change ∑ z : Fin W, dvec z * (h x * (indVec Sj z - (#Sj : ℝ) / W)) = _
    rw [show ∑ z : Fin W, dvec z * (h x * (indVec Sj z - (#Sj : ℝ) / W)) =
        (∑ z : Fin W, dvec z * indVec Sj z) * h x -
          (∑ z : Fin W, dvec z) * (h x * ((#Sj : ℝ) / W)) by sum_ring,
      hsum_zero, zero_mul, sub_zero]
  change _ = ∑ z : Fin W, dvec z * gR_raw x z
  rw [hcenter, spineStepTerm, spineStepTerm, ← sub_mul]
  congr 1
  have hLterm : ∑ a : Fin W, μ j.val a *
      (if stateRun P (sp.pref j.val) mStar a x ∈ S₀ then (1 : ℝ) else 0) =
      ∑ z : Fin W, (∑ a : Fin W, μ j.val a * (if stepOf a = z then (1 : ℝ) else 0)) *
        indVec Sj z := by
    simp_rw [sum_mul, mul_assoc, ite_mul, one_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_sum, sum_ite_eq, ite_eq_left (mem_univ _),
      stateRun_trans P (sp.pref_mono (Nat.le_succ _) j.isLt) (sp.pref_le_mStar j.isLt),
      hstep_run a]
    simp [indVec, Sj, mem_preimage]
  rw [hLterm]
  simp only [dvec, mul_sub, sum_sub_distrib, μ, spineDist, j.isLt, ↓reduceDIte, vecMulMat, Mgen,
    step, sub_mul, indVec, Sj, mem_preimage]

private theorem spineReplacement_perm_step_bound {W r : ℕ} (hW : 2 ≤ W) {lam : ℝ} (hlam0 : 0 ≤ lam)
    {X V : Type} [Fintype X] [Fintype V]
    {bit : X → Bool} (hbit : IsBalancedBit bit)
    (T : Tower X r V) (hT : T.AllSpectralLe lam)
    (P : ReadOnceProgram (2 ^ r) (Fin W) Bool) (hP : P.IsPermutation)
    {mStar mHi : ℕ} (hm1 : mStar < mHi) (hm2 : mHi ≤ 2 ^ r)
    (sp : DyadicSpine r mStar mHi) (v₀ : Fin W) (S₀ : Finset (Fin W))
    (h : BitString (2 ^ r) → ℝ) (hdep : DependsOnInterval mStar mHi h)
    (hbdd : ∀ x, |h x| ≤ 1) (j : Fin sp.len) :
    let μ := spineDist bit hbit T P sp v₀
    |(𝔼 v : V, spineStepTerm hbit T P sp v₀ S₀ h j.val (projBlocks bit T v)) -
      (𝔼 v : V, spineStepTerm hbit T P sp v₀ S₀ h (j.val + 1) (projBlocks bit T v))| ≤
      lam * (Real.sqrt W / 2) *
        Real.sqrt ((∑ u : Fin W, μ j.val u ^ 2) - (∑ u : Fin W, μ (j.val + 1) u ^ 2)) := by
  have : Nonempty X := hbit.nonempty
  intro μ
  let step := towerStepAt T (sp.exp j) (sp.exp_lt j)
  let Bblock := permBlockOfSlice bit step.prev P hP (sp.pref j.val)
  let Xv (u : step.V) : Fin W → ℝ :=
    vecMulMat (μ j.val) (permMat (Bblock.evalPerm (projBlocks bit step.prev u)))
  let fL (z : Fin W) (y : BitString (2 ^ sp.exp j)) : ℝ :=
    ∑ a : Fin W, μ j.val a *
      ((if Regular.detRun P.stepAt (sp.pref j.val) y a = z then (1 : ℝ) else 0) -
        genBlockMat bit step.prev P (sp.pref j.val) a z)
  let gR_raw : BitString (2 ^ r) → Fin W → ℝ := fun x z =>
    h x * centeredInd (preimage P (sp.pref (j.val + 1)) mStar x S₀) z
  let fR (z : Fin W) (y : BitString (2 ^ sp.exp j)) : ℝ :=
    gR_raw (embedBits (2 ^ r) (sp.pref (j.val + 1)) (2 ^ sp.exp j) y) z
  let F (u : step.V) (z : Fin W) : ℝ := fL z (projBlocks bit step.prev u)
  let H (u : step.V) (z : Fin W) : ℝ := fR z (projBlocks bit step.prev u)
  have hXv_mean (z : Fin W) : 𝔼 u : step.V, Xv u z = μ (j.val + 1) z := by
    simp only [Xv, vecMulMat, permMat, expect_sum_comm, ← mul_expect, μ, spineDist, j.isLt,
      ↓reduceDIte, genBlockMat, Bblock, step, permBlockOfSlice_evalPerm]
  have hF_eq (u : step.V) (z : Fin W) : F u z = Xv u z - 𝔼 w : step.V, Xv w z := by
    rw [hXv_mean z]
    simp only [F, fL, Xv, vecMulMat, permMat, mul_sub, sum_sub_distrib, μ, spineDist, j.isLt,
      ↓reduceDIte, step, Bblock, permBlockOfSlice_evalPerm]
  have hF_normSq : 𝔼 u : step.V, ∑ z : Fin W, F u z ^ 2 =
      (∑ z : Fin W, μ j.val z ^ 2) - (∑ z : Fin W, μ (j.val + 1) z ^ 2) := by
    rw [expect_sum_comm]
    simp_rw [hF_eq, Fintype.expect_sub_expect_sq, hXv_mean]
    rw [sum_sub_distrib, ← expect_sum_comm]
    simp_rw [Xv, normSq_vecMulMat_permMat, Fintype.expect_const]
  have hH_normSq : 𝔼 u : step.V, ∑ z : Fin W, H u z ^ 2 ≤ (W : ℝ) / 4 := by
    refine (expect_le_expect fun u _ => ?_).trans_eq (Fintype.expect_const _)
    simp only [H, fR, gR_raw, mul_pow, ← mul_sum]
    exact (mul_le_mul (by
        simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hbdd _) 2)
      (sum_sq_centeredInd_le (by omega) _) (sum_nonneg fun _ _ => sq_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  have hgR_dep : DependsOnInterval (sp.pref (j.val + 1)) mHi gR_raw := fun x y hxy => by
    have hpre : preimage P (sp.pref (j.val + 1)) mStar x S₀ =
        preimage P (sp.pref (j.val + 1)) mStar y S₀ := Finset.ext fun u => by
      simp only [mem_preimage, dependsOnInterval_stateRun P _ _ u x y fun i hlo hhi =>
        hxy i hlo (hhi.trans hm1)]
    exact funext fun z => by
      simp only [gR_raw,
        hdep x y fun i hlo hhi => hxy i ((sp.pref_le_mStar j.isLt).trans hlo) hhi, hpre]
  calc |_ - _|
      = |𝔼 v : V, ∑ z : Fin W,
          fL z (sliceBits (projBlocks bit T v) (sp.pref j.val) (2 ^ sp.exp j)) *
          fR z (sliceBits (projBlocks bit T v) (sp.pref (j.val + 1)) (2 ^ sp.exp j))| := by
        rw [← expect_sub_distrib]
        refine congrArg abs (expect_congr rfl fun v _ => ?_)
        set x := projBlocks bit T v
        simp_rw [fL, fR,
          (congrFun (dependsOnInterval_eq_comp_slice hgR_dep (sp.mHi_le_sibling j) x) _).symm]
        exact spineReplacement_perm_step_pointwise hbit T P sp v₀ S₀ h j x
    _ = |𝔼 u : step.V, 𝔼 e : step.D, ∑ z : Fin W, F u z * H (step.rotMap.neighbor u e) z| := by
        refine congrArg abs ?_
        rw [expect_sum_comm]
        simp_rw [fun z => expect_spine_sibling_eq hbit T (hm1.trans_le hm2) sp j (fL z) (fR z)]
        rw [← expect_sum_comm]
        exact expect_congr rfl fun _ _ => (expect_sum_comm ..).symm
    _ ≤ lam * Real.sqrt ((∑ z : Fin W, μ j.val z ^ 2) - (∑ z : Fin W, μ (j.val + 1) z ^ 2)) *
          (Real.sqrt W / 2) :=
        (hF_normSq ▸ abs_expect_inner_neighbor_le step.rotMap F H fun z => by
          simp_rw [hF_eq]
          exact Fintype.expect_balance fun u => Xv u z).trans <|
          mul_le_mul (mul_le_mul_of_nonneg_right
            (towerStepAt_allSpectralLe T hT (sp.exp j) (sp.exp_lt j)).2 (Real.sqrt_nonneg _))
            ((Real.sqrt_le_sqrt hH_normSq).trans_eq (by
              rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
                Real.sqrt_sq (by norm_num)]))
            (Real.sqrt_nonneg _) (mul_nonneg hlam0 (Real.sqrt_nonneg _))
    _ = _ := by ring

private theorem spineReplacement_perm_heta {W r : ℕ} (hW : 2 ≤ W) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ permLambdaMax W)
    (ih : ∀ q < r, SpineReplacement W ReadOnceProgram.IsPermutation q lam (permConst W))
    {X V : Type} [Fintype X] [Nonempty X]
    {bit : X → Bool} (hbit : IsBalancedBit bit)
    (T : Tower X r V) (hT : T.AllSpectralLe lam)
    (P : ReadOnceProgram (2 ^ r) (Fin W) Bool) (hP : P.IsPermutation)
    {mStar mHi : ℕ} (sp : DyadicSpine r mStar mHi) (j : Fin sp.len) (u v : Fin W) :
    let Bblock := permBlockOfSlice bit (towerStepAt T (sp.exp j) (sp.exp_lt j)).prev
      P hP (sp.pref j.val)
    |Bblock.genMat u v - Bblock.unifMat u v| ≤ 1 / (16 * (W : ℝ) ^ 4) := by
  intro Bblock
  have hspec := towerStepAt_allSpectralLe T hT (sp.exp j) (sp.exp_lt j)
  have hentry := abs_genBlockMat_sub_unifBlockMat_le_of_spineReplacement
    (ClassPred := ReadOnceProgram.IsPermutation)
    (fun h => h.isRegular) (fun a h => padProgram_isPermutation h a)
    (fun st len s0 acc h => sliceProgram_isPermutation h st len s0 acc)
    hlam0 (permConst_pos hW).le (ih (sp.exp j) (sp.exp_lt j))
    hbit (towerStepAt T (sp.exp j) (sp.exp_lt j)).prev hspec.1 P hP (sp.pref j.val) u v
  rw [permBlockOfSlice_genMat, permBlockOfSlice_unifMat]
  have hW1 : (0 : ℝ) < (W : ℝ) - 1 := by cast_linarith [hW]
  have hC := permConst_pos hW
  refine hentry.trans ((mul_le_mul_of_nonneg_left hlam_le (by positivity)).trans_eq ?_)
  rw [mul_assoc, permConst_mul_permLambdaMax hW]
  have hW1ne : (W : ℝ) - 1 ≠ 0 := hW1.ne'
  have hWne : (W : ℝ) ≠ 0 := by positivity
  field_simp

/-- **Spine replacement closure for permutation ROBPs (`SR(W, Perm_W, r, C_perm(W))`)**: for every
width `W ≥ 2`, every `r : ℕ`, and every `0 ≤ lam ≤ permLambdaMax W`, the spine replacement property
holds for all permutation ROBPs of width `W` with constant `permConst W`. -/
theorem spineReplacement_perm {W : ℕ} (hW : 2 ≤ W) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ permLambdaMax W) :
    ∀ r : ℕ, SpineReplacement W ReadOnceProgram.IsPermutation r lam (permConst W) := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro X V _ _ _ bit hbit T hT P hP mStar mHi hm0 hm1 hm2 v₀ S₀ h hdep hbdd
    have : Nonempty X := hbit.nonempty
    dsimp only
    set sp := mkDyadicSpine r mStar mHi hm1 hm2
    set μ := spineDist bit hbit T P sp v₀
    let E : ℕ → ℝ := fun j => 𝔼 v : V, spineStepTerm hbit T P sp v₀ S₀ h j (projBlocks bit T v)
    have hE0 : E 0 =
        𝔼 v : V, (if stateRun P 0 mStar v₀ (projBlocks bit T v) ∈ S₀ then (1 : ℝ) else 0) *
          h (projBlocks bit T v) :=
      expect_congr rfl fun v _ => congrArg (· * _) (by
        simp only [spineDist, sp.pref_zero, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ,
          ↓reduceIte])
    simp_rw [sub_mul]
    rw [expect_sub_distrib, ← hE0]
    change |E 0 - E sp.len| ≤ permConst W * lam
    let Bseq : Fin sp.len → PermBlock W := fun j =>
      permBlockOfSlice bit (towerStepAt T (sp.exp j) (sp.exp_lt j)).prev P hP (sp.pref j.val)
    have hμ_eq_evol (j : ℕ) (hj : j ≤ sp.len) :
        μ j = PermBlock.evolVec Bseq (fun u => if u = v₀ then 1 else 0) j hj := by
      induction j with
      | zero => rfl
      | succ j ihj =>
        funext z
        simp only [μ, spineDist, Nat.lt_of_succ_le hj, ↓reduceDIte, PermBlock.evolVec, vecMulMat,
          Bseq, ← ihj (Nat.le_of_lt hj), permBlockOfSlice_genMat]
    have hnorm_e0 : ∑ u : Fin W, ((if u = v₀ then (1 : ℝ) else 0) - 1 / W) ^ 2 ≤ 1 := by
      have hc := sum_sq_centeredInd (by omega : 0 < W) ({v₀} : Finset (Fin W))
      simp only [centeredInd, indVec, mem_singleton, card_singleton, Nat.cast_one] at hc
      linarith [hc, show (0 : ℝ) < 1 / W by positivity]
    have hsub42 : PermBlock.totalSqrtDrop Bseq (fun u => if u = v₀ then 1 else 0) ≤
        permK W (W - 1) :=
      (PermBlock.sum_sqrt_normSq_drop_le_sub_const hW Bseq
        (spineReplacement_perm_heta hW hlam0 hlam_le ih hbit T hT P hP sp)
        (fun u => if u = v₀ then 1 else 0) (1 / W)).trans
        ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm_e0)
          (permK_nonneg hW (W - 1))).trans_eq (by rw [Real.sqrt_one, mul_one]))
    calc |E 0 - E sp.len|
        = |∑ j : Fin sp.len, (E j.val - E (j.val + 1))| := by
          rw [Fin.sum_univ_eq_sum_range (f := fun k => E k - E (k + 1)), Finset.sum_range_sub']
      _ ≤ ∑ j : Fin sp.len, |E j.val - E (j.val + 1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin sp.len, lam * (Real.sqrt W / 2) *
            Real.sqrt (PermBlock.evolDrop Bseq (fun u => if u = v₀ then 1 else 0) j) :=
          sum_le_sum fun j _ => by
            simpa only [PermBlock.evolDrop, ← hμ_eq_evol j.val (Nat.le_of_lt j.isLt),
              ← hμ_eq_evol (j.val + 1) j.isLt] using
              spineReplacement_perm_step_bound hW hlam0 hbit T hT P hP hm1 hm2 sp v₀ S₀ h hdep
                hbdd j
      _ = lam * (Real.sqrt W / 2) *
            PermBlock.totalSqrtDrop Bseq (fun u => if u = v₀ then 1 else 0) := (mul_sum ..).symm
      _ ≤ lam * (Real.sqrt W / 2) * permK W (W - 1) :=
          mul_le_mul_of_nonneg_left hsub42 (by positivity)
      _ = permConst W * lam := by
          unfold permConst
          ring

/-- **Self-Contained All-Width Permutation ROBP INW Bound**:
for every width `W ≥ 2`, every `r : ℕ`, every `0 ≤ lam ≤ permLambdaMax W`, every balanced
projection `bit : X → Bool`, every `r`-level binary INW tower `T : Tower X r V` with
`T.AllSpectralLe lam`, every ordered permutation ROBP `P : ReadOnceProgram n (Fin W) Bool` of
length `n ≤ 2 ^ r`, every subinterval `[a, a + n) ⊆ [0, 2 ^ r)`, and every initial distribution
`μ₀ ∈ Δ(Fin W)`,
`|Pr_{G_r}[P = 1] - Pr_U[P = 1]| ≤ |A| (W - |A|) C_perm(W) lam`. -/
theorem inw_fools_permutation_robp {W r : ℕ} (hW : 2 ≤ W) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ permLambdaMax W)
    {X V : Type} [Fintype X] [Fintype V]
    {bit : X → Bool} (hbit : IsBalancedBit bit)
    (T : Tower X r V) (hT : T.AllSpectralLe lam)
    {n : ℕ} (P : ReadOnceProgram n (Fin W) Bool) (hP : P.IsPermutation)
    (a : ℕ) (ha : a + n ≤ 2 ^ r)
    (μ₀ : Fin W → ℝ) (hμ0 : ∀ u, 0 ≤ μ₀ u) (hμ1 : ∑ u, μ₀ u = 1) :
    let A := univ.filter fun v : Fin W => P.accept v = true
    |(𝔼 v : V, ∑ u : Fin W, μ₀ u *
          (if P.accept (Regular.detRun P.stepAt 0 (sliceBits (projBlocks bit T v) a n) u)
            then (1 : ℝ) else 0)) -
      (𝔼 x : BitString n, ∑ u : Fin W, μ₀ u *
          (if P.accept (Regular.detRun P.stepAt 0 x u) then (1 : ℝ) else 0))| ≤
      (#A : ℝ) * ((W : ℝ) - #A) * permConst W * lam := by
  have : Nonempty X := hbit.nonempty
  have : Nonempty V := T.nonempty_seed
  exact abs_expect_eval_sub_le_of_spineReplacement
    (ClassPred := ReadOnceProgram.IsPermutation)
    (fun h => h.isRegular) (fun a h => padProgram_isPermutation h a)
    hlam0 (permConst_pos hW).le (spineReplacement_perm hW hlam0 hlam_le r)
    hbit T hT P hP a ha μ₀ hμ0 hμ1

/-- **All-Width Permutation ROBP INW Bound (`INW.Tower Bool` density form)**: for
`T : INW.Tower Bool r V` and a permutation ROBP `P : ReadOnceProgram (2 ^ r) (Fin W) Bool`,
`|dens {v | P.eval (T.blocks v)} - dens {x | P.eval x}| ≤ |A| (W - |A|) C_perm(W) lam`. -/
theorem inw_fools_permutation_robp_bool {W r : ℕ} (hW : 2 ≤ W) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam_le : lam ≤ permLambdaMax W)
    {V : Type} [Fintype V]
    (T : Tower Bool r V) (hT : T.AllSpectralLe lam)
    (P : ReadOnceProgram (2 ^ r) (Fin W) Bool) (hP : P.IsPermutation) :
    let A := univ.filter fun v : Fin W => P.accept v = true
    |(dens {v : V | P.eval (T.blocks v) = true} : ℝ) -
        dens {x : BitString (2 ^ r) | P.eval x = true}| ≤
      (#A : ℝ) * ((W : ℝ) - #A) * permConst W * lam := by
  have : Nonempty V := T.nonempty_seed
  have h := inw_fools_permutation_robp hW hlam0 hlam_le isBalancedBit_id T hT P hP 0 (by simp)
    (fun u => if u = P.start then 1 else 0) (fun _ => by split_ifs <;> norm_num) (by simp)
  dsimp only at h ⊢
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte,
    sliceBits_zero_self, projBlocks_id, Regular.detRun_stepAt_eq_finalState] at h
  rw [← Fintype.expect_boole, ← Fintype.expect_boole]
  exact h

end Cslib.Crypto.PRG.RegularWidth4INW
