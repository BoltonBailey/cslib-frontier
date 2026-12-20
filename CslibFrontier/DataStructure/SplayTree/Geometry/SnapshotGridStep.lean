/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SplayTree.Geometry.CoarseProfile
public import CslibFrontier.DataStructure.SplayTree.Geometry.SevenMarker
public import CslibFrontier.Foundations.Combinatorics.PermutationPattern.MarcusTardos
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotBundleCounting
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotDiscardCounting
import CslibFrontier.DataStructure.SplayTree.Geometry.SnapshotShortRays

/-!
# Rightward multiscale grid contraction step

This module combines occupied-source losses, early-empty losses, short-ray marker estimates,
pair thinning, and interval-bundle charging to prove `rightwardGridStep_of_avoidsPermutation`:
every admissible coarse rightward family on a pattern-avoiding weakly visible history obeys
`RightwardGridStep X G (gridStepConstant s) (s * 7 - 1)`.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.gridStepConstant`: uniform coefficient depending only on
  the avoided permutation size `s`.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.rightwardGridStep_of_avoidsPermutation`:
  single-direction `RightwardGridStep` contraction bound for pattern-avoiding weakly visible
  histories.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.PermutationPattern

/-- Uniform grid-step coefficient for marker and boundary errors of an `s`-pattern. -/
@[expose] def gridStepConstant (s : ℕ) : ℕ :=
  (1 + 2 * markerPieceConstant s) * (5 + 16 * (1 + permutationLinearConstant s)) +
    7 * markerPieceConstant s * permutationLinearConstant s +
    7 * markerPieceConstant s + 2 * (1 + permutationLinearConstant s)

private theorem combine_grid_step_bounds
    (C P : ℝ) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (e e' occ early late M N b d k L : ℝ)
    (hN : 0 ≤ N) (hE' : 0 ≤ e') (hb : 0 ≤ b) (hd : 0 ≤ d) (hk : 0 < k) (hL : 0 ≤ L)
    (hbig : 1 ≤ k * k * L)
    (hsplit : e ≤ occ + early + late)
    (hocc : occ ≤ C * (3 * P * b + N / k + 2 * P * b * (k * k * L)))
    (hearly : early ≤ 2 * (1 + P) * b)
    (hlate : late ≤ M + 2 * C * (M + N / k + 2 * b * (k * k * L)))
    (hM : M ≤ k * e' + 4 * (N / k) + (16 * (1 + P)) * (b * d / k)) :
    e ≤ ((1 + 2 * C) * (5 + 16 * (1 + P)) + 7 * C * P + 7 * C + 2 * (1 + P)) *
      (k * e' + N / k + b * k ^ 2 * L + b * d / k) := by
  let U := k * e' + N / k + b * k ^ 2 * L + b * d / k
  have h1 : 0 ≤ k * e' := by positivity
  have h2 : 0 ≤ N / k := by positivity
  have h3 : 0 ≤ b * k ^ 2 * L := by positivity
  have h4 : 0 ≤ b * d / k := by positivity
  have hbu : b ≤ U := by nlinarith
  have hm : M ≤ (5 + 16 * (1 + P)) * U := by nlinarith
  have hAo : occ ≤ (5 * C * P + C) * U := by
    have hCP : 0 ≤ C * P := by positivity
    nlinarith [mul_nonneg hCP (sub_nonneg.mpr hbu),
      mul_nonneg hCP (sub_nonneg.mpr (show b * k ^ 2 * L ≤ U by linarith))]
  nlinarith [mul_nonneg (mul_nonneg hC hP) (hb.trans hbu)]

private theorem exists_thin_lateEmpty_bound {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X))
    {D d k : ℕ} [NeZero d] (hk : 0 < k) (hfactor : d ≤ X.length ⌈/⌉ D)
    {E : Finset (Point n)} (hE : IsCoarseRightwardFamily X D G E) :
    ∃ E' ⊆ E, IsCoarseRightwardFamily X (D * d) G E' ∧
      (((lateEmptyParentRepresentatives X G D d E).image
          (childVertexParentKey X G D d)).card : ℝ) ≤
        k * E'.card + 4 * ((G.card : ℝ) / k) +
          (16 * (1 + (permutationLinearConstant s : ℝ))) *
            (((X.length ⌈/⌉ D : ℕ) : ℝ) * d / k) := by
  have hd : 0 < d := NeZero.pos d
  let L := lateEmptyParentRepresentatives X G D d E
  have hLsub : L ⊆ E := Finset.filter_subset _ _
  let label := childVertexParentKey X G D d
  obtain ⟨F, hFL', hFinj, hFimg⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn
    (↑L : Set (Point n)) (L.image label) fun _ hb => Finset.mem_image.mp hb
  have hFL : F ⊆ L := fun _ hp => hFL' hp
  have hF := (hE.mono hLsub).mono hFL
  obtain ⟨E', hE'F, hE', hpair⟩ := exists_coarseParentFamily_card_bound hG hF
    { source_empty := fun _ hp => (Finset.mem_filter.mp (hFL hp)).2.1
      receipt_after := fun _ hp => (Finset.mem_filter.mp (hFL hp)).2.2
      key_band_inj := fun _ hp _ hq hv hb => hFinj hp hq (Prod.ext hv hb) } k
  refine ⟨E', hE'F.trans (hFL.trans hLsub), hE', ?_⟩
  let B := X.length ⌈/⌉ D
  let P := permutationLinearConstant s
  have hO : (uniformOccupied X (D * d)).card ≤ P * (X.length ⌈/⌉ (D * d)) := by
    simpa only [hlen, max_self] using
      card_uniformOccupied_le (D := D * d) (Nat.mul_pos hE.width_pos hd) havoid
  have hV : (F.image (sourceVertex X (D * d) G)).card ≤ (1 + P) * (X.length ⌈/⌉ (D * d)) := by
    have hW := Nat.mul_pos hE.width_pos hd
    have := (card_image_sourceVertex_le hF.subset_strictlyVisible hW).trans (by gcongr)
    linarith
  have hB := Nat.mul_ceilDiv_mul_le_two_mul_ceilDiv (m := X.length) hE.width_pos hd hfactor
  have hboundary :
      2 * ((F.image (sourceVertex X (D * d) G)).card * (d * d)) ≤ 4 * (1 + P) * B * d := by
    have := Nat.mul_le_mul_right (d * d) hV
    have := Nat.mul_le_mul_left ((1 + P) * d) hB
    nlinarith
  have hpairN : k * (L.image label).card ≤ k * k * E'.card + 4 * (G.card + 4 * (1 + P) * B * d) :=
    ((Finset.card_image_of_injOn hFinj).symm.trans (congrArg Finset.card hFimg)) ▸
      hpair.trans (by gcongr)
  have hreal : (k : ℝ) * ((L.image label).card : ℝ) ≤ (k : ℝ) * k * E'.card +
      4 * ((G.card : ℝ) + 4 * (1 + (P : ℝ)) * (B : ℝ) * d) := by exact_mod_cast hpairN
  rw [← le_div_iff₀' (by positivity : (0 : ℝ) < k)] at hreal
  refine hreal.trans_eq ?_
  field_simp
  ring

/-- A pattern-avoiding weakly visible history satisfies the single-direction `RightwardGridStep`
multiscale contraction inequality with coefficient `gridStepConstant s`. -/
theorem rightwardGridStep_of_avoidsPermutation {n s : ℕ}
    {X : List (Fin n)} {G : History n} (hG : WeaklyVisible X G) (hlen : X.length = n)
    (π : Equiv.Perm (Fin s)) (havoid : AvoidsPermutation π (initialGrid X)) :
    RightwardGridStep X G (gridStepConstant s) (s * 7 - 1) := by
  classical
  intro D d k _ hd hfactor hk E hE
  have : NeZero d := ⟨by omega⟩
  have hk0 : 0 < k := by omega
  obtain ⟨E', hE'sub, hE', hM⟩ := exists_thin_lateEmpty_bound hG hlen π havoid hk0 hfactor hE
  refine ⟨E', hE'sub, hE', ?_⟩
  let L := lateEmptyParentRepresentatives X G D d E
  let B := X.length ⌈/⌉ D
  let P := permutationLinearConstant s
  let C := markerPieceConstant s
  let N := G.card
  let M := (L.image (childVertexParentKey X G D d)).card
  let J := Multiscale.logFactor (s * 7 - 1) d
  have hdiv : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N k)
  have hoccR : ((occupiedParentSourceRepresentatives X G D d E).card : ℝ) ≤
      C * (3 * P * B + (N : ℝ) / k + 2 * P * B * (k * k * J)) :=
    (by exact_mod_cast card_occupiedParentSourceRepresentatives_le hG hlen π havoid hk0 hfactor hE :
      ((occupiedParentSourceRepresentatives X G D d E).card : ℝ) ≤
        C * (3 * P * B + ((N / k : ℕ) : ℝ) + 2 * P * B * (k * k * J))).trans (by gcongr)
  have hlateR : (L.card : ℝ) ≤ (M : ℝ) + 2 * C * (M + (N : ℝ) / k + 2 * B * (k * k * J)) :=
    (by
      exact_mod_cast card_representatives_le_pair_count hG hlen π havoid hk0 hfactor
        (hE.mono (Finset.filter_subset _ _)) :
      (L.card : ℝ) ≤ M + 2 * C * (M + ((N / k : ℕ) : ℝ) + 2 * B * (k * k * J))).trans (by gcongr)
  have hbig : (1 : ℝ) ≤ (k : ℝ) * k * J := by
    have : 1 ≤ J := Nat.one_le_pow _ _ (by omega)
    exact_mod_cast (by nlinarith : 1 ≤ k * k * J)
  simpa only [gridStepConstant, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using
    combine_grid_step_bounds (C : ℝ) (P : ℝ) (by positivity) (by positivity)
      (E.card : ℝ) (E'.card : ℝ) ((occupiedParentSourceRepresentatives X G D d E).card : ℝ)
      ((earlyEmptyParentRepresentatives X G D d E).card : ℝ) (L.card : ℝ) (M : ℝ) (N : ℝ)
      (B : ℝ) (d : ℝ) (k : ℝ) (J : ℝ) (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity) hbig
      (by exact_mod_cast card_le_occupied_add_early_add_late X G D d hE) hoccR
      (by exact_mod_cast card_earlyEmptyParentRepresentatives_le hlen π havoid hfactor hE) hlateR hM

end Cslib.DataStructure.SplayTree.Geometry
