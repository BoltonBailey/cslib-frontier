/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.BinaryGolay
public import CslibFrontier.Foundations.Geometry.Euclidean.SphericalDesign
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.Data.Code.CosetWeight
import CslibFrontier.Foundations.Data.Finset.CardAddOne
import CslibFrontier.Foundations.Data.Finset.FiberParity
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Geometry.Euclidean.TupleShellAveraging
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spherical `11`-design configuration of `196560` vectors for `Λ_{24}`

This module packages the explicit `196560`-vector configuration `leechMinShell` on the sphere of
radius `√32` in `ℝ^24` (corresponding to the minimal vectors of `√8 · Λ_{24}` built from the
extended binary Golay code `extBinaryGolay24` and its `759`-octad Steiner system
`binaryGolayOctads`) and proves as an intermediate step (a step toward the spherical `11`-design
property of `Λ_{24}`, after [DelsarteGoethalsSeidel1977], [Venkov2001]; not yet connected to an
`IsZLattice` or `ZLattice.minimum` construction for `Λ_{24}`, not covering other norm shells or
extremality/tightness, and not the full cited lattice endpoint — tracked in #17876) that
`leechMinShell` is a spherical `11`-design and fails to form a spherical `12`-design.

## Main definitions

* `Cslib.ForMathlib.ZLattice.leechMinShell`: explicit `196560`-vector norm-`√32` configuration in
  `ℝ^24` corresponding to the minimal vectors of `√8 · Λ_{24}` (interface lemmas:
  `Cslib.ForMathlib.ZLattice.mem_leechMinShell_iff`,
  `Cslib.ForMathlib.ZLattice.leechMinShell_nonempty`).

## Main results

* `Cslib.ForMathlib.ZLattice.leechMinShell_card`,
  `Cslib.ForMathlib.ZLattice.mem_leechMinShell_norm`,
  `Cslib.ForMathlib.ZLattice.leechMinShell_neg_mem`: cardinality `196560`, norm `√32`, and
  antipodality of `leechMinShell`.
* `Cslib.ForMathlib.ZLattice.isSphericalDesign_leechMinShell`: `leechMinShell` is a spherical
  `11`-design (intermediate finite-configuration step toward `Λ_{24}`).
* `Cslib.ForMathlib.ZLattice.not_isSphericalDesign_leechMinShell_twelve`: `leechMinShell` fails to
  form a spherical `12`-design.

## References

* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), no. 3, 363–388 ([DelsarteGoethalsSeidel1977]; bibliographic metadata only, internal
  locators not inspected locally).
* B. Venkov, *Réseaux et designs sphériques*, in *Réseaux euclidiens, designs sphériques et
  formes modulaires*, Monogr. L'Enseign. Math. 37, Geneva, 2001, pp. 10–86 ([Venkov2001];
  bibliographic metadata only, internal locators not inspected locally).
-/

public section

namespace Cslib.ForMathlib.ZLattice

open Cslib.BitString Cslib.Code.TietavainenGolay Cslib.ForMathlib.SphericalDesign
open scoped BigOperators

section SteinerGolay

private noncomputable def golayCodewords : Finset (Fin 24 → ZMod 2) :=
  open Classical in Finset.univ.filter (· ∈ extBinaryGolay24)

private theorem mem_golayCodewords {c : Fin 24 → ZMod 2} :
    c ∈ golayCodewords ↔ c ∈ extBinaryGolay24 := by
  classical
  simp only [golayCodewords, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem golayCodewords_card : golayCodewords.card = 4096 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases extBinaryGolay24_properties with ⟨hdim, _⟩
  have hcard := @card_finset_of_submodule (ZMod 2) _ _ 24 extBinaryGolay24 _
  rw [hdim, ZMod.card] at hcard
  have hconv : golayCodewords.card =
      (Finset.univ.filter fun c : Fin 24 → ZMod 2 => c ∈ extBinaryGolay24).card := by
    unfold golayCodewords; congr 1
  rw [hconv, hcard]; norm_num

private noncomputable def golayOctads : Finset (Finset (Fin 24)) :=
  open Classical in binaryGolayOctads

private theorem mem_golayOctads_iff {B : Finset (Fin 24)} :
    B ∈ golayOctads ↔
      ∃ c ∈ extBinaryGolay24, codeWordWeight c = 8 ∧
        (Finset.univ.filter fun i => c i ≠ 0) = B := by
  classical
  exact mem_binaryGolayOctads_iff

private theorem golayOctads_isSteinerSystem :
    golayOctads.card = 759 ∧ IsSteinerSystem 5 8 24 golayOctads := by
  classical
  exact octads_isSteinerSystem

private theorem card_mem_golayOctads {B : Finset (Fin 24)} (hB : B ∈ golayOctads) : B.card = 8 :=
  golayOctads_isSteinerSystem.right.left B hB

private theorem card_golayOctads_superset (T : Finset (Fin 24)) (hT : T.card ≤ 5) :
    (golayOctads.filter fun B => T ⊆ B).card * (8 - T.card).choose (5 - T.card) =
      (24 - T.card).choose (5 - T.card) := by
  let Srem := (Finset.univ \ T).powersetCard (5 - T.card)
  let U := (golayOctads.filter fun B => T ⊆ B).biUnion fun B => (B \ T).powersetCard (5 - T.card)
  have hdisj : ∀ B₁ ∈ golayOctads.filter fun B => T ⊆ B,
      ∀ B₂ ∈ golayOctads.filter fun B => T ⊆ B,
        B₁ ≠ B₂ → Disjoint ((B₁ \ T).powersetCard (5 - T.card))
          ((B₂ \ T).powersetCard (5 - T.card)) := by
    intro B₁ h1 B₂ h2 hne
    rw [Finset.disjoint_left]
    intro X hX1 hX2
    rcases Finset.mem_filter.mp h1 with ⟨hB1, hTB1⟩
    rcases Finset.mem_filter.mp h2 with ⟨hB2, hTB2⟩
    rcases Finset.mem_powersetCard.mp hX1 with ⟨hXB1, hXcard⟩
    have hXB2 : X ⊆ B₂ \ T := (Finset.mem_powersetCard.mp hX2).left
    have hdisjTX : Disjoint T X := Finset.disjoint_left.mpr fun a haT haX =>
      (Finset.mem_sdiff.mp (hXB1 haX)).right haT
    have hTX5 : (T ∪ X).card = 5 := by
      rw [Finset.card_union_of_disjoint hdisjTX, hXcard]; omega
    obtain ⟨B, _, huniq⟩ := golayOctads_isSteinerSystem.right.right (T ∪ X) hTX5
    have heq1 := huniq B₁ ⟨hB1, Finset.union_subset hTB1 (hXB1.trans Finset.sdiff_subset)⟩
    have heq2 := huniq B₂ ⟨hB2, Finset.union_subset hTB2 (hXB2.trans Finset.sdiff_subset)⟩
    exact hne (heq1.trans heq2.symm)
  have heq : U = Srem := by
    ext X
    simp only [U, Srem, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨B, ⟨_, _⟩, hXBT, hXc⟩
      exact ⟨fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        (Finset.mem_sdiff.mp (hXBT ha)).right⟩, hXc⟩
    · rintro ⟨hXuniv, hXc⟩
      have hdisjTX : Disjoint T X := Finset.disjoint_left.mpr fun a haT haX =>
        (Finset.mem_sdiff.mp (hXuniv haX)).right haT
      have hTX5 : (T ∪ X).card = 5 := by
        rw [Finset.card_union_of_disjoint hdisjTX, hXc]; omega
      obtain ⟨B, ⟨hB, hTB⟩, _⟩ := golayOctads_isSteinerSystem.right.right (T ∪ X) hTX5
      refine ⟨B, ⟨hB, Finset.subset_union_left.trans hTB⟩, fun a ha => ?_, hXc⟩
      exact Finset.mem_sdiff.mpr ⟨hTB (Finset.mem_union_right _ ha),
        (Finset.mem_sdiff.mp (hXuniv ha)).right⟩
  have hU_card : U.card = (golayOctads.filter fun B => T ⊆ B).card *
      (8 - T.card).choose (5 - T.card) := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ B ∈ golayOctads.filter fun B => T ⊆ B,
        ((B \ T).powersetCard (5 - T.card)).card = (8 - T.card).choose (5 - T.card) :=
      fun B hB => by
        rcases Finset.mem_filter.mp hB with ⟨hBg, hTB⟩
        rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hTB, card_mem_golayOctads hBg]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [← hU_card, heq]
  simp only [Srem, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
    Finset.card_univ, Fintype.card_fin]

private theorem card_golayOctads_superset_eval (T : Finset (Fin 24)) (hT : T.card ≤ 5) :
    (golayOctads.filter fun B => T ⊆ B).card =
      if T.card = 0 then 759 else if T.card = 1 then 253 else if T.card = 2 then 77
      else if T.card = 3 then 21 else if T.card = 4 then 5 else 1 := by
  have h := card_golayOctads_superset T hT
  have hch : Nat.choose 8 5 = 56 ∧ Nat.choose 24 5 = 42504 ∧
      Nat.choose 7 4 = 35 ∧ Nat.choose 23 4 = 8855 ∧
      Nat.choose 6 3 = 20 ∧ Nat.choose 22 3 = 1540 ∧
      Nat.choose 5 2 = 10 ∧ Nat.choose 21 2 = 210 := by decide
  rcases hch with ⟨h85, h245, h74, h234, h63, h223, h52, h212⟩
  interval_cases hTc : T.card <;> norm_num at h ⊢ <;>
    first | omega | (rw [h85, h245] at h; omega) | (rw [h74, h234] at h; omega) |
      (rw [h63, h223] at h; omega) | (rw [h52, h212] at h; omega)

private theorem signVal_bitEquiv_zmod2 (x : ZMod 2) :
    signVal (bitEquiv x) = if x = 0 then (1 : ℝ) else (-1 : ℝ) := by
  rcases ZMod.eq_zero_or_one x with rfl | rfl <;> simp [bitEquiv]

private theorem prod_signVal_bitEquiv_eq (S : Finset (Fin 24)) (c : Fin 24 → ZMod 2) :
    (∏ j ∈ S, signVal (bitEquiv (c j))) = if ∑ j ∈ S, c j = 0 then (1 : ℝ) else (-1 : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [bitEquiv]
  | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
        ← signVal_bitEquiv_zmod2 (∑ j ∈ S, c j), ← signVal_bitEquiv_add, signVal_bitEquiv_zmod2]

private theorem golay_indicator_not_mem {S : Finset (Fin 24)} (hS : S.card ≤ 11) (hSne : S.Nonempty)
    (hNot : S ∉ golayOctads) :
    (fun i : Fin 24 => if i ∈ S then (1 : ZMod 2) else 0) ∉ extBinaryGolay24 := by
  classical
  intro hwG
  let w : Fin 24 → ZMod 2 := fun i => if i ∈ S then 1 else 0
  rcases extBinaryGolay24_properties with ⟨_, _, hwt4, hmin8, _⟩
  have hw_ne : w ≠ 0 := fun h => by
    obtain ⟨a, haS⟩ := hSne
    have := congr_fun h a
    simp only [w, haS, ↓reduceIte, Pi.zero_apply] at this
    exact absurd this (by decide)
  have hsupp : (Finset.univ.filter fun i => w i ≠ 0) = S := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, w]
    by_cases hi : i ∈ S <;> simp [hi]
  have hwt_w : codeWordWeight w = S.card := by rw [codeWordWeight, hsupp]
  have h4 := hwt4 w hwG
  have h8 := hmin8 w hwG hw_ne
  have hS8 : S.card = 8 := by omega
  exact hNot (mem_golayOctads_iff.mpr ⟨w, hwG, hwt_w ▸ hS8, hsupp⟩)

private theorem sum_golay_prod_signVal {S : Finset (Fin 24)} (hS : S.card ≤ 11) :
    (∑ c ∈ golayCodewords, ∏ j ∈ S, signVal (bitEquiv (c j))) =
      if S = ∅ ∨ S ∈ golayOctads then (4096 : ℝ) else 0 := by
  classical
  let w : Fin 24 → ZMod 2 := fun i => if i ∈ S then 1 else 0
  have hdot : ∀ c : Fin 24 → ZMod 2, dotProduct c w = ∑ j ∈ S, c j := fun c => by
    simp only [dotProduct, w, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]
  by_cases hSO : S = ∅ ∨ S ∈ golayOctads
  · rw [ite_eq_left hSO]
    have hconst : ∀ c ∈ golayCodewords, (∏ j ∈ S, signVal (bitEquiv (c j))) = 1 :=
      fun c hc => by
        rw [prod_signVal_bitEquiv_eq]
        rcases hSO with rfl | hOct
        · simp
        · rcases mem_golayOctads_iff.mp hOct with ⟨w₀, hw₀G, _, hw₀S⟩
          have hw₀_eq : w₀ = w := funext fun i => by
            have hi : i ∈ S ↔ w₀ i ≠ 0 := by
              rw [← hw₀S]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases ZMod.eq_zero_or_one (w₀ i) with h | h <;> by_cases his : i ∈ S
            · exact absurd (hi.mp his) (by rw [h]; decide)
            · simp [w, his, h]
            · simp [w, his, h]
            · exact absurd (hi.mpr (by rw [h]; decide)) his
          rcases extBinaryGolay24_properties with ⟨_, hdual, _⟩
          have hd0 := (hdual w).mpr (hw₀_eq ▸ hw₀G) c (mem_golayCodewords.mp hc)
          rw [← hdot c, hd0, ite_eq_left rfl]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one, golayCodewords_card]
    norm_num
  · rw [ite_eq_right hSO]
    have hSne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp fun h => hSO (Or.inl h)
    have hw_not := golay_indicator_not_mem hS hSne fun h => hSO (Or.inr h)
    rcases extBinaryGolay24_properties with ⟨_, hdual, _⟩
    obtain ⟨c₀, hc₀⟩ := not_forall.mp fun h => hw_not ((hdual w).mp h)
    rcases not_imp.mp hc₀ with ⟨hc₀G, hc₀_ne⟩
    have hc₀_val : (∏ j ∈ S, signVal (bitEquiv (c₀ j))) = (-1 : ℝ) := by
      rw [prod_signVal_bitEquiv_eq, ← hdot c₀, ite_eq_right hc₀_ne]
    have hshift : (∑ c ∈ golayCodewords, ∏ j ∈ S, signVal (bitEquiv (c j))) =
        -(∑ c ∈ golayCodewords, ∏ j ∈ S, signVal (bitEquiv (c j))) := by
      have hadd := Cslib.Code.sum_filter_mem_add extBinaryGolay24.toAddSubgroup
        (fun c => ∏ j ∈ S, signVal (bitEquiv (c j))) hc₀G
      have hgolay : golayCodewords = Finset.univ.filter (· ∈ extBinaryGolay24.toAddSubgroup) := by
        ext c
        simp [golayCodewords]
      rw [hgolay]
      conv_lhs => rw [← hadd]
      simp_rw [Pi.add_apply, signVal_bitEquiv_add, Finset.prod_mul_distrib, hc₀_val, mul_neg_one,
        Finset.sum_neg_distrib]
    linarith

end SteinerGolay

section LeechLattice

private noncomputable def leechType3Vec (c : Fin 24 → ZMod 2) (i₀ : Fin 24) :
    EuclideanSpace ℝ (Fin 24) :=
  WithLp.toLp 2 fun j => signVal (bitEquiv (c j)) * (if j = i₀ then (-3 : ℝ) else 1)

private noncomputable def leechType2 : Finset (EuclideanSpace ℝ (Fin 24)) :=
  blockSignShell golayOctads 2

private noncomputable def leechType3 : Finset (EuclideanSpace ℝ (Fin 24)) :=
  open Classical in
  (golayCodewords ×ˢ (Finset.univ : Finset (Fin 24))).image fun q => leechType3Vec q.fst q.snd

private theorem leechType3Vec_inj {c₁ c₂ : Fin 24 → ZMod 2} {i₁ i₂ : Fin 24}
    (heq : leechType3Vec c₁ i₁ = leechType3Vec c₂ i₂) : c₁ = c₂ ∧ i₁ = i₂ := by
  have hc : ∀ j, (leechType3Vec c₁ i₁) j = (leechType3Vec c₂ i₂) j :=
    fun j => congr_arg (fun v : EuclideanSpace ℝ (Fin 24) => v j) heq
  have hi : i₁ = i₂ := by
    by_contra hne
    have h1 := congr_arg abs (hc i₁)
    simp only [leechType3Vec, ↓reduceIte, hne, abs_mul, abs_signVal, one_mul] at h1
    norm_num at h1
  subst hi
  refine ⟨funext fun j => ?_, rfl⟩
  have hj := hc j
  simp only [leechType3Vec] at hj
  have hnz : (if j = i₁ then (-3 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  have hrs := mul_right_cancel₀ hnz hj
  rcases ZMod.eq_zero_or_one (c₁ j) with h1 | h1 <;>
    rcases ZMod.eq_zero_or_one (c₂ j) with h2 | h2 <;>
    simp [h1, h2, bitEquiv] at hrs ⊢ <;>
    norm_num at hrs

private theorem leechType2_card : leechType2.card = 97152 := by
  unfold leechType2
  rw [blockSignShell_card (by norm_num : 0 < 8) (by norm_num : (2 : ℝ) ≠ 0)
      (fun _ hB => card_mem_golayOctads hB),
    golayOctads_isSteinerSystem.left]
  norm_num

private theorem leechType3_card : leechType3.card = 98304 := by
  classical
  unfold leechType3
  rw [Finset.card_image_of_injOn (fun ⟨c₁, i₁⟩ _ ⟨c₂, i₂⟩ _ h => by
    obtain ⟨hc, hi⟩ := leechType3Vec_inj h; subst hc hi; rfl),
    Finset.card_product, golayCodewords_card, Finset.card_univ, Fintype.card_fin]

/-- Explicit `196560`-vector norm-`√32` configuration in `ℝ^24` corresponding to the minimal
vectors of `√8 · Λ_{24}` (`±4 e_i ± 4 e_j`, even-sign `±2` Golay octads, and Golay-signed
`(±3, (±1)^{23})` vectors; connection to `IsZLattice`/`ZLattice.minimum` is tracked separately
in #17876). -/
noncomputable def leechMinShell : Finset (EuclideanSpace ℝ (Fin 24)) :=
  open Classical in dTypeRoots 24 4 ∪ (leechType2 ∪ leechType3)

/-- Membership characterization for `leechMinShell`. -/
theorem mem_leechMinShell_iff {v : EuclideanSpace ℝ (Fin 24)} :
    v ∈ leechMinShell ↔
      (∃ i j : Fin 24, i ≠ j ∧ |v i| = 4 ∧ |v j| = 4 ∧ ∀ k, k ≠ i → k ≠ j → v k = 0) ∨
      (∃ B ∈ (open Classical in binaryGolayOctads), ∃ T ⊆ B, Even T.card ∧
        ∀ k : Fin 24, v k = if k ∈ B then (if k ∈ T then -2 else 2) else 0) ∨
      (∃ c ∈ extBinaryGolay24, ∃ i₀ : Fin 24,
        ∀ j : Fin 24, v j = (if c j = 0 then (1 : ℝ) else -1) * (if j = i₀ then -3 else 1)) := by
  classical
  rw [leechMinShell, Finset.mem_union, Finset.mem_union, mem_dTypeRoots_iff_abs (by norm_num),
    leechType2, mem_blockSignShell_iff, leechType3, Finset.mem_image]
  refine or_congr Iff.rfl (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
  · rintro ⟨B, hB, T, hTB, hevT, rfl⟩
    exact ⟨B, hB, T, hTB, hevT, fun k => rfl⟩
  · rintro ⟨B, hB, T, hTB, hevT, hv⟩
    exact ⟨B, hB, T, hTB, hevT, by ext k; simpa using hv k⟩
  · rintro ⟨⟨c, i₀⟩, hmem, rfl⟩
    refine ⟨c, mem_golayCodewords.mp (Finset.mem_product.mp hmem).left, i₀, fun j => ?_⟩
    simp [leechType3Vec, signVal_bitEquiv_zmod2]
  · rintro ⟨c, hcG, i₀, hv⟩
    refine ⟨(c, i₀), Finset.mem_product.mpr ⟨mem_golayCodewords.mpr hcG, Finset.mem_univ _⟩, ?_⟩
    ext j
    simpa [leechType3Vec, signVal_bitEquiv_zmod2] using (hv j).symm

private theorem abs_leechType3Vec_diag (c : Fin 24 → ZMod 2) (i₀ : Fin 24) :
    |(leechType3Vec c i₀) i₀| = 3 := by
  simp [leechType3Vec, abs_mul]

private theorem disjoint_dTypeRoots_leechType3 : Disjoint (dTypeRoots 24 4) leechType3 := by
  classical
  rw [Finset.disjoint_left]
  intro v hv hv₃
  rcases Finset.mem_image.mp hv₃ with ⟨⟨c, i₀⟩, _, rfl⟩
  have hdiag := abs_leechType3Vec_diag c i₀
  rcases mem_dTypeRoots_iff.mp hv with ⟨i, j, hij, b₁, b₂, heq⟩
  have hc := congr_arg (fun w : EuclideanSpace ℝ (Fin 24) => |w i₀|) heq
  rw [hdiag] at hc
  by_cases hi : i₀ = i
  · subst hi; simp [dTypeVec, hij.ne, abs_mul] at hc
  · by_cases hj : i₀ = j
    · subst hj; simp [dTypeVec, hij.ne', abs_mul] at hc
    · simp [dTypeVec, hi, hj] at hc

private theorem disjoint_leechType2_leechType3 : Disjoint leechType2 leechType3 := by
  classical
  rw [Finset.disjoint_left]
  intro v hv₂ hv₃
  rcases Finset.mem_image.mp hv₃ with ⟨⟨c, i₀⟩, _, rfl⟩
  have hdiag := abs_leechType3Vec_diag c i₀
  rcases mem_blockSignShell_apply hv₂ i₀ with h | h | h <;> rw [h] at hdiag <;> norm_num at hdiag

/-- Cardinality of `leechMinShell` is `196560`. -/
theorem leechMinShell_card : leechMinShell.card = 196560 := by
  classical
  unfold leechMinShell
  have h1 : Disjoint (dTypeRoots 24 4) (leechType2 ∪ leechType3) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_dTypeRoots_blockSignShell golayOctads (by norm_num) (by norm_num),
       disjoint_dTypeRoots_leechType3⟩
  rw [Finset.card_union_of_disjoint h1,
    Finset.card_union_of_disjoint disjoint_leechType2_leechType3,
    dTypeRoots_card (d := 24) (by norm_num), leechType2_card, leechType3_card]
  decide

/-- `leechMinShell` is nonempty. -/
theorem leechMinShell_nonempty : leechMinShell.Nonempty :=
  Finset.card_pos.mp (by rw [leechMinShell_card]; omega)

/-- Every vector in `leechMinShell` has Euclidean norm `√32`. -/
theorem mem_leechMinShell_norm {v : EuclideanSpace ℝ (Fin 24)} (hv : v ∈ leechMinShell) :
    ‖v‖ = Real.sqrt 32 := by
  classical
  unfold leechMinShell at hv
  rw [Finset.mem_union, Finset.mem_union, mem_dTypeRoots_iff] at hv
  rcases hv with ⟨i, j, hij, b₁, b₂, rfl⟩ | hv₂ | hv₃
  · rw [norm_dTypeVec hij.ne b₁ b₂, abs_of_nonneg (by norm_num),
      ← sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (by norm_num)) (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  · unfold leechType2 at hv₂
    rw [mem_blockSignShell_norm 8 (fun _ hB => card_mem_golayOctads hB) hv₂,
      abs_of_nonneg (by norm_num),
      ← sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (by norm_num)) (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  · unfold leechType3 at hv₃
    rcases Finset.mem_image.mp hv₃ with ⟨⟨c, i₀⟩, _, rfl⟩
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.real_norm_sq_eq,
      Real.sq_sqrt (by norm_num)]
    have hterm : ∀ j : Fin 24, (leechType3Vec c i₀) j ^ 2 = if j = i₀ then 9 else 1 := fun j => by
      simp only [leechType3Vec, mul_pow, ← sq_abs (signVal _), abs_signVal, one_pow, one_mul]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun j _ => hterm j,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), ite_eq_left rfl,
      Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_erase.mp hj).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num

/-- `leechMinShell` is antipodal (`v ∈ leechMinShell → -v ∈ leechMinShell`). -/
theorem leechMinShell_neg_mem {v : EuclideanSpace ℝ (Fin 24)} (hv : v ∈ leechMinShell) :
    -v ∈ leechMinShell := by
  classical
  unfold leechMinShell at hv ⊢
  rw [Finset.mem_union, Finset.mem_union] at hv ⊢
  rcases hv with hv₁ | hv₂ | hv₃
  · exact Or.inl (dTypeRoots_neg_mem hv₁)
  · unfold leechType2 at hv₂ ⊢
    exact Or.inr (Or.inl (blockSignShell_neg_mem (fun _ hB => ⟨4, card_mem_golayOctads hB⟩) hv₂))
  · unfold leechType3 at hv₃ ⊢
    rcases Finset.mem_image.mp hv₃ with ⟨⟨c, i₀⟩, hmem, rfl⟩
    have hcG := (Finset.mem_product.mp hmem).left
    refine Or.inr (Or.inr (Finset.mem_image.mpr ⟨(c + fun _ => 1, i₀),
      Finset.mem_product.mpr ⟨mem_golayCodewords.mpr (extBinaryGolay24.add_mem
        (mem_golayCodewords.mp hcG) allOnes_mem_extBinaryGolay24),
        Finset.mem_univ _⟩, ?_⟩))
    ext j
    simp only [leechType3Vec, PiLp.neg_apply, Pi.add_apply, signVal_bitEquiv_add,
      show signVal (bitEquiv (1 : ZMod 2)) = -1 from rfl]
    ring

private theorem sum_leechMinShell_eq (g : EuclideanSpace ℝ (Fin 24) → ℝ) :
    (∑ v ∈ leechMinShell, g v) = (∑ v ∈ dTypeRoots 24 4, g v) +
      (∑ v ∈ blockSignShell golayOctads 2, g v) + (∑ v ∈ leechType3, g v) := by
  classical
  unfold leechMinShell
  have h1 : Disjoint (dTypeRoots 24 4) (leechType2 ∪ leechType3) :=
    Finset.disjoint_union_right.mpr
      ⟨disjoint_dTypeRoots_blockSignShell golayOctads (by norm_num) (by norm_num),
       disjoint_dTypeRoots_leechType3⟩
  rw [Finset.sum_union h1, Finset.sum_union disjoint_leechType2_leechType3, add_assoc]
  rfl

private theorem sum_leechType3_tuple {m : ℕ} (f : Fin m → Fin 24)
    (hO_le : (Finset.univ.filter fun i : Fin 24 =>
      Odd (Finset.univ.filter fun t => f t = i).card).card ≤ 11) :
    (∑ v ∈ leechType3, ∏ t : Fin m, v (f t)) =
      let O := Finset.univ.filter fun i : Fin 24 => Odd (Finset.univ.filter fun t => f t = i).card
      if (∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card) ∨ O ∈ golayOctads then
        4096 * ∑ i₀ : Fin 24, (-3 : ℝ) ^ (Finset.univ.filter fun t => f t = i₀).card
      else 0 := by
  classical
  unfold leechType3
  rw [Finset.sum_image (fun ⟨c₁, i₁⟩ _ ⟨c₂, i₂⟩ _ h => by
    obtain ⟨hc, hi⟩ := leechType3Vec_inj h; subst hc hi; rfl), Finset.sum_product]
  have hterm : ∀ c : Fin 24 → ZMod 2, ∀ i₀ : Fin 24,
      (∏ t : Fin m, (leechType3Vec c i₀) (f t)) =
        (∏ j ∈ Finset.univ.filter fun i => Odd (Finset.univ.filter fun t => f t = i).card,
          signVal (bitEquiv (c j))) *
          (-3 : ℝ) ^ (Finset.univ.filter fun t => f t = i₀).card := fun c i₀ => by
    simp only [leechType3Vec, Finset.prod_mul_distrib]
    rw [Cslib.ForMathlib.Finset.prod_sign_comp_eq_prod_filter_odd f
      (fun i => signVal (bitEquiv (c i))) fun i => by rw [sq, signVal_mul_self]]
    congr 1
    simp only [Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, sum_golay_prod_signVal hO_le]
  set O := Finset.univ.filter fun i : Fin 24 => Odd (Finset.univ.filter fun t => f t = i).card
  have hOe : O = ∅ ↔ ∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card := by
    simp only [O, Finset.filter_eq_empty_iff, Finset.mem_univ, true_implies, Nat.not_odd_iff_even]
  by_cases hev : ∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card
  · simp [hev, hOe.mpr hev]
  · by_cases hO : O ∈ golayOctads
    · simp [hev, hO]
    · simp [hev, hO, mt hOe.mp hev]

private theorem sum_neg_three_pow_odd_octad {k : ℕ} (hk5 : k ≤ 5) {f : Fin (2 * k) → Fin 24}
    (hO : (Finset.univ.filter fun i : Fin 24 =>
      Odd (Finset.univ.filter fun t => f t = i).card) ∈ golayOctads) :
    (let O := Finset.univ.filter fun i : Fin 24 => Odd (Finset.univ.filter fun t => f t = i).card
    (if ∀ t, f t ∈ O then 128 * (2 : ℝ) ^ (2 * k) else 0) +
      4096 * ∑ i₀ : Fin 24, (-3 : ℝ) ^ (Finset.univ.filter fun t => f t = i₀).card) = 0 := by
  set O := Finset.univ.filter fun i : Fin 24 => Odd (Finset.univ.filter fun t => f t = i).card
  let cnt : Fin 24 → ℕ := fun i => (Finset.univ.filter fun t => f t = i).card
  let b : Fin 24 → ℕ := fun i => cnt i / 2
  have hO8 : O.card = 8 := card_mem_golayOctads hO
  have hcnt_rel : ∀ i : Fin 24, cnt i = 2 * b i + (if i ∈ O then 1 else 0) := fun i => by
    by_cases hiO : i ∈ O
    · have : cnt i % 2 = 1 := Nat.odd_iff.mp (Finset.mem_filter.mp hiO).2
      simp only [ite_eq_left hiO, b]
      omega
    · have : cnt i % 2 ≠ 1 := fun h =>
        hiO (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.odd_iff.mpr h⟩)
      simp only [ite_eq_right hiO, b]
      omega
  have hsum_b : ∑ i : Fin 24, b i = k - 4 ∧ 4 ≤ k := by
    have hsum_all : ∑ i : Fin 24, cnt i = 2 * k := by
      simpa only [cnt, Finset.card_univ, Fintype.card_fin] using (Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin (2 * k)))) (f := f) fun _ _ => Finset.mem_univ _).symm
    have hsplit : ∑ i : Fin 24, cnt i = 2 * (∑ i : Fin 24, b i) + O.card := by
      simp_rw [hcnt_rel, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
        Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one]
    omega
  dsimp only
  rcases hsum_b with ⟨hb_sum, hk4⟩
  have hb_le1 : ∀ i, b i ≤ 1 := fun i =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega)
  have hsum_lin : (∑ i : Fin 24, (-3 : ℝ) ^ cnt i) =
      (-8 : ℝ) + ∑ i : Fin 24, (if i ∈ O then (-24 : ℝ) else 8) * (b i : ℝ) := by
    have hterm : ∀ i : Fin 24, (-3 : ℝ) ^ cnt i = (if i ∈ O then (-3 : ℝ) else 1) +
        (if i ∈ O then (-24 : ℝ) else 8) * (b i : ℝ) := fun i => by
      have hb1 := hb_le1 i
      rw [hcnt_rel i]
      by_cases hiO : i ∈ O <;> interval_cases b i <;> simp [hiO] <;> norm_num
    have hconst : (∑ i : Fin 24, if i ∈ O then (-3 : ℝ) else 1) = -8 := by
      simp [Finset.sum_ite, Finset.filter_not,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), hO8]
      norm_num
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, hconst]
  by_cases hsub : ∀ t, f t ∈ O
  · have hb_notO : ∀ i ∉ O, b i = 0 := fun i hiO => by
      simp [b, cnt, Finset.filter_eq_empty_iff.mpr fun t _ (h : f t = i) => hiO (h ▸ hsub t)]
    rw [ite_eq_left hsub, hsum_lin,
      Finset.sum_congr rfl (g := fun i => (-24 : ℝ) * (b i : ℝ)) (fun i _ => by
        by_cases hiO : i ∈ O <;> [simp [hiO]; simp [hiO, hb_notO i hiO]]),
      ← Finset.mul_sum, ← Nat.cast_sum, hb_sum]
    rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl <;> norm_num
  · obtain ⟨t₀, ht₀⟩ := not_forall.mp hsub
    have hbf : b (f t₀) = 1 := by
      have hpos : 0 < cnt (f t₀) :=
        Finset.card_pos.mpr ⟨t₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hb1 := hb_le1 (f t₀)
      have hc0 : cnt (f t₀) = 2 * b (f t₀) := by simpa [ht₀] using hcnt_rel (f t₀)
      omega
    have hbj : ∀ i, i ≠ f t₀ → b i = 0 := fun i hi => by
      rw [← Finset.add_sum_erase Finset.univ b (Finset.mem_univ (f t₀)), hbf] at hb_sum
      exact Finset.sum_eq_zero_iff.mp (by omega) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
    rw [ite_eq_right hsub, zero_add, hsum_lin, Finset.sum_eq_single (f t₀)
        (fun i _ hi => by simp [hbj i hi]) fun h => absurd (Finset.mem_univ _) h]
    simp [ht₀, hbf]

private theorem sum_neg_three_pow_even {k : ℕ} {f : Fin (2 * k) → Fin 24}
    (hev : ∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card) :
    let S := Finset.univ.filter fun i : Fin 24 => 0 < (Finset.univ.filter fun t => f t = i).card
    (∑ i₀ : Fin 24, (-3 : ℝ) ^ (Finset.univ.filter fun t => f t = i₀).card) =
      (24 - (S.card : ℝ)) +
        ∑ i ∈ S, (9 : ℝ) ^ ((Finset.univ.filter fun t => f t = i).card / 2) := by
  intro S
  have hterm : ∀ i : Fin 24, (-3 : ℝ) ^ (Finset.univ.filter fun t => f t = i).card =
      (9 : ℝ) ^ ((Finset.univ.filter fun t => f t = i).card / 2) := fun i => by
    obtain ⟨a, ha⟩ := hev i
    rw [show (Finset.univ.filter fun t => f t = i).card = 2 * a by omega,
      Nat.mul_div_cancel_left _ (by norm_num), pow_mul]
    norm_num
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.sum_sdiff (Finset.subset_univ S)]
  have hout : ∑ i ∈ Finset.univ \ S,
      (9 : ℝ) ^ ((Finset.univ.filter fun t => f t = i).card / 2) = 24 - (S.card : ℝ) := by
    have h0 : ∀ i ∈ Finset.univ \ S,
        (9 : ℝ) ^ ((Finset.univ.filter fun t => f t = i).card / 2) = 1 := fun i hi => by
      have hni := (Finset.mem_sdiff.mp hi).right
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hni
      rw [hni, Nat.zero_div, pow_zero]
    rw [Finset.sum_congr rfl h0, Finset.sum_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), nsmul_eq_mul, mul_one,
      Nat.cast_sub (Finset.card_le_card (Finset.subset_univ S)), Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hout]

private theorem sum_nine_pow_of_sum_eq_card_add_one {S : Finset (Fin 24)} (a : Fin 24 → ℕ)
    (hpos : ∀ i ∈ S, 1 ≤ a i) (hsum : ∑ i ∈ S, a i = S.card + 1) :
    (∑ i ∈ S, (9 : ℝ) ^ a i) = 81 + 9 * ((S.card : ℝ) - 1) := by
  obtain ⟨j, hj, hj2, hrest⟩ :=
    Cslib.ForMathlib.Finset.exists_eq_two_of_sum_eq_card_add_one hpos hsum
  rw [← Finset.add_sum_erase S (fun i => (9 : ℝ) ^ a i) hj, hj2,
    Finset.sum_congr rfl fun i hi => by rw [hrest i hi, pow_one], Finset.sum_const,
    Finset.card_erase_of_mem hj, nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩),
    Nat.cast_one]
  norm_num; ring

private theorem leech_even_card_two {k : ℕ} (hk45 : k = 4 ∨ k = 5) {S : Finset (Fin 24)}
    (hSc : S.card = 2) {a : Fin 24 → ℕ} (hpos : ∀ i ∈ S, 1 ≤ a i) (hsum : ∑ i ∈ S, a i = k) :
    (4 * (4 : ℝ) ^ (2 * k) + 128 * (2 : ℝ) ^ (2 * k) * 77 +
        4096 * ((24 - 2 : ℝ) + ∑ i ∈ S, (9 : ℝ) ^ a i)) =
      (393216 : ℝ) * ∏ i ∈ S, ((Nat.doubleFactorial (2 * a i - 1) : ℕ) : ℝ) := by
  obtain ⟨i₁, i₂, hne, rfl⟩ := Finset.card_eq_two.mp hSc
  have h1 := hpos i₁ (Finset.mem_insert_self _ _)
  have h2 := hpos i₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [Finset.sum_pair hne] at hsum
  rw [Finset.sum_pair hne, Finset.prod_pair hne]
  rcases hk45 with rfl | rfl
  · have h1_le : a i₁ ≤ 3 := by omega
    interval_cases ha : a i₁ <;>
      (rw [show a i₂ = 4 - a i₁ by omega, ha]; norm_num [Nat.doubleFactorial])
  · have h1_le : a i₁ ≤ 4 := by omega
    interval_cases ha : a i₁ <;>
      (rw [show a i₂ = 5 - a i₁ by omega, ha]; norm_num [Nat.doubleFactorial])

private theorem leech_even_card_three_k5 {S : Finset (Fin 24)} (hSc : S.card = 3)
    {a : Fin 24 → ℕ} (hpos : ∀ i ∈ S, 1 ≤ a i) (hsum : ∑ i ∈ S, a i = 5) :
    (128 * (2 : ℝ) ^ 10 * 21 + 4096 * ((24 - 3 : ℝ) + ∑ i ∈ S, (9 : ℝ) ^ a i)) =
      (393216 : ℝ) * ∏ i ∈ S, ((Nat.doubleFactorial (2 * a i - 1) : ℕ) : ℝ) := by
  obtain ⟨i₁, i₂, i₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hSc
  have h1 := hpos i₁ (Finset.mem_insert_self _ _)
  have h2 := hpos i₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have h3 := hpos i₃ (by simp)
  have hnot1 : i₁ ∉ ({i₂, i₃} : Finset (Fin 24)) := by simp [h12, h13]
  rw [Finset.sum_insert hnot1, Finset.sum_pair h23] at hsum
  rw [Finset.sum_insert hnot1, Finset.sum_pair h23, Finset.prod_insert hnot1, Finset.prod_pair h23]
  have ha1_le : a i₁ ≤ 3 := by omega
  have ha2_le : a i₂ ≤ 3 := by omega
  interval_cases ha1 : a i₁ <;> interval_cases ha2 : a i₂ <;> (try omega) <;>
    (rw [show a i₃ = 5 - a i₁ - a i₂ by omega, ha1, ha2]; norm_num [Nat.doubleFactorial])

private theorem sum_leechMinShell_even_tuple {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (f : Fin (2 * k) → Fin 24)
    (hev : ∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card) :
    (∑ v ∈ leechMinShell, ∏ t : Fin (2 * k), v (f t)) =
      (if k = 1 then (262080 : ℝ) else if k = 2 then 322560 else if k = 3 then 368640 else 393216) *
        ∏ i : Fin 24,
          ((Nat.doubleFactorial (2 * ((Finset.univ.filter fun t => f t = i).card / 2) - 1) :
            ℕ) : ℝ) := by
  rw [sum_leechMinShell_eq, sum_dTypeRoots_tuple hk1 4 f,
    sum_blockSignShell_tuple (by norm_num : 0 < 8) golayOctads 2 (by norm_num)
      (fun _ hB => card_mem_golayOctads hB) f,
    sum_leechType3_tuple f
      (((Cslib.ForMathlib.Finset.odd_coordMult_card_le f).trans_eq (Fintype.card_fin _)).trans
        (by omega)),
    sum_neg_three_pow_even hev, ite_eq_left hev, ite_eq_left hev, ite_eq_left (Or.inl hev)]
  rcases sum_coordMult_half_of_even hev with ⟨hsum, hpos, hbounds, hprod⟩
  rcases hbounds hk1 with ⟨hS1, hSk⟩
  dsimp only
  rw [hprod, card_golayOctads_superset_eval _ (hSk.trans hk5)]
  set S := Finset.univ.filter fun i : Fin 24 => 0 < (Finset.univ.filter fun t => f t = i).card
  set a : Fin 24 → ℕ := fun i => (Finset.univ.filter fun t => f t = i).card / 2
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  by_cases hSc1 : S.card = 1
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hSc1
    have ha_eq : (Finset.univ.filter fun t => f t = i₀).card / 2 = k := by
      simpa only [a, hi₀, Finset.sum_singleton] using hsum
    rw [hSc1, hi₀, Finset.sum_singleton, Finset.prod_singleton, ha_eq]
    rcases hk_cases with hk | hk | hk | hk | hk <;>
      simp only [hk] <;> norm_num [Nat.doubleFactorial]
  · by_cases hSk_eq : S.card = k
    · have hsum' : ∑ _i ∈ S, (1 : ℕ) = ∑ i ∈ S, a i := by simp [hsum, hSk_eq]
      have hall := (Finset.sum_eq_sum_iff_of_le hpos).mp hsum'
      have h9 : ∑ i ∈ S, (9 : ℝ) ^ ((Finset.univ.filter fun t => f t = i).card / 2) =
          9 * (S.card : ℝ) := by
        rw [Finset.sum_congr rfl fun i hi => by rw [← hall i hi, pow_one], Finset.sum_const,
          nsmul_eq_mul]
        ring
      rw [h9, hSk_eq, prod_doubleFactorial_eq_one_of_sum_eq_card a hpos (hsum.trans hSk_eq.symm)]
      rcases hk_cases with hk | hk | hk | hk | hk <;> simp only [hk] <;> norm_num
    · by_cases hSk1 : S.card + 1 = k
      · rw [prod_doubleFactorial_eq_three_of_sum_eq_card_add_one a hpos
            (hsum.trans (by rw [hSk1])),
          sum_nine_pow_of_sum_eq_card_add_one a hpos (hsum.trans (by rw [hSk1])),
          show S.card = k - 1 by omega]
        rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with hk | hk | hk | hk <;>
          simp only [hk] <;> norm_num
      · rcases (by omega : S.card = 2 ∨ S.card = 3) with hSc2 | hSc3
        · have hk45 : k = 4 ∨ k = 5 := by omega
          rw [hSc2]; have hle := leech_even_card_two hk45 hSc2 hpos hsum
          rcases hk45 with rfl | rfl <;> (norm_num at hle ⊢; linarith)
        · have hk5' : k = 5 := by omega
          subst hk5'; rw [hSc3]; have hle := leech_even_card_three_k5 hSc3 hpos hsum
          norm_num at hle ⊢; linarith

private theorem sum_leechMinShell_tuple {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5)
    (f : Fin (2 * k) → Fin 24) :
    (∑ v ∈ leechMinShell, ∏ t : Fin (2 * k), v (f t)) =
      (if k = 1 then (262080 : ℝ) else if k = 2 then 322560 else if k = 3 then 368640 else 393216) *
        (if ∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card
          then ∏ i : Fin 24,
            ((Nat.doubleFactorial (2 * ((Finset.univ.filter fun t => f t = i).card / 2) - 1) :
              ℕ) : ℝ)
          else 0) := by
  by_cases hev : ∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card
  · rw [ite_eq_left hev]
    exact sum_leechMinShell_even_tuple hk1 hk5 f hev
  · rw [ite_eq_right hev, mul_zero, sum_leechMinShell_eq, sum_dTypeRoots_tuple hk1 4 f,
      sum_blockSignShell_tuple (by norm_num : 0 < 8) golayOctads 2 (by norm_num)
        (fun _ hB => card_mem_golayOctads hB) f,
      sum_leechType3_tuple f
      (((Cslib.ForMathlib.Finset.odd_coordMult_card_le f).trans_eq (Fintype.card_fin _)).trans
        (by omega)),
      ite_eq_right hev, ite_eq_right hev, zero_add]
    set O := Finset.univ.filter fun i : Fin 24 => Odd (Finset.univ.filter fun t => f t = i).card
    by_cases hO : O ∈ golayOctads
    · rw [ite_eq_left (Or.inr hO), if_congr (and_iff_right hO) rfl rfl,
        show (2 : ℝ) ^ (8 - 1) = 128 by norm_num]
      exact sum_neg_three_pow_odd_octad hk5 hO
    · have hnot1 : ¬ (O ∈ golayOctads ∧ ∀ t, f t ∈ O) := fun h => hO h.left
      have hnot2 : ¬ ((∀ i : Fin 24, Even (Finset.univ.filter fun t => f t = i).card) ∨
          O ∈ golayOctads) := not_or.mpr ⟨hev, hO⟩
      rw [ite_eq_right hnot1, ite_eq_right hnot2, add_zero]

/-- Intermediate finite-configuration step (a step toward the spherical `11`-design property of
`Λ_{24}`, after [Venkov2001] and [DelsarteGoethalsSeidel1977]; `IsZLattice`, `ZLattice.minimum`,
all-shell results, and registration are tracked in #17876, and not the cited result): the explicit
`196560`-vector norm-`√32` configuration `leechMinShell` in `ℝ^24` is a spherical `11`-design. -/
theorem isSphericalDesign_leechMinShell : IsSphericalDesign leechMinShell 11 :=
  isSphericalDesign_of_even_tuple_factor leechMinShell leechMinShell_nonempty (Real.sqrt 32)
    (Real.sqrt_pos.mpr (by norm_num)) (fun _ hv => mem_leechMinShell_norm hv)
    (fun _ hv => leechMinShell_neg_mem hv)
    (fun k =>
      if k = 1 then 262080 else if k = 2 then 322560 else if k = 3 then 368640 else 393216)
    fun _ hk1 hk5 f => sum_leechMinShell_tuple hk1 hk5 f

/-- The explicit `196560`-vector configuration `leechMinShell` fails to form a spherical
`12`-design (exact degree-`12` counterexample at `e_0`). -/
theorem not_isSphericalDesign_leechMinShell_twelve : ¬ IsSphericalDesign leechMinShell 12 := by
  classical
  intro h12
  let u : EuclideanSpace ℝ (Fin 24) := EuclideanSpace.single 0 (1 : ℝ)
  have hmom := (isSphericalDesign_iff_zonalMoments h12.1 (Real.sqrt_pos.mpr (by norm_num))
    (fun _ hv => mem_leechMinShell_norm hv)).1 h12 12 (le_refl 12) u
  let f₀ : Fin (2 * 6) → Fin 24 := fun _ => 0
  have hev : ∀ i : Fin 24, Even (Finset.univ.filter fun t => f₀ t = i).card := fun i => by
    by_cases hi : i = 0
    · subst hi; simp only [f₀, Finset.filter_true, Finset.card_univ, Fintype.card_fin]; decide
    · simp [f₀, hi, eq_comm]
  have hS : (Finset.univ.filter fun i : Fin 24 =>
      0 < (Finset.univ.filter fun t => f₀ t = i).card) = {0} := by
    ext i; by_cases hi : i = 0 <;> simp [f₀, hi, eq_comm]
  have hO0 : (Finset.univ.filter fun i : Fin 24 =>
      Odd (Finset.univ.filter fun t => f₀ t = i).card).card ≤ 11 := by
    rw [Finset.filter_eq_empty_iff.mpr fun i _ => Nat.not_odd_iff_even.mpr (hev i),
      Finset.card_empty]
    omega
  have hlhs_val : (∑ v ∈ leechMinShell, inner ℝ u v ^ 12) = 3853025280 := by
    have hin : ∀ v : EuclideanSpace ℝ (Fin 24),
        inner ℝ u v ^ 12 = ∏ t : Fin (2 * 6), v (f₀ t) :=
      fun v => by simp [u, f₀, EuclideanSpace.inner_single_left]
    simp_rw [hin]
    rw [sum_leechMinShell_eq, sum_dTypeRoots_tuple (d := 24) (k := 6) (by norm_num) 4 f₀,
      sum_blockSignShell_tuple (by norm_num : 0 < 8) golayOctads 2 (by norm_num)
        (fun _ hB => card_mem_golayOctads hB) f₀,
      sum_leechType3_tuple f₀ hO0, sum_neg_three_pow_even hev,
      ite_eq_left hev, ite_eq_left hev, ite_eq_left (Or.inl hev)]
    dsimp only
    rw [hS, Finset.card_singleton, Finset.sum_singleton,
      card_golayOctads_superset_eval _ (by norm_num),
      show (Finset.univ.filter fun t => f₀ t = 0).card / 2 = 6 by simp [f₀]]
    norm_num
  have hu12 : ‖u‖ ^ 12 = 1 := by simp [u, PiLp.norm_single]
  rw [hlhs_val, leechMinShell_card, hu12, mul_one] at hmom
  simp only [sphericalZonalCoeff, show Even 12 by decide, ↓reduceIte, Finset.prod_range_succ,
    Finset.prod_range_zero, show (Real.sqrt 32) ^ 12 = (Real.sqrt 32 ^ 2) ^ 6 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)] at hmom
  linarith

end LeechLattice

section Witnesses

private example :
    (∑ v ∈ leechMinShell, (v 0 + v 1) ^ 10) = 11890851840 := by
  let u : EuclideanSpace ℝ (Fin 24) := dTypeVec (0 : Fin 24) 1 (signVal false * 1)
    (signVal false * 1)
  have h01 : (0 : Fin 24) ≠ 1 := by decide
  have hmom := (isSphericalDesign_iff_zonalMoments leechMinShell_nonempty
    (Real.sqrt_pos.mpr (by norm_num)) (fun _ hv => mem_leechMinShell_norm hv)).1
    isSphericalDesign_leechMinShell 10 (by norm_num) u
  have hinner : ∀ v : EuclideanSpace ℝ (Fin 24), v 0 + v 1 = inner ℝ u v := fun v => by
    dsimp only [u]
    rw [real_inner_comm, inner_dTypeVec v 0 1]
    simp [signVal]
  have hu10 : ‖u‖ ^ 10 = 32 := by
    have hu : ‖u‖ = Real.sqrt 2 := (norm_dTypeVec h01 false false).trans (by simp)
    rw [show ‖u‖ ^ 10 = (‖u‖ ^ 2) ^ 5 by ring, hu, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Finset.sum_congr rfl fun v _ => by rw [hinner v], hmom, leechMinShell_card, hu10]
  simp only [sphericalZonalCoeff, show Even 10 by decide, ↓reduceIte, Finset.prod_range_succ,
    Finset.prod_range_zero, show Real.sqrt 32 ^ 10 = (Real.sqrt 32 ^ 2) ^ 5 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 32)]
  norm_num

end Witnesses

end Cslib.ForMathlib.ZLattice
