/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.ZModTwo.EquivFin
public import CslibFrontier.Foundations.Geometry.Euclidean.SphericalDesign
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.Finset.FiberParity
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Geometry.Euclidean.TupleShellAveraging
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spherical `7`-design configuration of `4320` vectors for `BW_{16}`

This module constructs the explicit `4320`-vector configuration `bw16MinShell` on the sphere of
radius `√8` in `ℝ^16` (corresponding to the minimal vectors of `√2 · BW_{16}` via Construction B on
the Reed–Muller code `RM(1, 4)`) and proves as an intermediate step (a step toward the spherical
`7`-design property of `BW_{16}`, after [DelsarteGoethalsSeidel1977], [Venkov2001]; not yet
connected to an `IsZLattice` or `ZLattice.minimum` construction for `BW_{16}`, not covering other
norm shells or extremality/tightness, and not the full cited lattice endpoint — tracked in #17876)
that `bw16MinShell` is a spherical `7`-design and fails to form a spherical `8`-design.

## Main definitions

* `Cslib.ForMathlib.ZLattice.bw16MinShell`: explicit `4320`-vector norm-`√8` configuration in
  `ℝ^16` corresponding to the minimal vectors of `√2 · BW_{16}` (interface lemmas:
  `Cslib.ForMathlib.ZLattice.mem_bw16MinShell_iff`,
  `Cslib.ForMathlib.ZLattice.bw16MinShell_nonempty`).

## Main results

* `Cslib.ForMathlib.ZLattice.bw16MinShell_card`,
  `Cslib.ForMathlib.ZLattice.mem_bw16MinShell_norm`,
  `Cslib.ForMathlib.ZLattice.bw16MinShell_neg_mem`: cardinality `4320`, norm `√8`, and antipodality
  of `bw16MinShell`.
* `Cslib.ForMathlib.ZLattice.isSphericalDesign_bw16MinShell`: `bw16MinShell` is a spherical
  `7`-design (intermediate finite-configuration step toward `BW_{16}`).
* `Cslib.ForMathlib.ZLattice.not_isSphericalDesign_bw16MinShell_eight`: `bw16MinShell` fails to
  form a spherical `8`-design.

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

open Cslib.BitString Cslib.ForMathlib.SphericalDesign
open scoped BigOperators

section BW16

private noncomputable def vec4 (u : Fin 16) : Fin 4 → ZMod 2 :=
  (zmodEquivFin 4).symm u

private theorem vec4_inj : Function.Injective vec4 :=
  (zmodEquivFin 4).symm.injective

private noncomputable def hyperplaneBlock (p : (Fin 4 → ZMod 2) × ZMod 2) : Finset (Fin 16) :=
  Finset.univ.filter fun u => dotProduct p.fst (vec4 u) = p.snd

private theorem mem_hyperplaneBlock {p : (Fin 4 → ZMod 2) × ZMod 2} {u : Fin 16} :
    u ∈ hyperplaneBlock p ↔ dotProduct p.fst (vec4 u) = p.snd := by
  simp [hyperplaneBlock]

private noncomputable def bw16Blocks : Finset (Finset (Fin 16)) :=
  (Finset.univ.filter fun p : (Fin 4 → ZMod 2) × ZMod 2 => p.fst ≠ 0).image hyperplaneBlock

private theorem hyperplaneBlock_injOn :
    Set.InjOn hyperplaneBlock
      ((Finset.univ.filter fun p : (Fin 4 → ZMod 2) × ZMod 2 => p.fst ≠ 0) :
        Set ((Fin 4 → ZMod 2) × ZMod 2)) := by
  rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
  have ha₁ : a₁ ≠ 0 := (Finset.mem_filter.mp hp₁).right
  have hiff : ∀ x : Fin 4 → ZMod 2, dotProduct a₁ x = b₁ ↔ dotProduct a₂ x = b₂ := fun x => by
    have hmem := Finset.ext_iff.mp heq (zmodEquivFin 4 x)
    simpa only [mem_hyperplaneBlock, vec4, Equiv.symm_apply_apply] using hmem
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, a₁ i₀ ≠ 0 := by
    by_contra h; push Not at h; exact ha₁ (funext h)
  let x₀ : Fin 4 → ZMod 2 := if b₁ = 0 then 0 else Pi.single i₀ 1
  have hx₀1 : dotProduct a₁ x₀ = b₁ := by
    rcases ZMod.eq_zero_or_one b₁ with rfl | rfl
    · simp only [x₀, ↓reduceIte, dotProduct_zero]
    · simp only [x₀, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, dotProduct_single, mul_one,
        ZMod.eq_one_of_ne_zero hi₀]
  have hx₀2 : dotProduct a₂ x₀ = b₂ := (hiff x₀).mp hx₀1
  have hb_cancel : ∀ b x : ZMod 2, b + x = b ↔ x = 0 := by decide
  have ha_eq : a₁ = a₂ := funext fun k => by
    have htest := hiff (x₀ + Pi.single k 1)
    simp only [dotProduct_add, dotProduct_single, mul_one, hx₀1, hx₀2] at htest
    have hz : a₁ k = 0 ↔ a₂ k = 0 := by
      simpa only [hb_cancel] using htest
    rcases ZMod.eq_zero_or_one (a₁ k) with h1 | h1 <;>
      rcases ZMod.eq_zero_or_one (a₂ k) with h2 | h2 <;>
      simp [h1, h2] at hz ⊢
  subst ha_eq
  have hb_eq : b₁ = b₂ := hx₀1.symm.trans hx₀2
  subst hb_eq; rfl

private theorem bw16Blocks_card : bw16Blocks.card = 30 := by
  rw [bw16Blocks, Finset.card_image_of_injOn hyperplaneBlock_injOn]
  have hprod : (Finset.univ.filter fun p : (Fin 4 → ZMod 2) × ZMod 2 => p.fst ≠ 0) =
      (Finset.univ.erase (0 : Fin 4 → ZMod 2)) ×ˢ (Finset.univ : Finset (ZMod 2)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_erase,
      ne_eq, and_true]
  rw [hprod, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

private theorem card_mem_bw16Blocks {B : Finset (Fin 16)} (hB : B ∈ bw16Blocks) : B.card = 8 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases Finset.mem_image.mp hB with ⟨⟨a, b⟩, hp, rfl⟩
  have ha : a ≠ 0 := (Finset.mem_filter.mp hp).right
  have hbij : (hyperplaneBlock (a, b)).card =
      (Finset.univ.filter fun x : Fin 4 → ZMod 2 => dotProduct x a = b).card := by
    refine Finset.card_bij (fun u _ => vec4 u)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [dotProduct_comm]; exact mem_hyperplaneBlock.mp hu⟩)
      (fun _ _ _ _ h => vec4_inj h)
      fun x hx => ⟨zmodEquivFin 4 x, mem_hyperplaneBlock.mpr (by
        rw [vec4, Equiv.symm_apply_apply, dotProduct_comm]
        exact (Finset.mem_filter.mp hx).right),
        by simp [vec4]⟩
  rw [hbij, Finset.card_filter_dotProduct_eq ha b, ZMod.card, Fintype.card_fin]
  norm_num

private theorem card_two_dotProduct_eq_four {d₁ d₂ : Fin 4 → ZMod 2} (h1 : d₁ ≠ 0) (h2 : d₂ ≠ 0)
    (h12 : d₁ ≠ d₂) :
    (Finset.univ.filter fun a : Fin 4 → ZMod 2 =>
      dotProduct a d₁ = 0 ∧ dotProduct a d₂ = 0).card = 4 := by
  let e : (Fin 4 → ZMod 2) ≃ (Fin 4 → Bool) := Equiv.piCongrRight fun _ => bitEquiv.toEquiv
  have hdot : ∀ x y : Fin 4 → ZMod 2, dotProduct x y = 0 ↔ dotProduct (e x) (e y) = false :=
    fun x y => by
      have hmap : bitEquiv (dotProduct x y) = dotProduct (e x) (e y) := by
        simp only [dotProduct, e, Equiv.piCongrRight_apply, RingEquiv.toEquiv_eq_coe,
          map_sum, map_mul]
        rfl
      rw [← hmap]
      exact ⟨fun h => by rw [h]; rfl, fun h => bitEquiv.injective h⟩
  have hcard : (Finset.univ.filter fun a : Fin 4 → ZMod 2 =>
      dotProduct a d₁ = 0 ∧ dotProduct a d₂ = 0).card =
      (Finset.univ.filter fun x : Fin 4 → Bool =>
        dotProduct x (e d₁) = false ∧ dotProduct x (e d₂) = false).card :=
    Finset.card_bij (fun a _ => e a)
      (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp ha).right
        exact ⟨(hdot a d₁).mp h.1, (hdot a d₂).mp h.2⟩⟩)
      (fun _ _ _ _ h => e.injective h)
      fun x hx => ⟨e.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h := (Finset.mem_filter.mp hx).right
        exact ⟨(hdot _ d₁).mpr (by simpa using h.1), (hdot _ d₂).mpr (by simpa using h.2)⟩⟩,
        e.apply_symm_apply x⟩
  have hene : ∀ w : Fin 4 → ZMod 2, w ≠ 0 → e w ≠ 0 := fun w hw h => hw (e.injective (by
    simpa [show (0 : Fin 4 → Bool) = e 0 from funext fun _ => rfl] using h))
  have hmul := card_dotProduct_eq_false_and_eq_false (hene d₁ h1) (hene d₂ h2)
    fun h => h12 (e.injective h)
  rw [hcard]
  exact (by omega : (Finset.univ.filter fun x : Fin 4 → Bool =>
    dotProduct x (e d₁) = false ∧ dotProduct x (e d₂) = false).card = 4)

private theorem bw16Blocks_filter_card {S : Finset (Fin 16)} {u₀ : Fin 16} (hu₀ : u₀ ∈ S) :
    ((Finset.univ.filter fun a : Fin 4 → ZMod 2 =>
        ∀ u ∈ S, dotProduct a (vec4 u₀ + vec4 u) = 0).erase 0).card =
      (bw16Blocks.filter fun B => S ⊆ B).card := by
  refine Finset.card_bij (fun a _ => hyperplaneBlock (a, dotProduct a (vec4 u₀))) ?_ ?_ ?_
  · intro a ha
    rcases Finset.mem_erase.mp ha with ⟨ha0, haf⟩
    have ha_orth := (Finset.mem_filter.mp haf).right
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a, dotProduct a (vec4 u₀)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha0⟩, rfl⟩, fun u hu => ?_⟩
    refine mem_hyperplaneBlock.mpr ?_
    have hsum := ha_orth u hu
    rw [dotProduct_add] at hsum
    have hadd := congr_arg (dotProduct a (vec4 u₀) + ·) hsum
    simpa [← add_assoc, CharTwo.add_self_eq_zero] using hadd
  · intro a₁ ha₁ a₂ ha₂ heq
    exact congr_arg Prod.fst (hyperplaneBlock_injOn
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp ha₁).left⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp ha₂).left⟩) heq)
  · intro B hB
    rcases Finset.mem_filter.mp hB with ⟨hBB, hsub⟩
    rcases Finset.mem_image.mp hBB with ⟨⟨a, b⟩, hp, rfl⟩
    have hb0 : dotProduct a (vec4 u₀) = b := mem_hyperplaneBlock.mp (hsub hu₀)
    refine ⟨a, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).right,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩⟩, by rw [hb0]⟩
    have hbu : dotProduct a (vec4 u) = b := mem_hyperplaneBlock.mp (hsub hu)
    rw [dotProduct_add, hb0, hbu, CharTwo.add_self_eq_zero]

private theorem bw16Blocks_superset_card {S : Finset (Fin 16)} (h1 : 1 ≤ S.card) (h3 : S.card ≤ 3) :
    (bw16Blocks.filter fun B => S ⊆ B).card =
      if S.card = 1 then 15 else if S.card = 2 then 7 else 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsum_ne : ∀ {u v : Fin 16}, u ≠ v → vec4 u + vec4 v ≠ 0 :=
    fun {u v} huv h => huv (vec4_inj (funext fun i => by
      have hi := congrFun h i
      have hadd := congr_arg (vec4 u i + ·) hi
      simpa [← add_assoc, CharTwo.add_self_eq_zero] using hadd.symm))
  interval_cases hSc : S.card
  · obtain ⟨u₀, rfl⟩ := Finset.card_eq_one.mp hSc
    rw [← bw16Blocks_filter_card (Finset.mem_singleton_self u₀)]
    have heq : (Finset.univ.filter fun a : Fin 4 → ZMod 2 =>
        ∀ u ∈ ({u₀} : Finset (Fin 16)), dotProduct a (vec4 u₀ + vec4 u) = 0) = Finset.univ := by
      ext a
      simp [CharTwo.add_self_eq_zero]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      ZMod.card, Fintype.card_fin]
    norm_num
  · obtain ⟨u₀, u₁, h01, rfl⟩ := Finset.card_eq_two.mp hSc
    rw [← bw16Blocks_filter_card (Finset.mem_insert_self u₀ {u₁})]
    have heq : (Finset.univ.filter fun a : Fin 4 → ZMod 2 =>
        ∀ u ∈ ({u₀, u₁} : Finset (Fin 16)), dotProduct a (vec4 u₀ + vec4 u) = 0) =
        Finset.univ.filter fun a => dotProduct a (vec4 u₀ + vec4 u₁) = 0 := by
      ext a
      simp [CharTwo.add_self_eq_zero]
    have h0 : (0 : Fin 4 → ZMod 2) ∈
        Finset.univ.filter fun a : Fin 4 → ZMod 2 => dotProduct a (vec4 u₀ + vec4 u₁) = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_dotProduct _⟩
    rw [heq, Finset.card_erase_of_mem h0, Finset.card_filter_dotProduct_eq (hsum_ne h01) 0,
      ZMod.card, Fintype.card_fin]
    norm_num
  · obtain ⟨u₀, u₁, u₂, h01, h02, h12, rfl⟩ := Finset.card_eq_three.mp hSc
    rw [← bw16Blocks_filter_card (Finset.mem_insert_self u₀ {u₁, u₂})]
    have heq : (Finset.univ.filter fun a : Fin 4 → ZMod 2 =>
        ∀ u ∈ ({u₀, u₁, u₂} : Finset (Fin 16)), dotProduct a (vec4 u₀ + vec4 u) = 0) =
        Finset.univ.filter fun a =>
          dotProduct a (vec4 u₀ + vec4 u₁) = 0 ∧ dotProduct a (vec4 u₀ + vec4 u₂) = 0 := by
      ext a
      simp [CharTwo.add_self_eq_zero]
    have h0 : (0 : Fin 4 → ZMod 2) ∈ Finset.univ.filter fun a : Fin 4 → ZMod 2 =>
        dotProduct a (vec4 u₀ + vec4 u₁) = 0 ∧ dotProduct a (vec4 u₀ + vec4 u₂) = 0 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, zero_dotProduct _, zero_dotProduct _⟩
    have hd12 : vec4 u₀ + vec4 u₁ ≠ vec4 u₀ + vec4 u₂ := fun h => h12 (vec4_inj (add_left_cancel h))
    rw [heq, Finset.card_erase_of_mem h0,
      card_two_dotProduct_eq_four (hsum_ne h01) (hsum_ne h02) hd12]
    norm_num

private noncomputable def bw16Type2 : Finset (EuclideanSpace ℝ (Fin 16)) :=
  blockSignShell bw16Blocks 1

private theorem bw16Type2_card : bw16Type2.card = 3840 := by
  rw [bw16Type2, blockSignShell_card (by norm_num) one_ne_zero fun _ hB => card_mem_bw16Blocks hB,
    bw16Blocks_card]
  norm_num

/-- Explicit `4320`-vector norm-`√8` configuration in `ℝ^16` corresponding to the minimal vectors
of `√2 · BW_{16}` (`±2 e_i ± 2 e_j` plus even-parity `±1` vectors on `𝔽₂⁴` hyperplanes; connection
to `IsZLattice`/`ZLattice.minimum` is tracked separately in #17876). -/
noncomputable def bw16MinShell : Finset (EuclideanSpace ℝ (Fin 16)) :=
  open Classical in dTypeRoots 16 2 ∪ bw16Type2

/-- Membership characterization for `bw16MinShell`. -/
theorem mem_bw16MinShell_iff {v : EuclideanSpace ℝ (Fin 16)} :
    v ∈ bw16MinShell ↔
      (∃ i j : Fin 16, i ≠ j ∧ |v i| = 2 ∧ |v j| = 2 ∧ ∀ k, k ≠ i → k ≠ j → v k = 0) ∨
      (∃ (a : Fin 4 → ZMod 2) (b : ZMod 2) (T : Finset (Fin 16)),
        a ≠ 0 ∧ Even T.card ∧ (∀ k ∈ T, a ⬝ᵥ (zmodEquivFin 4).symm k = b) ∧
        ∀ k : Fin 16, v k =
          if a ⬝ᵥ (zmodEquivFin 4).symm k = b then (if k ∈ T then -1 else 1) else 0) := by
  classical
  rw [bw16MinShell, Finset.mem_union, mem_dTypeRoots_iff_abs (by norm_num), bw16Type2,
    mem_blockSignShell_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨B, hB, T, hTB, hevT, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨⟨a, b⟩, hp, rfl⟩
    exact ⟨a, b, T, (Finset.mem_filter.mp hp).right, hevT,
      fun k hk => mem_hyperplaneBlock.mp (hTB hk),
      fun k => by simp [mem_hyperplaneBlock, vec4]⟩
  · rintro ⟨a, b, T, ha, hevT, hTB, hv⟩
    refine ⟨hyperplaneBlock (a, b),
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩,
      T, fun k hk => mem_hyperplaneBlock.mpr (hTB k hk), hevT, ?_⟩
    ext k
    simpa [mem_hyperplaneBlock, vec4] using hv k

private theorem disjoint_dTypeRoots_bw16Type2 : Disjoint (dTypeRoots 16 2) bw16Type2 := by
  unfold bw16Type2
  exact disjoint_dTypeRoots_blockSignShell bw16Blocks (by norm_num) (by norm_num)

/-- Cardinality of `bw16MinShell` is `4320`. -/
theorem bw16MinShell_card : bw16MinShell.card = 4320 := by
  classical
  unfold bw16MinShell
  rw [Finset.card_union_of_disjoint disjoint_dTypeRoots_bw16Type2,
    dTypeRoots_card (d := 16) (by norm_num), bw16Type2_card]
  decide

/-- `bw16MinShell` is nonempty. -/
theorem bw16MinShell_nonempty : bw16MinShell.Nonempty :=
  Finset.card_pos.mp (by rw [bw16MinShell_card]; omega)

/-- Every vector in `bw16MinShell` has Euclidean norm `√8`. -/
theorem mem_bw16MinShell_norm {v : EuclideanSpace ℝ (Fin 16)} (hv : v ∈ bw16MinShell) :
    ‖v‖ = Real.sqrt 8 := by
  classical
  unfold bw16MinShell at hv
  rw [Finset.mem_union, mem_dTypeRoots_iff] at hv
  rcases hv with ⟨i, j, hij, b₁, b₂, rfl⟩ | hv2
  · rw [norm_dTypeVec hij.ne b₁ b₂, abs_of_nonneg (by norm_num),
      ← sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (by norm_num)) (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  · unfold bw16Type2 at hv2
    rw [mem_blockSignShell_norm 8 (fun _ hB => card_mem_bw16Blocks hB) hv2, abs_one, mul_one]
    norm_num

/-- `bw16MinShell` is antipodal (`v ∈ bw16MinShell → -v ∈ bw16MinShell`). -/
theorem bw16MinShell_neg_mem {v : EuclideanSpace ℝ (Fin 16)} (hv : v ∈ bw16MinShell) :
    -v ∈ bw16MinShell := by
  classical
  unfold bw16MinShell at hv ⊢
  rw [Finset.mem_union] at hv ⊢
  rcases hv with hv1 | hv2
  · exact Or.inl (dTypeRoots_neg_mem hv1)
  · unfold bw16Type2 at hv2 ⊢
    exact Or.inr (blockSignShell_neg_mem (fun _ hB => ⟨4, card_mem_bw16Blocks hB⟩) hv2)

private theorem sum_bw16MinShell_tuple {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3)
    (f : Fin (2 * k) → Fin 16) :
    (∑ v ∈ bw16MinShell, ∏ t : Fin (2 * k), v (f t)) =
      (if k = 1 then (2160 : ℝ) else if k = 2 then 960 else 384) *
        (if ∀ i : Fin 16, Even (Finset.univ.filter fun t => f t = i).card
          then ∏ i : Fin 16,
            ((Nat.doubleFactorial (2 * ((Finset.univ.filter fun t => f t = i).card / 2) - 1) :
              ℕ) : ℝ)
          else 0) := by
  classical
  unfold bw16MinShell bw16Type2
  rw [Finset.sum_union (disjoint_dTypeRoots_blockSignShell bw16Blocks (by norm_num) (by norm_num)),
    sum_dTypeRoots_tuple hk1 2 f,
    sum_blockSignShell_tuple (by norm_num : 0 < 8) bw16Blocks 1 one_ne_zero
      (fun _ hB => card_mem_bw16Blocks hB) f]
  by_cases hev : ∀ i : Fin 16, Even (Finset.univ.filter fun t => f t = i).card
  · rw [ite_eq_left hev, ite_eq_left hev, ite_eq_left hev]
    rcases sum_coordMult_half_of_even hev with ⟨hsum, hpos, hbounds, hprod⟩
    rcases hbounds hk1 with ⟨hS1, hSk⟩
    dsimp only
    rw [hprod, bw16Blocks_superset_card hS1 (hSk.trans hk3)]
    set S := Finset.univ.filter fun i : Fin 16 =>
      0 < (Finset.univ.filter fun t => f t = i).card
    set a : Fin 16 → ℕ := fun i => (Finset.univ.filter fun t => f t = i).card / 2
    rcases eq_or_ne k 1 with rfl | hk1'
    · have hSc : S.card = 1 := by omega
      have ha1 := prod_doubleFactorial_eq_one_of_sum_eq_card a hpos (hsum.trans hSc.symm)
      rw [hSc, ha1]; norm_num
    · rcases eq_or_ne k 2 with rfl | hk2'
      · interval_cases hSc : S.card
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hSc
          have ha2 : (Finset.univ.filter fun t => f t = i₀).card / 2 = 2 := by
            simpa only [a, hi₀, Finset.sum_singleton] using hsum
          rw [hi₀, Finset.prod_singleton, ha2]; norm_num [Nat.doubleFactorial]
        · rw [prod_doubleFactorial_eq_one_of_sum_eq_card a hpos (hsum.trans hSc.symm)]; norm_num
      · have hk3' : k = 3 := by omega
        subst hk3'
        interval_cases hSc : S.card
        · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hSc
          have ha3 : (Finset.univ.filter fun t => f t = i₀).card / 2 = 3 := by
            simpa only [a, hi₀, Finset.sum_singleton] using hsum
          rw [hi₀, Finset.prod_singleton, ha3]; norm_num [Nat.doubleFactorial]
        · rw [prod_doubleFactorial_eq_three_of_sum_eq_card_add_one a hpos
            (hsum.trans (by rw [hSc]))]
          norm_num
        · rw [prod_doubleFactorial_eq_one_of_sum_eq_card a hpos (hsum.trans hSc.symm)]; norm_num
  · rw [ite_eq_right hev, ite_eq_right hev, ite_eq_right hev, mul_zero, zero_add]
    exact ite_eq_right fun ⟨hO, _⟩ => by
      have hcard8 := card_mem_bw16Blocks hO
      have hle := (Cslib.ForMathlib.Finset.odd_coordMult_card_le f).trans_eq (Fintype.card_fin _)
      omega

/-- Intermediate finite-configuration step (a step toward the spherical `7`-design property of
`BW_{16}`, after [Venkov2001] and [DelsarteGoethalsSeidel1977]; `IsZLattice`, `ZLattice.minimum`,
all-shell results, and registration are tracked in #17876, and not the cited result): the explicit
`4320`-vector norm-`√8` configuration `bw16MinShell` in `ℝ^16` is a spherical `7`-design. -/
theorem isSphericalDesign_bw16MinShell : IsSphericalDesign bw16MinShell 7 :=
  isSphericalDesign_of_even_tuple_factor bw16MinShell bw16MinShell_nonempty (Real.sqrt 8)
    (Real.sqrt_pos.mpr (by norm_num)) (fun _ hv => mem_bw16MinShell_norm hv)
    (fun _ hv => bw16MinShell_neg_mem hv)
    (fun k => if k = 1 then 2160 else if k = 2 then 960 else 384)
    fun _ hk1 hk3 f => sum_bw16MinShell_tuple hk1 hk3 f

/-- The explicit `4320`-vector configuration `bw16MinShell` fails to form a spherical `8`-design
(exact degree-`8` counterexample at `e_0`). -/
theorem not_isSphericalDesign_bw16MinShell_eight : ¬ IsSphericalDesign bw16MinShell 8 := by
  classical
  intro h8
  let u : EuclideanSpace ℝ (Fin 16) := EuclideanSpace.single 0 (1 : ℝ)
  have hmom := (isSphericalDesign_iff_zonalMoments h8.1 (Real.sqrt_pos.mpr (by norm_num))
    (fun _ hv => mem_bw16MinShell_norm hv)).1 h8 8 (le_refl 8) u
  have hev : ∀ i : Fin 16, Even (Finset.univ.filter fun _t : Fin 8 => (0 : Fin 16) = i).card :=
    fun i => by
      by_cases hi : i = 0
      · subst hi; simp only [Finset.filter_true, Finset.card_univ, Fintype.card_fin]; decide
      · simp [hi, eq_comm]
  have hS : (Finset.univ.filter fun i : Fin 16 =>
      0 < (Finset.univ.filter fun _t : Fin 8 => (0 : Fin 16) = i).card) = {0} := by
    ext i; by_cases hi : i = 0 <;> simp [hi, eq_comm]
  have hlhs_val : (∑ v ∈ bw16MinShell, inner ℝ u v ^ 8) = 17280 := by
    have hin : ∀ v : EuclideanSpace ℝ (Fin 16), inner ℝ u v ^ 8 = ∏ _t : Fin 8, v (0 : Fin 16) :=
      fun v => by simp [u, EuclideanSpace.inner_single_left]
    simp_rw [hin]
    unfold bw16MinShell bw16Type2
    rw [Finset.sum_union
        (disjoint_dTypeRoots_blockSignShell bw16Blocks (by norm_num) (by norm_num)),
      sum_dTypeRoots_tuple (d := 16) (k := 4) (by norm_num) 2 _,
      sum_blockSignShell_tuple (by norm_num : 0 < 8) bw16Blocks 1 one_ne_zero
        (fun _ hB => card_mem_bw16Blocks hB) _,
      ite_eq_left hev, ite_eq_left hev]
    dsimp only
    rw [hS, Finset.card_singleton, bw16Blocks_superset_card (by norm_num) (by norm_num)]
    norm_num
  have hu8 : ‖u‖ ^ 8 = 1 := by simp [u, PiLp.norm_single]
  rw [hlhs_val, bw16MinShell_card, hu8, mul_one] at hmom
  simp only [sphericalZonalCoeff, show Even 8 by decide, ↓reduceIte, Finset.prod_range_succ,
    Finset.prod_range_zero, show (Real.sqrt 8) ^ 8 = (Real.sqrt 8 ^ 2) ^ 4 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)] at hmom
  linarith

end BW16

section Witnesses

private example :
    (∑ v ∈ bw16MinShell, (v 0 + v 1) ^ 6) = 46080 := by
  let u : EuclideanSpace ℝ (Fin 16) := dTypeVec (0 : Fin 16) 1 (signVal false * 1)
    (signVal false * 1)
  have h01 : (0 : Fin 16) ≠ 1 := by decide
  have hmom := (isSphericalDesign_iff_zonalMoments bw16MinShell_nonempty
    (Real.sqrt_pos.mpr (by norm_num)) (fun _ hv => mem_bw16MinShell_norm hv)).1
    isSphericalDesign_bw16MinShell 6 (by norm_num) u
  have hinner : ∀ v : EuclideanSpace ℝ (Fin 16), v 0 + v 1 = inner ℝ u v := fun v => by
    dsimp only [u]
    rw [real_inner_comm, inner_dTypeVec v 0 1]
    simp [signVal]
  have hu6 : ‖u‖ ^ 6 = 8 := by
    have hu : ‖u‖ = Real.sqrt 2 := (norm_dTypeVec h01 false false).trans (by simp)
    rw [show ‖u‖ ^ 6 = (‖u‖ ^ 2) ^ 3 by ring, hu, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Finset.sum_congr rfl fun v _ => by rw [hinner v], hmom, bw16MinShell_card, hu6]
  simp only [sphericalZonalCoeff, show Even 6 by decide, ↓reduceIte, Finset.prod_range_succ,
    Finset.prod_range_zero, show Real.sqrt 8 ^ 6 = (Real.sqrt 8 ^ 2) ^ 3 by ring,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  norm_num

end Witnesses

end Cslib.ForMathlib.ZLattice
