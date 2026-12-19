/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.GroupTheory.SylowWielandtGroupCohomologyAndSchreierExtensions.CohomologyH1
public import CslibFrontier.Foundations.GroupTheory.SylowWielandtGroupCohomologyAndSchreierExtensions.SchreierExtensions
public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Explicit Cyclic `H^2(ZMod n, A)` and Schur's `D_8`/`Q_8` Central `2`-Cocycles

Zero-`Real`, zero-`Complex`, zero-`CategoryTheory`, and zero-`noncomputable` formalization of:

1. Explicit cyclic second cohomology `H^2(ZMod n, A) ≃ A^G / N(A)` (`cyclicStdCocycle`,
   `exists_isCohomologous2_cyclicStdCocycle`, `isCoboundary2_cyclicStdCocycle_iff`).
2. I. Schur's (1904) non-split, mutually non-cohomologous central `2`-cocycles on
   `V_4 = Multiplicative (ZMod 2 × ZMod 2)` over `ZMod 2` (`schurCocycleD8`, `schurCocycleQ8`),
   with computable group isomorphisms to `DihedralGroup 4` and `QuaternionGroup 2`.

## Main definitions

* `Cslib.GroupTheory.SylowAndGroupCohomology.cyclicStdCocycle`, `schurCocycleD8`,
  `schurCocycleQ8`, `schurExtD8MulEquiv`, `schurExtQ8MulEquiv`

## Main results

* `Cslib.GroupTheory.SylowAndGroupCohomology.exists_isCohomologous2_cyclicStdCocycle`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.isCoboundary2_cyclicStdCocycle_iff`
* `Cslib.GroupTheory.SylowAndGroupCohomology.not_isCoboundary2_schurCocycleD8`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.not_isCoboundary2_schurCocycleQ8`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.not_isCohomologous2_schurCocycleD8_schurCocycleQ8`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.not_nonempty_mulEquiv_schurExtD8_schurExtQ8`

## References

* I. Schur, *Über die Darstellung der endlichen Gruppen durch gebrochene lineare Substitutionen*,
  J. Reine Angew. Math. 127 (1904), 20–50 (locator not verified offline).
* S. Eilenberg and S. Mac Lane, *Cohomology theory in abstract groups I*, Ann. of Math. 48 (1947),
  51–78 (locator not verified offline).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SylowAndGroupCohomology

open scoped BigOperators

private abbrev zNat {n : ℕ} (k : ℕ) : Multiplicative (ZMod n) :=
  Multiplicative.ofAdd (k : ZMod n)

private abbrev zOne {n : ℕ} : Multiplicative (ZMod n) :=
  Multiplicative.ofAdd (1 : ZMod n)

private lemma zmod_val_add_eq {n : ℕ} [NeZero n] (x y : ZMod n) :
    (x + y).val = if x.val + y.val < n then x.val + y.val else x.val + y.val - n := by
  have hx := ZMod.val_lt x
  have hy := ZMod.val_lt y
  rw [ZMod.val_add]
  split_ifs with hlt
  · exact Nat.mod_eq_of_lt hlt
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private lemma zmod_val_add_one {n : ℕ} [NeZero n] (x : ZMod n) :
    (x + 1).val = if x.val + 1 < n then x.val + 1 else 0 := by
  have hx := ZMod.val_lt x
  by_cases hn1 : n = 1
  · subst hn1
    have h1 := ZMod.val_lt (x + 1)
    simp [show x.val = 0 by omega, show (x + 1).val = 0 by omega]
  · rw [zmod_val_add_eq, ZMod.val_one'' (by omega)]
    split_ifs <;> omega

private lemma zNat_mul_zOne {n : ℕ} (k : ℕ) : zNat k * zOne = zNat (n := n) (k + 1) := by
  simp only [zNat, zOne, ← ofAdd_add, Nat.cast_add, Nat.cast_one]

private lemma zOne_mul_zNat {n : ℕ} (k : ℕ) : zOne * zNat k = zNat (n := n) (k + 1) := by
  simp only [zNat, zOne, ← ofAdd_add, Nat.cast_add, Nat.cast_one, add_comm]

/-- Standard cyclic `2`-cocycle associated to an invariant `a ∈ A^G` for
`G = Multiplicative (ZMod n)`. -/
@[expose] def cyclicStdCocycle {n : ℕ} {A : Type*} [AddCommGroup A] [NeZero n]
    (ρ : Multiplicative (ZMod n) →* AddMonoid.End A) (a : A) (ha : a ∈ gmodInvariants ρ) :
    TwoCocycle ρ where
  toFun g h := if (Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val < n then 0 else a
  map_one_left g := by simp [ZMod.val_lt]
  map_one_right g := by simp [ZMod.val_lt]
  cocycle_eq g h k := by
    set x := Multiplicative.toAdd g
    set y := Multiplicative.toAdd h
    set z := Multiplicative.toAdd k
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    have hz := ZMod.val_lt z
    change ρ g (if y.val + z.val < n then 0 else a) +
        (if x.val + (y + z).val < n then 0 else a) =
      (if (x + y).val + z.val < n then 0 else a) + (if x.val + y.val < n then 0 else a)
    rw [zmod_val_add_eq x y, zmod_val_add_eq y z]
    have hga : ρ g a = a := ha g
    split_ifs <;> first | omega | simp [hga]

section CyclicH2Theorems

variable {n : ℕ} [NeZero n] {A : Type*} [AddCommGroup A]

private lemma cyclicNormSum_mem_invariants (ρ : Multiplicative (ZMod n) →* AddMonoid.End A)
    (f : TwoCocycle ρ) :
    (∑ k ∈ Finset.range n, f.toFun (zNat k) zOne) ∈ gmodInvariants ρ := by
  set af : A := ∑ k ∈ Finset.range n, f.toFun (zNat k) zOne
  have hact1 : ρ zOne af = af := by
    dsimp only [af]
    rw [map_sum]
    have hterm : ∀ k : ℕ, ρ zOne (f.toFun (zNat k) zOne) =
        f.toFun (zNat (k + 1)) zOne + (f.toFun zOne (zNat k) - f.toFun zOne (zNat (k + 1))) :=
      fun k => by
        have hc := f.cocycle_eq zOne (zNat k) zOne
        rw [zOne_mul_zNat, zNat_mul_zOne] at hc
        rw [eq_sub_of_add_eq hc]
        abel
    have htel :
        (∑ k ∈ Finset.range n, (f.toFun zOne (zNat k) - f.toFun zOne (zNat (k + 1)))) = 0 := by
      rw [Finset.sum_range_sub' (fun k => f.toFun zOne (zNat k)) n]
      simp [zNat]
    have hshift : (∑ k ∈ Finset.range n, f.toFun (zNat (k + 1)) zOne) = af := by
      have h1 := Finset.sum_range_succ' (fun k => f.toFun (zNat k) zOne) n
      have h2 := Finset.sum_range_succ (fun k => f.toFun (zNat k) zOne) n
      simp only [zNat, Nat.cast_zero] at h1
      simp only [zNat, ZMod.natCast_self] at h2
      exact add_right_cancel (h1.symm.trans h2)
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib, htel, add_zero, hshift]
  intro g
  have hnat : ∀ k : ℕ, ρ (zNat k) af = af := fun k => by
    induction k with
    | zero => simp [zNat]
    | succ k ih =>
      rw [← zOne_mul_zNat, map_mul, AddMonoid.End.coe_mul, Function.comp_apply, ih, hact1]
  simpa only [zNat, ZMod.natCast_zmod_val, ofAdd_toAdd] using hnat (Multiplicative.toAdd g).val

private lemma cyclicCocycle_eq_std_of_apply_one (ρ : Multiplicative (ZMod n) →* AddMonoid.End A)
    (gCoc : TwoCocycle ρ) (a : A) (ha : a ∈ gmodInvariants ρ)
    (h1 : ∀ x : ZMod n, gCoc.toFun (Multiplicative.ofAdd x) zOne = if x.val + 1 < n then 0 else a) :
    gCoc = cyclicStdCocycle ρ a ha := by
  have hby_val : ∀ (m : ℕ), m < n → ∀ (x : ZMod n),
      gCoc.toFun (Multiplicative.ofAdd x) (zNat m) = if x.val + m < n then 0 else a := by
    intro m
    induction m with
    | zero =>
      intro _ x
      have hx := ZMod.val_lt x
      rw [zNat, Nat.cast_zero, ofAdd_zero, gCoc.map_one_right, add_zero]
      simp only [hx, ↓reduceIte]
    | succ k ih =>
      intro hk1 x
      have hk : k < n := by omega
      have hx := ZMod.val_lt x
      have hc := gCoc.cocycle_eq (Multiplicative.ofAdd x) (zNat k) zOne
      rw [zNat_mul_zOne, zNat, ← ofAdd_add] at hc
      have hk_val : ((k : ZMod n)).val = k := ZMod.val_natCast_of_lt hk
      have hgk1 : gCoc.toFun (zNat k) zOne = 0 := by
        rw [zNat, h1, hk_val]
        simp only [hk1, ↓reduceIte]
      rw [hgk1, map_zero, zero_add] at hc
      rw [hc, h1 (x + (k : ZMod n)), ih hk x, zmod_val_add_eq, hk_val]
      split_ifs <;> first | omega | simp
  refine TwoCocycle.ext (funext fun g => funext fun h => ?_)
  simpa only [zNat, ZMod.natCast_zmod_val, ofAdd_toAdd, cyclicStdCocycle] using
    hby_val (Multiplicative.toAdd h).val (ZMod.val_lt _) (Multiplicative.toAdd g)

/-- Every `2`-cocycle on `Multiplicative (ZMod n)` is cohomologous to the standard cyclic cocycle
of its norm sum `∑ k < n, f(k, 1) ∈ A^G`. -/
theorem exists_isCohomologous2_cyclicStdCocycle (ρ : Multiplicative (ZMod n) →* AddMonoid.End A)
    (f : TwoCocycle ρ) :
    ∃ ha : (∑ k ∈ Finset.range n,
        f.toFun (Multiplicative.ofAdd (k : ZMod n)) (Multiplicative.ofAdd 1)) ∈ gmodInvariants ρ,
      IsCohomologous2 ρ f (cyclicStdCocycle ρ _ ha) := by
  have ha := cyclicNormSum_mem_invariants ρ f
  set af : A := ∑ k ∈ Finset.range n, f.toFun (zNat k) zOne
  refine ⟨ha, ?_⟩
  let c : Multiplicative (ZMod n) → A := fun g =>
    ∑ j ∈ Finset.range (Multiplicative.toAdd g).val, f.toFun (zNat j) zOne
  have hc1 : c 1 = 0 := by simp [c]
  have hc_at_1 : c zOne = 0 := by
    change ∑ j ∈ Finset.range (1 : ZMod n).val, _ = 0
    by_cases hn1 : n = 1
    · subst hn1
      rw [(ZMod.val_eq_zero (1 : ZMod 1)).mpr (Subsingleton.elim _ _), Finset.range_zero,
        Finset.sum_empty]
    · rw [ZMod.val_one'' (by omega), Finset.sum_range_one, zNat, Nat.cast_zero, ofAdd_zero,
        f.map_one_left]
  let gCoc : TwoCocycle ρ := f + coboundary2 ρ c hc1
  have hgCoc_one : ∀ x : ZMod n,
      gCoc.toFun (Multiplicative.ofAdd x) zOne = if x.val + 1 < n then 0 else af := fun x => by
    have hx_lt := ZMod.val_lt x
    change f.toFun (Multiplicative.ofAdd x) zOne +
      (ρ (Multiplicative.ofAdd x) (c zOne) -
        (∑ j ∈ Finset.range (Multiplicative.toAdd (Multiplicative.ofAdd x * zOne)).val,
          f.toFun (zNat j) zOne) + ∑ j ∈ Finset.range x.val, f.toFun (zNat j) zOne) = _
    rw [hc_at_1, map_zero, zero_sub, zOne, ← ofAdd_add, toAdd_ofAdd, zmod_val_add_one x]
    split_ifs with hlt
    · rw [Finset.sum_range_succ, zNat, ZMod.natCast_zmod_val]
      abel
    · rw [Finset.range_zero, Finset.sum_empty, neg_zero, zero_add, add_comm]
      conv_rhs =>
        dsimp only [af]
        rw [congrArg Finset.range (show n = x.val + 1 by omega), Finset.sum_range_succ]
      rw [zNat, ZMod.natCast_zmod_val]
  have hgCoc_eq := cyclicCocycle_eq_std_of_apply_one ρ gCoc af ha hgCoc_one
  refine ⟨fun g => -c g, by simp [hc1], ?_⟩
  rw [show f - cyclicStdCocycle ρ af ha = -coboundary2 ρ c hc1 by
    rw [← hgCoc_eq]
    dsimp only [gCoc]
    abel]
  ext g h
  change -(ρ g (c h) - c (g * h) + c g) = ρ g (-c h) - (-c (g * h)) + (-c g)
  rw [map_neg]
  abel

private lemma cyclicStdCocycle_sum_one (hn1 : n ≠ 1)
    (ρ : Multiplicative (ZMod n) →* AddMonoid.End A) (a : A) (ha : a ∈ gmodInvariants ρ) :
    (∑ k ∈ Finset.range n, (cyclicStdCocycle ρ a ha).toFun (zNat k) zOne) = a := by
  have hn_pos := NeZero.pos n
  have hv1 : (1 : ZMod n).val = 1 := ZMod.val_one'' (by omega)
  rw [Finset.sum_eq_single (n - 1)]
  · change (if (((n - 1 : ℕ) : ZMod n)).val + (1 : ZMod n).val < n then 0 else a) = a
    rw [ZMod.val_natCast_of_lt (by omega), hv1]
    simp only [show ¬ (n - 1) + 1 < n by omega, ↓reduceIte]
  · intro k hk hne
    have hkl := Finset.mem_range.mp hk
    change (if ((k : ZMod n)).val + (1 : ZMod n).val < n then 0 else a) = 0
    rw [ZMod.val_natCast_of_lt (by omega), hv1]
    simp only [show k + 1 < n by omega, ↓reduceIte]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Kernel of the cyclic `H^2` map: `cyclicStdCocycle ρ a ha` is a coboundary iff `a` lies in the
image of the norm operator `b ↦ ∑ k < n, ρ(k)(b)`. -/
theorem isCoboundary2_cyclicStdCocycle_iff (ρ : Multiplicative (ZMod n) →* AddMonoid.End A)
    (a : A) (ha : a ∈ gmodInvariants ρ) :
    IsCoboundary2 ρ (cyclicStdCocycle ρ a ha) ↔
      ∃ b : A, a = ∑ k ∈ Finset.range n, ρ (Multiplicative.ofAdd (k : ZMod n)) b := by
  constructor
  · rintro ⟨c, _, hEq⟩
    by_cases hn1 : n = 1
    · subst hn1
      exact ⟨a, by simp⟩
    · refine ⟨c zOne, ?_⟩
      have hterm : ∀ k ∈ Finset.range n, (cyclicStdCocycle ρ a ha).toFun (zNat k) zOne =
          ρ (zNat k) (c zOne) + (c (zNat k) - c (zNat (k + 1))) := fun k _ => by
        have h := congrArg (fun f : TwoCocycle ρ => f.toFun (zNat k) zOne) hEq
        change _ = ρ (zNat k) (c zOne) - c (zNat k * zOne) + c (zNat k) at h
        rw [zNat_mul_zOne] at h
        rw [h]
        abel
      have htel : (∑ k ∈ Finset.range n, (c (zNat k) - c (zNat (k + 1)))) = 0 := by
        rw [Finset.sum_range_sub' (fun k => c (zNat k)) n]
        simp [zNat]
      rw [← cyclicStdCocycle_sum_one hn1 ρ a ha, Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
        htel, add_zero]
  · rintro ⟨b, rfl⟩
    let c : Multiplicative (ZMod n) → A := fun g =>
      ∑ j ∈ Finset.range (Multiplicative.toAdd g).val, ρ (zNat j) b
    refine ⟨c, by simp [c], TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
    set x := Multiplicative.toAdd g
    set y := Multiplicative.toAdd h
    have hx := ZMod.val_lt x
    have hy := ZMod.val_lt y
    change (if x.val + y.val < n then 0 else ∑ k ∈ Finset.range n, ρ (zNat k) b) =
      ρ g (∑ j ∈ Finset.range y.val, ρ (zNat j) b) -
        (∑ j ∈ Finset.range (x + y).val, ρ (zNat j) b) +
        (∑ j ∈ Finset.range x.val, ρ (zNat j) b)
    have hshift : ∀ j : ℕ, ρ g (ρ (zNat j) b) = ρ (zNat (x.val + j)) b := fun j => by
      rw [← Function.comp_apply (f := ρ g), ← AddMonoid.End.coe_mul, ← map_mul,
        show g * zNat j = zNat (x.val + j) by simp [zNat, x]]
    have hcat : (∑ j ∈ Finset.range x.val, ρ (zNat j) b) +
        (∑ j ∈ Finset.range y.val, ρ (zNat (x.val + j)) b) =
        ∑ k ∈ Finset.range (x.val + y.val), ρ (zNat k) b :=
      (Finset.sum_range_add (fun k => ρ (zNat k) b) x.val y.val).symm
    rw [map_sum, Finset.sum_congr rfl (fun j _ => hshift j), zmod_val_add_eq x y]
    split_ifs with hlt
    · rw [← add_sub_right_comm, add_comm (∑ j ∈ Finset.range y.val, _), hcat, sub_self]
    · have hcat2 : (∑ k ∈ Finset.range (x.val + y.val), ρ (zNat k) b) =
          (∑ k ∈ Finset.range n, ρ (zNat k) b) +
          (∑ j ∈ Finset.range (x.val + y.val - n), ρ (zNat j) b) := by
        conv_lhs => rw [show x.val + y.val = n + (x.val + y.val - n) by omega, Finset.sum_range_add]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by simp [zNat]
      rw [← add_sub_right_comm, add_comm (∑ j ∈ Finset.range y.val, _), hcat, hcat2,
        add_sub_cancel_right]

end CyclicH2Theorems

/-- I. Schur's central `2`-cocycle on `V_4 = Multiplicative (ZMod 2 × ZMod 2)` over `ZMod 2`
realizing `DihedralGroup 4` (`D_8`). -/
@[expose] def schurCocycleD8 :
    TwoCocycle (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) where
  toFun u v := (Multiplicative.toAdd u).snd * (Multiplicative.toAdd v).fst
  map_one_left _ := zero_mul _
  map_one_right _ := mul_zero _
  cocycle_eq u v w := by
    simp only [MonoidHom.one_apply, AddMonoid.End.coe_one, id_eq, toAdd_mul, Prod.fst_add,
      Prod.snd_add]
    ring

/-- I. Schur's central `2`-cocycle on `V_4 = Multiplicative (ZMod 2 × ZMod 2)` over `ZMod 2`
realizing `QuaternionGroup 2` (`Q_8`). -/
@[expose] def schurCocycleQ8 :
    TwoCocycle (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) where
  toFun u v :=
    (Multiplicative.toAdd u).fst * (Multiplicative.toAdd v).fst +
    (Multiplicative.toAdd u).fst * (Multiplicative.toAdd v).snd +
    (Multiplicative.toAdd u).snd * (Multiplicative.toAdd v).snd
  map_one_left _ := by simp
  map_one_right _ := by simp
  cocycle_eq u v w := by
    simp only [MonoidHom.one_apply, AddMonoid.End.coe_one, id_eq, toAdd_mul, Prod.fst_add,
      Prod.snd_add]
    ring

private lemma not_isCoboundary2_of_asym_v4
    (f : TwoCocycle (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)))
    (hasym : f.toFun (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0)) ≠
      f.toFun (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))) :
    ¬ IsCoboundary2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) f := by
  rintro ⟨c, hc, hEq⟩
  have h1 := congrArg (fun g : TwoCocycle _ =>
    g.toFun (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0))) hEq
  have h2 := congrArg (fun g : TwoCocycle _ =>
    g.toFun (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1))) hEq
  have hcomm : Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) * Multiplicative.ofAdd (1, 0) =
      Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1) := by decide
  apply hasym
  rw [h1, h2]
  simp only [coboundary2, MonoidHom.one_apply, AddMonoid.End.coe_one, id_eq, hcomm]
  abel

/-- Schur's `D_8` central `2`-cocycle is not a coboundary (the extension is non-split). -/
theorem not_isCoboundary2_schurCocycleD8 :
    ¬ IsCoboundary2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
        schurCocycleD8 :=
  not_isCoboundary2_of_asym_v4 schurCocycleD8 (by decide)

/-- Schur's `Q_8` central `2`-cocycle is not a coboundary (the extension is non-split). -/
theorem not_isCoboundary2_schurCocycleQ8 :
    ¬ IsCoboundary2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
        schurCocycleQ8 :=
  not_isCoboundary2_of_asym_v4 schurCocycleQ8 (by decide)

/-- Schur's `D_8` and `Q_8` central `2`-cocycles represent distinct classes in
`H^2(V_4, ZMod 2)`. -/
theorem not_isCohomologous2_schurCocycleD8_schurCocycleQ8 :
    ¬ IsCohomologous2 (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
      schurCocycleD8 schurCocycleQ8 := by
  rintro ⟨c, hc, hEq⟩
  let u : Multiplicative (ZMod 2 × ZMod 2) := Multiplicative.ofAdd (1, 0)
  have h1 := congrArg (fun f : TwoCocycle _ => f.toFun u u) hEq
  have huu : u * u = 1 := by decide
  change schurCocycleD8.toFun u u - schurCocycleQ8.toFun u u = c u - c (u * u) + c u at h1
  rw [huu, hc, sub_zero] at h1
  generalize c u = x at h1
  revert h1
  fin_cases x <;> decide

/-- Computable group isomorphism `SchreierExt 1 schurCocycleD8 ≃* DihedralGroup 4`. -/
@[expose] def schurExtD8MulEquiv :
    SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) schurCocycleD8 ≃*
      DihedralGroup 4 where
  toFun x :=
    match x.coeff, (Multiplicative.toAdd x.base).fst, (Multiplicative.toAdd x.base).snd with
    | 0, 0, 0 => DihedralGroup.r 0
    | 0, 1, 1 => DihedralGroup.r 1
    | 1, 0, 0 => DihedralGroup.r 2
    | 1, 1, 1 => DihedralGroup.r 3
    | 0, 1, 0 => DihedralGroup.sr 0
    | 0, 0, 1 => DihedralGroup.sr 1
    | 1, 1, 0 => DihedralGroup.sr 2
    | 1, 0, 1 => DihedralGroup.sr 3
  invFun
    | DihedralGroup.r 0 => ⟨0, Multiplicative.ofAdd (0, 0)⟩
    | DihedralGroup.r 1 => ⟨0, Multiplicative.ofAdd (1, 1)⟩
    | DihedralGroup.r 2 => ⟨1, Multiplicative.ofAdd (0, 0)⟩
    | DihedralGroup.r 3 => ⟨1, Multiplicative.ofAdd (1, 1)⟩
    | DihedralGroup.sr 0 => ⟨0, Multiplicative.ofAdd (1, 0)⟩
    | DihedralGroup.sr 1 => ⟨0, Multiplicative.ofAdd (0, 1)⟩
    | DihedralGroup.sr 2 => ⟨1, Multiplicative.ofAdd (1, 0)⟩
    | DihedralGroup.sr 3 => ⟨1, Multiplicative.ofAdd (0, 1)⟩
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- Computable group isomorphism `SchreierExt 1 schurCocycleQ8 ≃* QuaternionGroup 2`. -/
@[expose] def schurExtQ8MulEquiv :
    SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) schurCocycleQ8 ≃*
      QuaternionGroup 2 where
  toFun x :=
    match x.coeff, (Multiplicative.toAdd x.base).fst, (Multiplicative.toAdd x.base).snd with
    | 0, 0, 0 => QuaternionGroup.a 0
    | 0, 1, 0 => QuaternionGroup.a 1
    | 1, 0, 0 => QuaternionGroup.a 2
    | 1, 1, 0 => QuaternionGroup.a 3
    | 0, 0, 1 => QuaternionGroup.xa 0
    | 0, 1, 1 => QuaternionGroup.xa 1
    | 1, 0, 1 => QuaternionGroup.xa 2
    | 1, 1, 1 => QuaternionGroup.xa 3
  invFun
    | QuaternionGroup.a 0 => ⟨0, Multiplicative.ofAdd (0, 0)⟩
    | QuaternionGroup.a 1 => ⟨0, Multiplicative.ofAdd (1, 0)⟩
    | QuaternionGroup.a 2 => ⟨1, Multiplicative.ofAdd (0, 0)⟩
    | QuaternionGroup.a 3 => ⟨1, Multiplicative.ofAdd (1, 0)⟩
    | QuaternionGroup.xa 0 => ⟨0, Multiplicative.ofAdd (0, 1)⟩
    | QuaternionGroup.xa 1 => ⟨0, Multiplicative.ofAdd (1, 1)⟩
    | QuaternionGroup.xa 2 => ⟨1, Multiplicative.ofAdd (0, 1)⟩
    | QuaternionGroup.xa 3 => ⟨1, Multiplicative.ofAdd (1, 1)⟩
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide

/-- Schur's `D_8` and `Q_8` central extensions are non-isomorphic as abstract groups (`5 ≠ 1`
elements of order `2`). -/
theorem not_nonempty_mulEquiv_schurExtD8_schurExtQ8 :
    ¬ Nonempty
      (SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
          schurCocycleD8 ≃*
       SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2))
          schurCocycleQ8) := by
  rintro ⟨φ⟩
  let ED8 :=
    SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) schurCocycleD8
  let EQ8 :=
    SchreierExt (1 : Multiplicative (ZMod 2 × ZMod 2) →* AddMonoid.End (ZMod 2)) schurCocycleQ8
  have hd8 : Fintype.card {x : ED8 // x ≠ 1 ∧ x ^ 2 = 1} = 5 := by decide
  have hq8 : Fintype.card {y : EQ8 // y ≠ 1 ∧ y ^ 2 = 1} = 1 := by decide
  have hcard_eq : Fintype.card {x : ED8 // x ≠ 1 ∧ x ^ 2 = 1} =
      Fintype.card {y : EQ8 // y ≠ 1 ∧ y ^ 2 = 1} :=
    Fintype.card_congr (Equiv.subtypeEquiv φ.toEquiv fun x => by
      change x ≠ 1 ∧ x ^ 2 = 1 ↔ φ x ≠ 1 ∧ (φ x) ^ 2 = 1
      rw [← map_pow, ← map_one φ, φ.injective.ne_iff, φ.injective.eq_iff])
  omega

end Cslib.GroupTheory.SylowAndGroupCohomology
