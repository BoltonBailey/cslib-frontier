/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.GroupTheory.SylowWielandtGroupCohomologyAndSchreierExtensions.CohomologyH1
public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Normalized `2`-Cocycles, Schreier Extensions, and Maschke–Schur Annihilation

Zero-`Real`, zero-`Complex`, zero-`CategoryTheory`, and zero-`noncomputable` development of
normalized `2`-cocycles `TwoCocycle`, O. Schreier's (1926) factor-set group extensions
`SchreierExt`, and Maschke–Schur `|G|`-annihilation and coprime vanishing for `H^1` and `H^2`.

## Main definitions

* `Cslib.GroupTheory.SylowAndGroupCohomology.TwoCocycle`, `coboundary2`, `IsCoboundary2`,
  `IsCohomologous2`, `H2Vanishes`, `SchreierExt`, `schreierInl`, `schreierProj`

## Main results

* `Cslib.GroupTheory.SylowAndGroupCohomology.isCohomologous2_equivalence`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.schreierInl_injective`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.schreierProj_surjective`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.ker_schreierProj_eq_range_schreierInl`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.schreierExt_conj_inl`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.schreierExt_iso_iff_isCohomologous2`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.exists_schreierExt_iso_of_extension`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.isCohomologous2_zero_iff_exists_section`
* `Cslib.GroupTheory.SylowAndGroupCohomology.isCoboundary1_card_smul`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.isCoboundary2_card_smul`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.h1Vanishes_of_coprime_card`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.h2Vanishes_of_coprime_card`,
  `Cslib.GroupTheory.SylowAndGroupCohomology.exists_section_schreierExt_of_coprime_card`

## References

* O. Schreier, *Über die Erweiterung von Gruppen I*, Monatsh. Math. Phys. 34 (1926), 165–180
  (locator not verified offline).
* S. Eilenberg and S. Mac Lane, *Cohomology theory in abstract groups I*, Ann. of Math. 48 (1947),
  51–78 (locator not verified offline).
-/

@[expose] public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SylowAndGroupCohomology

open scoped BigOperators

section Schreier

variable {G A : Type*} [Group G] [AddCommGroup A]

/-- Normalized inhomogeneous `2`-cocycles (`Z^2(G, A)`) for `ρ : G →* AddMonoid.End A`. -/
@[ext]
structure TwoCocycle (ρ : G →* AddMonoid.End A) where
  /-- Underlying `2`-cochain `G × G → A`. -/
  toFun : G → G → A
  /-- Left normalization `f(1, g) = 0`. -/
  map_one_left : ∀ g : G, toFun 1 g = 0
  /-- Right normalization `f(g, 1) = 0`. -/
  map_one_right : ∀ g : G, toFun g 1 = 0
  /-- `2`-cocycle identity `ρ g (f h k) + f g (h * k) = f (g * h) k + f g h`. -/
  cocycle_eq : ∀ g h k : G,
    ρ g (toFun h k) + toFun g (h * k) = toFun (g * h) k + toFun g h

/-- Computable pointwise `AddCommGroup` structure on `TwoCocycle ρ`. -/
instance instAddCommGroupTwoCocycle (ρ : G →* AddMonoid.End A) : AddCommGroup (TwoCocycle ρ) :=
  letI : Zero (TwoCocycle ρ) := ⟨⟨fun _ _ => 0, fun _ => rfl, fun _ => rfl, fun _ _ _ => by simp⟩⟩
  letI : Add (TwoCocycle ρ) := ⟨fun f₁ f₂ => ⟨fun g h => f₁.toFun g h + f₂.toFun g h,
    fun g => by rw [f₁.map_one_left, f₂.map_one_left, add_zero],
    fun g => by rw [f₁.map_one_right, f₂.map_one_right, add_zero],
    fun g h k => by
      rw [map_add, add_add_add_comm, f₁.cocycle_eq, f₂.cocycle_eq, add_add_add_comm]⟩⟩
  letI : Neg (TwoCocycle ρ) := ⟨fun f => ⟨fun g h => -f.toFun g h,
    fun g => by rw [f.map_one_left, neg_zero],
    fun g => by rw [f.map_one_right, neg_zero],
    fun g h k => by rw [map_neg, ← neg_add, ← neg_add, f.cocycle_eq]⟩⟩
  letI : Sub (TwoCocycle ρ) := ⟨fun f₁ f₂ => ⟨fun g h => f₁.toFun g h - f₂.toFun g h,
    fun g => by rw [f₁.map_one_left, f₂.map_one_left, sub_zero],
    fun g => by rw [f₁.map_one_right, f₂.map_one_right, sub_zero],
    fun g h k => by
      rw [map_sub, ← add_sub_add_comm, f₁.cocycle_eq, f₂.cocycle_eq, add_sub_add_comm]⟩⟩
  letI : SMul ℕ (TwoCocycle ρ) := ⟨fun n f => ⟨fun g h => n • f.toFun g h,
    fun g => by rw [f.map_one_left, smul_zero],
    fun g => by rw [f.map_one_right, smul_zero],
    fun g h k => by rw [map_nsmul, ← smul_add, ← smul_add, f.cocycle_eq]⟩⟩
  letI : SMul ℤ (TwoCocycle ρ) := ⟨fun z f => ⟨fun g h => z • f.toFun g h,
    fun g => by rw [f.map_one_left, smul_zero],
    fun g => by rw [f.map_one_right, smul_zero],
    fun g h k => by rw [map_zsmul, ← smul_add, ← smul_add, f.cocycle_eq]⟩⟩
  Function.Injective.addCommGroup TwoCocycle.toFun (fun _ _ h => TwoCocycle.ext h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Normalized `2`-coboundary `(g, h) ↦ ρ g (c h) - c (g * h) + c g` for `c 1 = 0`. -/
def coboundary2 (ρ : G →* AddMonoid.End A) (c : G → A) (hc : c 1 = 0) : TwoCocycle ρ where
  toFun g h := ρ g (c h) - c (g * h) + c g
  map_one_left g := by simp [hc]
  map_one_right g := by simp [hc]
  cocycle_eq g h k := by
    simp only [map_add, map_sub, map_mul, AddMonoid.End.coe_mul, Function.comp_apply, mul_assoc]
    abel

/-- `2`-coboundary predicate `f ∈ B^2(G, A)`. -/
def IsCoboundary2 (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) : Prop :=
  ∃ (c : G → A) (hc : c 1 = 0), f = coboundary2 ρ c hc

/-- `2`-cohomology equivalence relation `f₁ - f₂ ∈ B^2(G, A)`. -/
def IsCohomologous2 (ρ : G →* AddMonoid.End A) (f₁ f₂ : TwoCocycle ρ) : Prop :=
  IsCoboundary2 ρ (f₁ - f₂)

/-- Vanishing predicate `H^2(G, A) = 0` (`Z^2(G, A) = B^2(G, A)`). -/
def H2Vanishes (ρ : G →* AddMonoid.End A) : Prop :=
  ∀ f : TwoCocycle ρ, IsCoboundary2 ρ f

end Schreier

@[local simp]
private lemma twoCocycle_sub_toFun {G A : Type*} [Group G] [AddCommGroup A]
    {ρ : G →* AddMonoid.End A} (f₁ f₂ : TwoCocycle ρ) (g h : G) :
    (f₁ - f₂).toFun g h = f₁.toFun g h - f₂.toFun g h := rfl

@[local simp]
private lemma twoCocycle_nsmul_toFun {G A : Type*} [Group G] [AddCommGroup A]
    {ρ : G →* AddMonoid.End A} (n : ℕ) (f : TwoCocycle ρ) (g h : G) :
    (n • f).toFun g h = n • f.toFun g h := rfl

@[local simp]
private lemma coboundary2_toFun {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (c : G → A) (hc : c 1 = 0) (g h : G) :
    (coboundary2 ρ c hc).toFun g h = ρ g (c h) - c (g * h) + c g := rfl

section SchreierGroup

variable {G A : Type*} [Group G] [AddCommGroup A]

/-- `IsCohomologous2 ρ` is an equivalence relation on `TwoCocycle ρ`. -/
theorem isCohomologous2_equivalence (ρ : G →* AddMonoid.End A) :
    Equivalence (IsCohomologous2 ρ) := by
  refine ⟨fun f => ⟨fun _ => 0, rfl, by
      rw [sub_self]
      ext g h
      simp only [coboundary2_toFun, map_zero, sub_zero, add_zero]
      rfl⟩,
    fun {f₁ f₂} ⟨c, hc, hEq⟩ => ⟨fun g => -c g, by simp [hc], ?_⟩,
    fun {f₁ f₂ f₃} ⟨c₁, hc₁, h1⟩ ⟨c₂, hc₂, h2⟩ => ⟨fun g => c₁ g + c₂ g, by simp [hc₁, hc₂], ?_⟩⟩
  · rw [← neg_sub f₁ f₂, hEq]
    ext g h
    change -(ρ g (c h) - c (g * h) + c g) = ρ g (-c h) - (-c (g * h)) + (-c g)
    rw [map_neg]
    abel
  · rw [show f₁ - f₃ = (f₁ - f₂) + (f₂ - f₃) by abel, h1, h2]
    ext g h
    change (ρ g (c₁ h) - c₁ (g * h) + c₁ g) + (ρ g (c₂ h) - c₂ (g * h) + c₂ g) =
      ρ g (c₁ h + c₂ h) - (c₁ (g * h) + c₂ (g * h)) + (c₁ g + c₂ g)
    rw [map_add]
    abel

/-- O. Schreier's factor-set group extension carrier (1926, zero `Prod` diamond). -/
@[ext]
structure SchreierExt (ρ : G →* AddMonoid.End A) (_f : TwoCocycle ρ) where
  /-- Kernel coordinate in `A`. -/
  coeff : A
  /-- Quotient coordinate in `G`. -/
  base : G
  deriving DecidableEq

/-- Computable `Group` structure on O. Schreier's extension carrier `SchreierExt ρ f`. -/
instance instGroupSchreierExt (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) :
    Group (SchreierExt ρ f) where
  one := ⟨0, 1⟩
  mul x y := ⟨x.coeff + ρ x.base y.coeff + f.toFun x.base y.base, x.base * y.base⟩
  inv x := ⟨-ρ x.base⁻¹ (x.coeff + f.toFun x.base x.base⁻¹), x.base⁻¹⟩
  mul_assoc x y z := SchreierExt.ext (by
    change x.coeff + ρ x.base y.coeff + f.toFun x.base y.base +
        ρ (x.base * y.base) z.coeff + f.toFun (x.base * y.base) z.base =
      x.coeff + ρ x.base (y.coeff + ρ y.base z.coeff + f.toFun y.base z.base) +
        f.toFun x.base (y.base * z.base)
    simp only [map_add, map_mul, AddMonoid.End.coe_mul, Function.comp_apply,
      eq_sub_of_add_eq (f.cocycle_eq x.base y.base z.base).symm]
    abel) (mul_assoc x.base y.base z.base)
  one_mul x := SchreierExt.ext (by
    change 0 + ρ 1 x.coeff + f.toFun 1 x.base = x.coeff
    simp [f.map_one_left]) (one_mul x.base)
  mul_one x := SchreierExt.ext (by
    change x.coeff + ρ x.base 0 + f.toFun x.base 1 = x.coeff
    simp [f.map_one_right]) (mul_one x.base)
  inv_mul_cancel x := SchreierExt.ext (by
    change -ρ x.base⁻¹ (x.coeff + f.toFun x.base x.base⁻¹) + ρ x.base⁻¹ x.coeff +
        f.toFun x.base⁻¹ x.base = 0
    have hsymm : ρ x.base⁻¹ (f.toFun x.base x.base⁻¹) = f.toFun x.base⁻¹ x.base := by
      simpa [f.map_one_right, f.map_one_left] using f.cocycle_eq x.base⁻¹ x.base x.base⁻¹
    rw [map_add, hsymm]
    abel) (inv_mul_cancel x.base)

end SchreierGroup

@[local simp]
private lemma schreier_mul_coeff {G A : Type*} [Group G] [AddCommGroup A]
    {ρ : G →* AddMonoid.End A} {f : TwoCocycle ρ} (x y : SchreierExt ρ f) :
    (x * y).coeff = x.coeff + ρ x.base y.coeff + f.toFun x.base y.base := rfl

@[local simp]
private lemma schreier_mul_base {G A : Type*} [Group G] [AddCommGroup A]
    {ρ : G →* AddMonoid.End A} {f : TwoCocycle ρ} (x y : SchreierExt ρ f) :
    (x * y).base = x.base * y.base := rfl

/-- Computable `Fintype` structure on `SchreierExt ρ f` via `Fintype.ofEquiv (A × G)`. -/
instance instFintypeSchreierExt {G A : Type*} [Group G] [Fintype G] [AddCommGroup A] [Fintype A]
    (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) : Fintype (SchreierExt ρ f) :=
  Fintype.ofEquiv (A × G)
    ⟨fun p => ⟨p.fst, p.snd⟩, fun x => (x.coeff, x.base), fun _ => rfl, fun _ => rfl⟩

section SchreierTheorems

variable {G A : Type*} [Group G] [AddCommGroup A]

/-- Canonical kernel inclusion `Multiplicative A →* SchreierExt ρ f`. -/
def schreierInl (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) :
    Multiplicative A →* SchreierExt ρ f where
  toFun a := ⟨Multiplicative.toAdd a, 1⟩
  map_one' := rfl
  map_mul' a b := SchreierExt.ext (by simp [f.map_one_left]) (mul_one 1).symm

/-- Canonical quotient projection `SchreierExt ρ f →* G`. -/
def schreierProj (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) : SchreierExt ρ f →* G where
  toFun x := x.base
  map_one' := rfl
  map_mul' _ _ := rfl

/-- `schreierInl ρ f` is injective. -/
theorem schreierInl_injective (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) :
    Function.Injective (schreierInl ρ f) :=
  fun _ _ hab => Multiplicative.toAdd.injective (congrArg SchreierExt.coeff hab)

/-- `schreierProj ρ f` is surjective. -/
theorem schreierProj_surjective (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) :
    Function.Surjective (schreierProj ρ f) :=
  fun g => ⟨⟨0, g⟩, rfl⟩

/-- Exactness at the middle of `1 → Multiplicative A → SchreierExt ρ f → G → 1`. -/
theorem ker_schreierProj_eq_range_schreierInl (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) :
    (schreierProj ρ f).ker = (schreierInl ρ f).range := by
  ext x
  simp only [MonoidHom.mem_ker, MonoidHom.mem_range]
  exact ⟨fun hx => ⟨Multiplicative.ofAdd x.coeff, SchreierExt.ext rfl hx.symm⟩,
    fun ⟨_, ha⟩ => ha ▸ rfl⟩

/-- Conjugation by `⟨0, g⟩` in `SchreierExt ρ f` realizes the `G`-action `ρ g` on `A`. -/
theorem schreierExt_conj_inl (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) (g : G) (a : A) :
    (⟨0, g⟩ : SchreierExt ρ f) * ⟨a, 1⟩ * (⟨0, g⟩ : SchreierExt ρ f)⁻¹ = ⟨ρ g a, 1⟩ :=
  SchreierExt.ext (by
    change 0 + ρ g a + f.toFun g 1 +
        ρ (g * 1) (-ρ g⁻¹ (0 + f.toFun g g⁻¹)) + f.toFun (g * 1) g⁻¹ = ρ g a
    have hinv : ρ g (ρ g⁻¹ (f.toFun g g⁻¹)) = f.toFun g g⁻¹ := by
      rw [← Function.comp_apply (f := ρ g), ← AddMonoid.End.coe_mul, ← map_mul, mul_inv_cancel,
        map_one, AddMonoid.End.coe_one, id_eq]
    rw [mul_one, f.map_one_right, zero_add, add_zero, zero_add, map_neg, hinv]
    abel) (by
    change g * 1 * g⁻¹ = 1
    simp)

/-- O. Schreier's (1926) extension equivalence theorem: two factor-set extensions
`SchreierExt ρ f₁` and `SchreierExt ρ f₂` are equivalent over `A` and `G` iff `f₁` and `f₂` are
cohomologous. -/
theorem schreierExt_iso_iff_isCohomologous2 (ρ : G →* AddMonoid.End A) (f₁ f₂ : TwoCocycle ρ) :
    (∃ φ : SchreierExt ρ f₁ ≃* SchreierExt ρ f₂,
      (∀ a : Multiplicative A, φ (schreierInl ρ f₁ a) = schreierInl ρ f₂ a) ∧
        ∀ x : SchreierExt ρ f₁, schreierProj ρ f₂ (φ x) = schreierProj ρ f₁ x) ↔
      IsCohomologous2 ρ f₁ f₂ := by
  constructor
  · rintro ⟨φ, hφ_inl, hφ_proj⟩
    let c : G → A := fun g => (φ ⟨0, g⟩).coeff
    have hc1 : c 1 = 0 := congrArg SchreierExt.coeff (map_one φ)
    have hφ_eq : ∀ (a : A) (g : G), φ ⟨a, g⟩ = ⟨a + c g, g⟩ := fun a g => by
      have hdecomp : (⟨a, g⟩ : SchreierExt ρ f₁) =
          schreierInl ρ f₁ (Multiplicative.ofAdd a) * ⟨0, g⟩ :=
        SchreierExt.ext (by simp [schreierInl, f₁.map_one_left]) (one_mul g).symm
      rw [hdecomp, map_mul, hφ_inl]
      refine SchreierExt.ext (by simp [schreierInl, f₂.map_one_left, c]) ?_
      simpa [schreierInl, schreierProj] using hφ_proj ⟨0, g⟩
    refine ⟨c, hc1, TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
    have hmul := congrArg SchreierExt.coeff (map_mul φ (⟨0, g⟩ : SchreierExt ρ f₁) ⟨0, h⟩)
    rw [show (⟨0, g⟩ : SchreierExt ρ f₁) * ⟨0, h⟩ = ⟨f₁.toFun g h, g * h⟩ from
      SchreierExt.ext (by simp) rfl, hφ_eq, hφ_eq 0 g, hφ_eq 0 h] at hmul
    simp only [schreier_mul_coeff, zero_add] at hmul
    simp only [twoCocycle_sub_toFun, coboundary2_toFun, eq_sub_of_add_eq hmul]
    abel
  · rintro ⟨c, hc1, hEq⟩
    refine ⟨{ toFun := fun x => ⟨x.coeff + c x.base, x.base⟩
              invFun := fun y => ⟨y.coeff - c y.base, y.base⟩
              left_inv := fun x => SchreierExt.ext (add_sub_cancel_right _ _) rfl
              right_inv := fun y => SchreierExt.ext (sub_add_cancel _ _) rfl
              map_mul' := fun x y => SchreierExt.ext (by
                have h := eq_add_of_sub_eq
                  (congrArg (fun f : TwoCocycle ρ => f.toFun x.base y.base) hEq)
                simp only [schreier_mul_coeff, schreier_mul_base, map_add, h, coboundary2_toFun]
                abel) rfl },
      fun a => SchreierExt.ext (by simp [schreierInl, hc1]) rfl, fun _ => rfl⟩

private lemma exists_twoCocycle_of_section {E : Type*} [Group E]
    (ρ : G →* AddMonoid.End A) (ι : Multiplicative A →* E) (π : E →* G)
    (hι_inj : Function.Injective ι) (hker : π.ker = ι.range) (σ : G → E)
    (hcomm : ∀ (g : G) (a : A), σ g * ι (Multiplicative.ofAdd a) =
      ι (Multiplicative.ofAdd (ρ g a)) * σ g)
    (hσ1 : σ 1 = 1) (hπσ : ∀ g : G, π (σ g) = g) :
    ∃ f : TwoCocycle ρ,
      ∀ g h : G, σ g * σ h = ι (Multiplicative.ofAdd (f.toFun g h)) * σ (g * h) := by
  classical
  have hex_f : ∀ g h : G, ∃ a : A, ι (Multiplicative.ofAdd a) = σ g * σ h * (σ (g * h))⁻¹ :=
    fun g h => by
      rcases hker ▸ (show σ g * σ h * (σ (g * h))⁻¹ ∈ π.ker by
        simp [MonoidHom.mem_ker, hπσ]) with ⟨u, hu⟩
      exact ⟨Multiplicative.toAdd u, hu⟩
  let fFun : G → G → A := fun g h => Classical.choose (hex_f g h)
  have hfFun : ∀ g h : G, ι (Multiplicative.ofAdd (fFun g h)) = σ g * σ h * (σ (g * h))⁻¹ :=
    fun g h => Classical.choose_spec (hex_f g h)
  have hfFun_mul : ∀ g h : G, σ g * σ h = ι (Multiplicative.ofAdd (fFun g h)) * σ (g * h) :=
    fun g h => by rw [hfFun g h, inv_mul_cancel_right]
  have hι_inj_add : ∀ a b : A, ι (Multiplicative.ofAdd a) = ι (Multiplicative.ofAdd b) → a = b :=
    fun _ _ h => Multiplicative.ofAdd.injective (hι_inj h)
  refine ⟨{ toFun := fFun
            map_one_left := fun g => hι_inj_add _ _ (by simp [hfFun, hσ1])
            map_one_right := fun g => hι_inj_add _ _ (by simp [hfFun, hσ1])
            cocycle_eq := fun g h k => hι_inj_add _ _ (mul_right_cancel (b := σ (g * h * k)) (by
              calc ι (Multiplicative.ofAdd (ρ g (fFun h k) + fFun g (h * k))) * σ (g * h * k)
                  = σ g * (σ h * σ k) := by
                    rw [ofAdd_add, map_mul, mul_assoc g h k, mul_assoc, ← hfFun_mul g (h * k),
                      ← mul_assoc, ← hcomm, mul_assoc, ← hfFun_mul h k]
                _ = (σ g * σ h) * σ k := (mul_assoc _ _ _).symm
                _ = ι (Multiplicative.ofAdd (fFun (g * h) k + fFun g h)) * σ (g * h * k) := by
                    rw [hfFun_mul g h, mul_assoc, hfFun_mul (g * h) k, ← mul_assoc,
                      ← map_mul, ← ofAdd_add, add_comm])) }, hfFun_mul⟩

end SchreierTheorems

/-- O. Schreier's (1926) realization theorem: every abelian group extension
`1 → Multiplicative A → E → G → 1` inducing `ρ : G →* AddMonoid.End A` is equivalent to
`SchreierExt ρ f` for some normalized `2`-cocycle `f : TwoCocycle ρ` (universe-polymorphic in
`G`, `A`, `E`). -/
theorem exists_schreierExt_iso_of_extension {G A E : Type*} [Group G] [AddCommGroup A] [Group E]
    (ρ : G →* AddMonoid.End A) (ι : Multiplicative A →* E) (π : E →* G)
    (hι_inj : Function.Injective ι) (hπ_surj : Function.Surjective π) (hker : π.ker = ι.range)
    (hact : ∀ (e : E) (a : A), e * ι (Multiplicative.ofAdd a) * e⁻¹ =
      ι (Multiplicative.ofAdd (ρ (π e) a))) :
    ∃ (f : TwoCocycle ρ) (φ : SchreierExt ρ f ≃* E),
      (∀ a : Multiplicative A, φ (schreierInl ρ f a) = ι a) ∧
        ∀ x : SchreierExt ρ f, π (φ x) = schreierProj ρ f x := by
  classical
  let σ : G → E := fun g => if g = 1 then 1 else Classical.choose (hπ_surj g)
  have hσ1 : σ 1 = 1 := by simp [σ]
  have hπσ : ∀ g : G, π (σ g) = g := fun g => by
    dsimp only [σ]
    split_ifs with hg
    · rw [hg, map_one]
    · exact Classical.choose_spec (hπ_surj g)
  have hcomm : ∀ (g : G) (a : A),
      σ g * ι (Multiplicative.ofAdd a) = ι (Multiplicative.ofAdd (ρ g a)) * σ g := fun g a => by
    have hconj := hact (σ g) a
    rw [hπσ g] at hconj
    rw [← hconj, inv_mul_cancel_right]
  obtain ⟨f, hf_mul⟩ := exists_twoCocycle_of_section ρ ι π hι_inj hker σ hcomm hσ1 hπσ
  have hπ_inl : ∀ a : A, π (ι (Multiplicative.ofAdd a)) = 1 := fun a =>
    MonoidHom.mem_ker.mp (hker.symm ▸ ⟨Multiplicative.ofAdd a, rfl⟩)
  have hex_inv : ∀ e : E, ∃ a : A, e = ι (Multiplicative.ofAdd a) * σ (π e) := fun e => by
    rcases hker ▸ (show e * (σ (π e))⁻¹ ∈ π.ker by simp [MonoidHom.mem_ker, hπσ]) with ⟨u, hu⟩
    exact ⟨Multiplicative.toAdd u, by rw [ofAdd_toAdd, hu, inv_mul_cancel_right]⟩
  refine ⟨f,
    { toFun := fun x => ι (Multiplicative.ofAdd x.coeff) * σ x.base
      invFun := fun e => ⟨Classical.choose (hex_inv e), π e⟩
      left_inv := fun x => by
        set e : E := ι (Multiplicative.ofAdd x.coeff) * σ x.base
        have hπe : π e = x.base := by simp [e, hπ_inl, hπσ]
        refine SchreierExt.ext ?_ hπe
        set a' : A := Classical.choose (hex_inv e)
        have hspec : e = ι (Multiplicative.ofAdd a') * σ (π e) := Classical.choose_spec (hex_inv e)
        rw [hπe] at hspec
        exact Multiplicative.ofAdd.injective (hι_inj (mul_right_cancel hspec.symm))
      right_inv := fun e => (Classical.choose_spec (hex_inv e)).symm
      map_mul' := fun x y => by
        simp only [schreier_mul_coeff, schreier_mul_base, ofAdd_add, map_mul]
        rw [mul_assoc, mul_assoc, ← hf_mul x.base y.base,
          ← mul_assoc (ι (Multiplicative.ofAdd (ρ x.base y.coeff))), ← hcomm]
        group },
    fun a => by simp [schreierInl, hσ1], fun x => by simp [schreierProj, hπσ, hπ_inl]⟩

/-- O. Schreier's (1926) splitting criterion: `SchreierExt ρ f` admits a group-homomorphism section
iff `f` is cohomologous to `0`. -/
theorem isCohomologous2_zero_iff_exists_section {G A : Type*} [Group G] [AddCommGroup A]
    (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) :
    IsCohomologous2 ρ f 0 ↔
      ∃ s : G →* SchreierExt ρ f, ∀ g : G, schreierProj ρ f (s g) = g := by
  constructor
  · rintro ⟨c, hc1, hEq⟩
    have hgh : ∀ g h : G, f.toFun g h = ρ g (c h) - c (g * h) + c g := fun g h => by
      simpa using congrArg (fun k : TwoCocycle ρ => k.toFun g h) hEq
    refine ⟨{ toFun := fun g => ⟨-c g, g⟩
              map_one' := SchreierExt.ext (by
                change -c 1 = 0
                simp [hc1]) rfl
              map_mul' := fun g h => SchreierExt.ext (by
                simp only [schreier_mul_coeff, map_neg, hgh g h]
                abel) rfl }, fun _ => rfl⟩
  · rintro ⟨s, hs⟩
    let c : G → A := fun g => -(s g).coeff
    refine ⟨c, by simp [c, show (1 : SchreierExt ρ f).coeff = 0 from rfl],
      TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
    have hmul := congrArg SchreierExt.coeff (map_mul s g h)
    have hbg : (s g).base = g := hs g
    have hbh : (s h).base = h := hs h
    simp only [schreier_mul_coeff, hbg, hbh] at hmul
    change f.toFun g h - 0 = ρ g (-(s h).coeff) - (-(s (g * h)).coeff) + (-(s g).coeff)
    simp only [sub_zero, map_neg, eq_sub_of_add_eq' hmul.symm]
    abel

section MaschkeSchur

variable {G A : Type*} [Group G] [Fintype G] [AddCommGroup A]

/-- Maschke–Schur `|G|`-annihilation of `H^1(G, A)`: `Fintype.card G • d` is a `1`-coboundary. -/
theorem isCoboundary1_card_smul (ρ : G →* AddMonoid.End A) (d : CrossedHom1 ρ) :
    IsCoboundary1 ρ (Fintype.card G • d) := by
  refine ⟨-∑ k : G, d.toFun k, CrossedHom1.ext (funext fun g => ?_)⟩
  change Fintype.card G • d.toFun g = ρ g (-∑ k : G, d.toFun k) - (-∑ k : G, d.toFun k)
  have hre : (∑ k : G, d.toFun (g * k)) = ∑ k : G, d.toFun k :=
    Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun _ => rfl
  rw [map_neg, sub_neg_eq_add, map_sum,
    Finset.sum_congr rfl fun k _ => eq_sub_of_add_eq' (d.map_mul' g k).symm,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hre]
  abel

/-- Maschke–Schur `|G|`-annihilation of `H^2(G, A)`: `Fintype.card G • f` is a `2`-coboundary. -/
theorem isCoboundary2_card_smul (ρ : G →* AddMonoid.End A) (f : TwoCocycle ρ) :
    IsCoboundary2 ρ (Fintype.card G • f) := by
  let c : G → A := fun g => ∑ k : G, f.toFun g k
  refine ⟨c, by simp [c, f.map_one_left], TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
  simp only [twoCocycle_nsmul_toFun, coboundary2_toFun, c, map_sum]
  have hre : (∑ k : G, f.toFun g k) = ∑ k : G, f.toFun g (h * k) :=
    (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ => rfl).symm
  rw [hre, sub_add_eq_add_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun k _ => by rw [f.cocycle_eq g h k, add_sub_cancel_left],
    Finset.sum_const, Finset.card_univ]

variable [Fintype A]

omit [Group G] in
private lemma exists_zsmul_card_inv (hcop : Nat.Coprime (Fintype.card G) (Fintype.card A)) :
    ∃ u : ℤ, ∀ x : A, u • (Fintype.card G • x) = x := by
  have hbez := Nat.gcd_eq_gcd_ab (Fintype.card G) (Fintype.card A)
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨Nat.gcdA (Fintype.card G) (Fintype.card A), fun x => ?_⟩
  rw [← natCast_zsmul, ← mul_smul, mul_comm, eq_sub_of_add_eq hbez.symm, sub_smul, one_smul,
    mul_comm, mul_smul, natCast_zsmul, card_nsmul_eq_zero, smul_zero, sub_zero]

/-- Coprime vanishing of `H^1(G, A)`: `Nat.Coprime |G| |A| → H^1(G, A) = 0`. -/
theorem h1Vanishes_of_coprime_card (ρ : G →* AddMonoid.End A)
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card A)) : H1Vanishes ρ := by
  obtain ⟨u, hu⟩ := exists_zsmul_card_inv (G := G) (A := A) hcop
  intro d
  obtain ⟨a, ha⟩ := isCoboundary1_card_smul ρ d
  refine ⟨u • a, CrossedHom1.ext (funext fun g => ?_)⟩
  have hg := congrArg (fun k : CrossedHom1 ρ => u • k.toFun g) ha
  change u • (Fintype.card G • d.toFun g) = u • (ρ g a - a) at hg
  rwa [hu, smul_sub, ← map_zsmul] at hg

/-- Coprime vanishing of `H^2(G, A)`: `Nat.Coprime |G| |A| → H^2(G, A) = 0`. -/
theorem h2Vanishes_of_coprime_card (ρ : G →* AddMonoid.End A)
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card A)) : H2Vanishes ρ := by
  obtain ⟨u, hu⟩ := exists_zsmul_card_inv (G := G) (A := A) hcop
  intro f
  obtain ⟨c, hc1, hEq⟩ := isCoboundary2_card_smul ρ f
  refine ⟨fun g => u • c g, by simp [hc1], TwoCocycle.ext (funext fun g => funext fun h => ?_)⟩
  have hgh := congrArg (fun k : TwoCocycle ρ => u • k.toFun g h) hEq
  simp only [twoCocycle_nsmul_toFun, coboundary2_toFun] at hgh
  rwa [hu, smul_add, smul_sub, ← map_zsmul] at hgh

/-- Coprime abelian Schur–Zassenhaus splitting for Schreier factor-set extensions. -/
theorem exists_section_schreierExt_of_coprime_card (ρ : G →* AddMonoid.End A)
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card A)) (f : TwoCocycle ρ) :
    ∃ s : G →* SchreierExt ρ f, ∀ g : G, schreierProj ρ f (s g) = g := by
  obtain ⟨c, hc1, hEq⟩ := h2Vanishes_of_coprime_card ρ hcop f
  exact (isCohomologous2_zero_iff_exists_section ρ f).mp ⟨c, hc1, by rwa [sub_zero]⟩

end MaschkeSchur

end Cslib.GroupTheory.SylowAndGroupCohomology
