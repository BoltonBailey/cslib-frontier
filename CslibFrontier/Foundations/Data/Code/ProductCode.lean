/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Basic
public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
import CslibFrontier.Foundations.Data.Code.Linear
import CslibFrontier.Foundations.Data.Hamming

/-!
# Product codes

The product code `C₁ ∗ C₂` of linear codes `C₁` and `C₂` over a field consists of the arrays whose
slices in one direction are codewords of `C₁` and whose slices in the other direction are codewords
of `C₂` [Roth2006], Notes to Chapter 5, p. 178. If `C₁` is an `[n₁, k₁, d₁]` code and `C₂` an
`[n₂, k₂, d₂]` code, then `C₁ ∗ C₂` is an `[n₁n₂, k₁k₂, d₁d₂]` code [Roth2006], Problem 2.21(4).
Words are indexed by `ι₁ × ι₂`; the definition is `Cslib.Code.LinearCodeIOPP.tensorCode` with the
two indices joined.

## Main definitions

* `Cslib.Code.productCode`: the product code `C₁ ∗ C₂`.

## Main results

* `Cslib.Code.minDist_productCode`: the minimum distance is `d₁ d₂`.
* `Cslib.Code.finrank_productCode`: the dimension is `k₁ k₂`.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006]
-/

public section

namespace Cslib.Code

open Finset LinearCodeIOPP

variable {F ι₁ ι₂ : Type*} [Field F]

/-- The **product code** `C₁ ∗ C₂` of codes `C₁` of length `ι₁` and `C₂` of length `ι₂`: the words
`x` indexed by `ι₁ × ι₂` whose every slice `i₁ ↦ x (i₁, i₂)` lies in `C₁` and whose every slice
`i₂ ↦ x (i₁, i₂)` lies in `C₂` [Roth2006], Notes to Chapter 5, pp. 178–179. It is
`Cslib.Code.LinearCodeIOPP.tensorCode` with the two indices joined into one. -/
def productCode (C₁ : Submodule F (ι₁ → F)) (C₂ : Submodule F (ι₂ → F)) :
    Submodule F (ι₁ × ι₂ → F) :=
  (tensorCode C₁ C₂).comap (LinearEquiv.curry F F ι₁ ι₂).toLinearMap

/-- Membership in the product code: every slice lies in its code. -/
theorem mem_productCode {C₁ : Submodule F (ι₁ → F)} {C₂ : Submodule F (ι₂ → F)}
    {x : ι₁ × ι₂ → F} :
    x ∈ productCode C₁ C₂ ↔
      (∀ i₁, (fun i₂ => x (i₁, i₂)) ∈ C₂) ∧ ∀ i₂, (fun i₁ => x (i₁, i₂)) ∈ C₁ :=
  Iff.rfl

/-- The product `u i₁ * v i₂` of codewords of `C₁` and `C₂` lies in `C₁ ∗ C₂`. -/
theorem mul_mem_productCode {C₁ : Submodule F (ι₁ → F)} {C₂ : Submodule F (ι₂ → F)}
    {u : ι₁ → F} {v : ι₂ → F} (hu : u ∈ C₁) (hv : v ∈ C₂) :
    (fun p : ι₁ × ι₂ => u p.1 * v p.2) ∈ productCode C₁ C₂ :=
  ⟨fun i₁ => C₂.smul_mem (u i₁) hv, fun i₂ => by
    convert C₁.smul_mem (v i₂) hu using 1
    ext i₁
    exact mul_comm _ _⟩

/-- Expansion of a family of words of `C₂` against a basis of `C₁`. -/
private noncomputable def productExpand {k : ℕ} (C₁ : Submodule F (ι₁ → F))
    (C₂ : Submodule F (ι₂ → F))
    (b : Module.Basis (Fin k) F C₁) : (Fin k → C₂) →ₗ[F] (ι₁ × ι₂ → F) where
  toFun a p := ∑ j, (b j : ι₁ → F) p.1 * (a j : ι₂ → F) p.2
  map_add' a a' := by ext p; simp [mul_add, sum_add_distrib]
  map_smul' c a := by ext p; simp [mul_sum, mul_left_comm]

private theorem productExpand_injective {k : ℕ} (C₁ : Submodule F (ι₁ → F))
    (C₂ : Submodule F (ι₂ → F)) (b : Module.Basis (Fin k) F C₁) :
    Function.Injective (productExpand C₁ C₂ b) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  funext j
  ext i₂
  have h := Fintype.linearIndependent_iff.1 b.linearIndependent (fun j => (a j : ι₂ → F) i₂)
    (Subtype.ext <| funext fun i₁ => by
      have := congrFun ha (i₁, i₂)
      simpa [productExpand, Finset.sum_apply, mul_comm] using this)
  simpa using h j

section Dimension

variable [Finite ι₁]

private theorem range_productExpand {k : ℕ} (C₁ : Submodule F (ι₁ → F))
    (C₂ : Submodule F (ι₂ → F))
    (b : Module.Basis (Fin k) F C₁) :
    LinearMap.range (productExpand C₁ C₂ b) = productCode C₁ C₂ := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun i₁ => ?_, fun i₂ => ?_⟩
    · convert C₂.sum_mem (t := univ) fun j _ =>
        C₂.smul_mem ((b j : ι₁ → F) i₁) (a j).property using 1
      ext i₂
      simp [productExpand]
    · convert C₁.sum_mem (t := univ) fun j _ =>
        C₁.smul_mem ((a j : ι₂ → F) i₂) (b j).property using 1
      ext i₁
      simp [productExpand, mul_comm]
  · intro hx
    classical
    have := Fintype.ofFinite ι₁
    obtain ⟨hrow, hcol⟩ := mem_productCode.1 hx
    choose g hg using fun j : Fin k => LinearMap.exists_extend (b.coord j)
    have hgj (j : Fin k) (i₂ : ι₂) :
        g j (fun i₁ => x (i₁, i₂)) = b.repr ⟨_, hcol i₂⟩ j := by
      rw [← b.coord_apply, ← hg j]
      rfl
    have hmem (j : Fin k) : (fun i₂ => g j fun i₁ => x (i₁, i₂)) ∈ C₂ := by
      convert C₂.sum_mem fun i₁ (_ : i₁ ∈ univ) =>
        C₂.smul_mem (g j fun i => if i₁ = i then 1 else 0) (hrow i₁) using 1
      ext i₂
      rw [LinearMap.pi_apply_eq_sum_univ (g j)]
      simp [Finset.sum_apply, mul_comm]
    refine ⟨fun j => ⟨_, hmem j⟩, ?_⟩
    ext ⟨i₁, i₂⟩
    have := congrArg (fun w : C₁ => (w : ι₁ → F) i₁) (b.sum_repr ⟨_, hcol i₂⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at this
    simp only [productExpand, LinearMap.coe_mk, AddHom.coe_mk, hgj]
    exact (sum_congr rfl fun j _ => mul_comm _ _).trans this

variable [Finite ι₂]

/-- **Dimension of a product code** [Roth2006], Problem 2.21(4). The dimension of `C₁ ∗ C₂` is
the product of the dimensions of `C₁` and `C₂`. Expanding the slices in `C₁` against a basis
`b₁, …, b_k` of `C₁` writes each word uniquely as `∑ⱼ bⱼ(i₁) aⱼ(i₂)`, and the coefficient words
`aⱼ` are linear combinations of the slices in `C₂`, so `C₁ ∗ C₂ ≅ C₂ᵏ`. Codes have finite length
here; the finiteness assumptions are not otherwise needed. -/
theorem finrank_productCode (C₁ : Submodule F (ι₁ → F)) (C₂ : Submodule F (ι₂ → F)) :
    Module.finrank F (productCode C₁ C₂) = Module.finrank F C₁ * Module.finrank F C₂ := by
  let b := Module.finBasis F C₁
  rw [← range_productExpand C₁ C₂ b,
    LinearMap.finrank_range_of_inj (productExpand_injective C₁ C₂ b), Module.finrank_pi_fintype]
  simp

end Dimension

section Distance

variable [Fintype ι₁] [Fintype ι₂] [DecidableEq F]

private theorem hammingNorm_mul (u : ι₁ → F) (v : ι₂ → F) :
    hammingNorm (fun p : ι₁ × ι₂ => u p.1 * v p.2) = hammingNorm u * hammingNorm v := by
  simp only [hammingNorm, ← card_product]
  congr 1
  ext p
  simp

/-- **Distance of a product code** [Roth2006], Problem 2.21(4). The minimum distance of
`C₁ ∗ C₂` is the product of the minimum distances of `C₁` and `C₂`. A nonzero word has a nonzero
slice in `C₁`, with at least `d₁` nonzero entries, and each of them lies in a nonzero slice in
`C₂`, with at least `d₂` nonzero entries. The product of two minimum-weight codewords attains the
bound. When either code is zero, so is the product code, and both sides are `⊤`. -/
theorem minDist_productCode (C₁ : Submodule F (ι₁ → F)) (C₂ : Submodule F (ι₂ → F)) :
    minDist (productCode C₁ C₂ : Set (ι₁ × ι₂ → F)) =
      minDist (C₁ : Set (ι₁ → F)) * minDist (C₂ : Set (ι₂ → F)) := by
  refine le_antisymm ?_ ((le_minDist_iff_hammingNorm _).2 fun x hx hx0 => ?_)
  · rcases (C₁ : Set (ι₁ → F)).subsingleton_or_nontrivial with h₁ | h₁
    · rw [minDist_eq_top_iff.2 h₁, ENat.top_mul (minDist_ne_zero _)]
      exact le_top
    rcases (C₂ : Set (ι₂ → F)).subsingleton_or_nontrivial with h₂ | h₂
    · rw [minDist_eq_top_iff.2 h₂, ENat.mul_top (minDist_ne_zero _)]
      exact le_top
    obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁, hd₁⟩ := exists_hammingDist_eq_minDist h₁
    obtain ⟨x₂, hx₂, y₂, hy₂, hxy₂, hd₂⟩ := exists_hammingDist_eq_minDist h₂
    obtain ⟨a, ha⟩ := Function.ne_iff.1 fun h => hxy₁ (neg_add_eq_zero.1 h)
    obtain ⟨b, hb⟩ := Function.ne_iff.1 fun h => hxy₂ (neg_add_eq_zero.1 h)
    have hw := mul_mem_productCode (C₁.add_mem (C₁.neg_mem hx₁) hy₁)
      (C₂.add_mem (C₂.neg_mem hx₂) hy₂)
    have h0 : (fun p : ι₁ × ι₂ => (-x₁ + y₁) p.1 * (-x₂ + y₂) p.2) ≠ 0 :=
      Function.ne_iff.2 ⟨(a, b), mul_ne_zero ha hb⟩
    have := minDist_le_hammingDist hw (Submodule.zero_mem _) h0
    rw [hammingDist_zero_right, hammingNorm_mul] at this
    rw [← hd₁, ← hd₂, hammingDist_eq_hammingNorm, hammingDist_eq_hammingNorm]
    exact_mod_cast this
  · obtain ⟨⟨a, b⟩, hab⟩ := Function.ne_iff.1 hx0
    have hcol : (fun i₁ => x (i₁, b)) ≠ 0 := Function.ne_iff.2 ⟨a, hab⟩
    have h₁ := (le_minDist_iff_hammingNorm C₁).1 le_rfl _ (hx.2 b) hcol
    have hrow (i₁ : ι₁) (h : x (i₁, b) ≠ 0) :
        minDist (C₂ : Set (ι₂ → F)) ≤ hammingNorm fun i₂ => x (i₁, i₂) :=
      (le_minDist_iff_hammingNorm C₂).1 le_rfl _ (hx.1 i₁) (Function.ne_iff.2 ⟨b, h⟩)
    rw [← hammingDist_zero_right, Cslib.ForMathlib.hammingDist_prod_type, Nat.cast_sum]
    simp only [Pi.zero_apply, ← Pi.zero_def, hammingDist_zero_right]
    calc minDist (C₁ : Set (ι₁ → F)) * minDist (C₂ : Set (ι₂ → F))
        ≤ (hammingNorm fun i₁ => x (i₁, b) : ℕ∞) * minDist (C₂ : Set (ι₂ → F)) := by
          gcongr
          exact h₁
      _ = ∑ i₁ ∈ univ.filter (fun i₁ => x (i₁, b) ≠ 0), minDist (C₂ : Set (ι₂ → F)) := by
          rw [sum_const, nsmul_eq_mul, hammingNorm]
      _ ≤ ∑ i₁ ∈ univ.filter (fun i₁ => x (i₁, b) ≠ 0),
            (hammingNorm fun i₂ => x (i₁, i₂) : ℕ∞) :=
          sum_le_sum fun i₁ hi => hrow i₁ (mem_filter.1 hi).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

end Distance

end Cslib.Code
