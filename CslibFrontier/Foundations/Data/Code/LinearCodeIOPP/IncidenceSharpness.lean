/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.Defs
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Foundations.Data.Code.LinearCodeIOPP.CoreEngine
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.Data.Polynomial.InterpolationCoeff
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Incidence-Code Sharpness of the Degree-`r` Proximity-Gap Phase Transition

Constructs the explicit incidence-code family witnessing the sharpness of the degree-`r`
proximity-gap phase transition `θ_{r + 2}(δ) = 1 - (1 - δ)^(1 / (r + 2))` and the exact
maximal correlated-agreement ceiling `1 - (1 - θ)^(r + 1)` for general linear codes over finite
fields [BenSassonCarmonIshaiKoppartySaraf2020], [MacWilliamsSloane1977].

Given a finite field `F` of size `q ≥ t + r + 2`, the ambient coordinate space consists of pairs
`(T, v)` where `T ⊆ F` has cardinality `t` and `v : T → F`. Mapping each weight function
`μ : F → F` to the linear evaluation `(T, v) ↦ ∑_{x ∈ T} μ(x) v(x)` yields a linear code `C`
obtained as the image of the degree-`r` Reed–Solomon dual `RSperp`. Exact linear-form counting
(`card_linear_form_ne_zero`) determines the Hamming weight of every codeword from its support
size, yielding exact minimum distance, `100%` curve proximity, and a matching correlated-distance
lower bound (`sharpness_incidenceCode_phaseTransition`).

## Main results

* `Cslib.Code.LinearCodeIOPP.card_linear_form_ne_zero`: exact count of functions `v : T → F` on
  which a nonzero linear form over a finite field `F` does not vanish.
* `Cslib.Code.LinearCodeIOPP.sharpness_incidenceCode_phaseTransition`: explicit incidence-code
  witness matching the degree-`r` proximity-gap phase transition and correlated-agreement ceiling.

## References

* [E. Ben-Sasson, D. Carmon, Y. Ishai, S. Kopparty, S. Saraf,
  *Proximity Gaps for Reed–Solomon Codes*][BenSassonCarmonIshaiKoppartySaraf2020]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

public section

namespace Cslib.Code.LinearCodeIOPP

open Cslib.Code
open scoped BigOperators

/-- For any finite type `T` with a distinguished element `a₀` and nonzero coefficient `c a₀ ≠ 0`,
the number of functions `v : T → F` with `∑ x : T, c x * v x ≠ 0` is exactly
`(Fintype.card F - 1) * (Fintype.card F) ^ (Fintype.card T - 1)`. -/
theorem card_linear_form_ne_zero {F T : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype T] [DecidableEq T] (c : T → F) (a₀ : T) (ha₀ : c a₀ ≠ 0) :
    (Finset.univ.filter (fun v : T → F => ∑ x : T, c x * v x ≠ 0)).card =
      (Fintype.card F - 1) * (Fintype.card F) ^ (Fintype.card T - 1) := by
  classical
  let ZeroSet := Finset.univ.filter (fun v : T → F => ∑ x : T, c x * v x = 0)
  have hZero_card : ZeroSet.card = (Fintype.card F) ^ (Fintype.card T - 1) := by
    let T' := {x : T // x ≠ a₀}
    have hT'_card : Fintype.card T' = Fintype.card T - 1 := by
      have huniq : Fintype.card {x : T // x = a₀} = 1 := Fintype.card_unique
      rw [Fintype.card_subtype_compl, huniq]
    have hbij : ZeroSet.card = (Finset.univ : Finset (T' → F)).card := by
      refine Finset.card_bij (fun v _ (x : T') => v x.val) (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 : ∑ x : T, c x * v₁ x = 0 := (Finset.mem_filter.mp hv₁).right
        have h2 : ∑ x : T, c x * v₂ x = 0 := (Finset.mem_filter.mp hv₂).right
        ext x
        by_cases hx : x = a₀
        · subst hx
          have hsum1 : ∑ y ∈ Finset.univ.erase x, c y * v₁ y =
              ∑ y ∈ Finset.univ.erase x, c y * v₂ y :=
            Finset.sum_congr rfl (fun y hy => by
              rw [congr_fun heq ⟨y, Finset.ne_of_mem_erase hy⟩])
          have hs1 : c x * v₁ x + ∑ y ∈ Finset.univ.erase x, c y * v₁ y = 0 := by
            rw [Finset.add_sum_erase Finset.univ (fun y => c y * v₁ y) (Finset.mem_univ x)]
            exact h1
          have hs2 : c x * v₂ x + ∑ y ∈ Finset.univ.erase x, c y * v₂ y = 0 := by
            rw [Finset.add_sum_erase Finset.univ (fun y => c y * v₂ y) (Finset.mem_univ x)]
            exact h2
          have hmul : c x * (v₁ x - v₂ x) = 0 := by linear_combination hs1 - hs2 - hsum1
          rcases mul_eq_zero.mp hmul with hc0 | hsub0
          · exact absurd hc0 ha₀
          · exact sub_eq_zero.mp hsub0
        · exact congr_fun heq ⟨x, hx⟩
      · intro g _
        let v : T → F := fun x =>
          if hx : x = a₀ then -(c a₀)⁻¹ * ∑ y : T', c y.val * g y else g ⟨x, hx⟩
        have hv_mem : v ∈ ZeroSet := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
          have hva0 : v a₀ = -(c a₀)⁻¹ * ∑ y : T', c y.val * g y := dite_eq_left rfl
          have hrest : ∑ y ∈ Finset.univ.erase a₀, c y * v y = ∑ y : T', c y.val * g y :=
            Finset.sum_bij (fun y hy => ⟨y, Finset.ne_of_mem_erase hy⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ h => Subtype.mk.inj h)
              (fun y _ => ⟨y.val, Finset.mem_erase.mpr ⟨y.property, Finset.mem_univ _⟩, rfl⟩)
              (fun y hy => by
                dsimp only [v]
                rw [dite_eq_right (Finset.ne_of_mem_erase hy)])
          rw [hva0, hrest]
          field_simp [ha₀]
          ring
        refine ⟨v, hv_mem, funext fun ⟨y, hy⟩ => dite_eq_right hy⟩
    rw [hbij, Finset.card_univ, Fintype.card_fun, hT'_card]
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (T → F))) (p := fun v => ∑ x : T, c x * v x = 0)
  rw [Finset.card_univ, Fintype.card_fun] at hcompl
  have hT_pos : 1 ≤ Fintype.card T := Fintype.card_pos_iff.mpr ⟨a₀⟩
  have hpow : (Fintype.card F) ^ (Fintype.card T) =
      Fintype.card F * (Fintype.card F) ^ (Fintype.card T - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hT_pos, pow_succ']
  change ZeroSet.card + (Finset.univ.filter (fun v : T → F => ∑ x : T, c x * v x ≠ 0)).card = _
    at hcompl
  rw [hZero_card, hpow] at hcompl
  have hmul_sub : (Fintype.card F - 1) * (Fintype.card F) ^ (Fintype.card T - 1) +
      (Fintype.card F) ^ (Fintype.card T - 1) =
      Fintype.card F * (Fintype.card F) ^ (Fintype.card T - 1) := by
    have hq1 : 1 ≤ Fintype.card F := Fintype.card_pos
    rw [← add_one_mul, Nat.sub_add_cancel hq1]
  omega

/-- Ambient coordinate space of the `t`-subset incidence code over `F`: pairs `(T, v)` where
`T ⊆ F` has cardinality `t` and `v : T → F`. -/
private abbrev IncidenceDom (F : Type) (t : ℕ) :=
  Σ (T : {s : Finset F // s.card = t}), ({x : F // x ∈ T.val} → F)

private lemma card_incidenceDom {F : Type} [Fintype F] [DecidableEq F] (t : ℕ) :
    Fintype.card (IncidenceDom F t) = Nat.choose (Fintype.card F) t * (Fintype.card F) ^ t := by
  simp only [IncidenceDom, Fintype.card_sigma]
  have hfiber : ∀ T : {s : Finset F // s.card = t},
      Fintype.card ({x : F // x ∈ T.val} → F) = (Fintype.card F) ^ t := fun T => by
    rw [Fintype.card_fun, Fintype.card_coe, T.property]
  rw [Finset.sum_congr rfl (fun T _ => hfiber T), Finset.sum_const, Finset.card_univ,
    Fintype.card_finset_len, smul_eq_mul]

private lemma card_incidenceSet_hit {F : Type} [Fintype F] [DecidableEq F] (t : ℕ) (K : Finset F) :
    ((Finset.univ : Finset {s : Finset F // s.card = t}).filter
      (fun T => ¬ Disjoint T.val K)).card =
      Nat.choose (Fintype.card F) t - Nat.choose (Fintype.card F - K.card) t := by
  classical
  let DisjT := (Finset.univ : Finset {s : Finset F // s.card = t}).filter
    (fun T => Disjoint T.val K)
  have hDisjT_card : DisjT.card = Nat.choose (Fintype.card F - K.card) t := by
    have hbij : DisjT.card = ((Kᶜ).powersetCard t).card := by
      refine Finset.card_bij (fun T _ => T.val)
        (fun T hT => Finset.mem_powersetCard.mpr
          ⟨fun _ hx =>
            Finset.mem_compl.mpr (Finset.disjoint_left.mp (Finset.mem_filter.mp hT).2 hx),
            T.property⟩)
        (fun _ _ _ _ h => Subtype.ext h) ?_
      intro s hs
      rcases Finset.mem_powersetCard.mp hs with ⟨hsub, hcard⟩
      exact ⟨⟨s, hcard⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.disjoint_left.mpr (fun _ hx => Finset.mem_compl.mp (hsub hx))⟩, rfl⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_compl]
  have hcompl := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset {s : Finset F // s.card = t})) (p := fun T => Disjoint T.val K)
  rw [Finset.card_univ, Fintype.card_finset_len] at hcompl
  change DisjT.card + _ = _ at hcompl
  rw [hDisjT_card] at hcompl
  omega

private lemma incidence_weight_ratio {q t s : ℕ} (ht : 1 ≤ t) (htq : t ≤ q) :
    (((Nat.choose q t - Nat.choose (q - s) t) * ((q - 1) * q ^ (t - 1)) : ℕ) : ℝ) /
      ((Nat.choose q t * q ^ t : ℕ) : ℝ) =
      (1 - 1 / (q : ℝ)) * (1 - (Nat.choose (q - s) t : ℝ) / (Nat.choose q t : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hchoose_pos : (0 : ℝ) < (Nat.choose q t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htq)
  have hch_le : Nat.choose (q - s) t ≤ Nat.choose q t := Nat.choose_le_choose t (Nat.sub_le q s)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hch_le,
    Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Nat.cast_pow, Nat.cast_pow]
  have hpow : (q : ℝ) ^ t = (q : ℝ) * (q : ℝ) ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ']
  rw [hpow]
  have hqt_ne : (q : ℝ) ^ (t - 1) ≠ 0 := (pow_pos hq_pos _).ne'
  field_simp [hq_pos.ne', hchoose_pos.ne', hqt_ne]

private lemma incidence_weight_ratio_mono {q t a b : ℕ} (ht : 1 ≤ t) (htq : t ≤ q) (hab : a ≤ b) :
    (1 - 1 / (q : ℝ)) * (1 - (Nat.choose (q - a) t : ℝ) / (Nat.choose q t : ℝ)) ≤
      (1 - 1 / (q : ℝ)) * (1 - (Nat.choose (q - b) t : ℝ) / (Nat.choose q t : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hchoose_pos : (0 : ℝ) < (Nat.choose q t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htq)
  refine mul_le_mul_of_nonneg_left ?_ (by
    have : (1 : ℝ) / q ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast (by omega : 1 ≤ q))
    linarith)
  have hch : Nat.choose (q - b) t ≤ Nat.choose (q - a) t := Nat.choose_le_choose t (by omega)
  have hdiv : (Nat.choose (q - b) t : ℝ) / (Nat.choose q t : ℝ) ≤
      (Nat.choose (q - a) t : ℝ) / (Nat.choose q t : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hch) hchoose_pos.le
  linarith

private lemma incidenceMap_add {F : Type} [Field F] (t : ℕ) (μ₁ μ₂ : F → F) :
    (fun p : IncidenceDom F t => ∑ x : {x : F // x ∈ p.1.val}, (μ₁ + μ₂) x.val * p.2 x) =
      (fun p => ∑ x : {x : F // x ∈ p.1.val}, μ₁ x.val * p.2 x) +
      (fun p => ∑ x : {x : F // x ∈ p.1.val}, μ₂ x.val * p.2 x) := by
  ext ⟨T, v⟩
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma incidenceMap_smul {F : Type} [Field F] (t : ℕ) (a : F) (μ : F → F) :
    (fun p : IncidenceDom F t => ∑ x : {x : F // x ∈ p.1.val}, (a • μ) x.val * p.2 x) =
      a • (fun p => ∑ x : {x : F // x ∈ p.1.val}, μ x.val * p.2 x) := by
  ext ⟨T, v⟩
  simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Linear evaluation map sending a field-weight function `μ : F → F` to the incidence codeword
`⟨T, v⟩ ↦ ∑_{x ∈ T} μ(x) v(x)`. -/
private def incidenceMap (F : Type) [Field F] (t : ℕ) : (F → F) →ₗ[F] (IncidenceDom F t → F) where
  toFun := fun μ p => ∑ x : {x : F // x ∈ p.1.val}, μ x.val * p.2 x
  map_add' := incidenceMap_add t
  map_smul' := incidenceMap_smul t

/-- Exact Hamming weight of `incidenceMap F t μ` in terms of the support size of `μ`. -/
private lemma hammingDist_incidenceMap {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (t : ℕ) (μ : F → F) :
    let K := Finset.univ.filter (fun α : F => μ α ≠ 0)
    hammingDist (incidenceMap F t μ) 0 =
      (Nat.choose (Fintype.card F) t - Nat.choose (Fintype.card F - K.card) t) *
        ((Fintype.card F - 1) * (Fintype.card F) ^ (t - 1)) := by
  classical
  intro K
  simp only [hammingDist, Pi.zero_apply, Finset.card_filter]
  rw [Fintype.sum_sigma]
  simp only [← Finset.card_filter]
  let HitT := (Finset.univ : Finset {s : Finset F // s.card = t}).filter
    (fun T => ¬ Disjoint T.val K)
  have hT_fiber : ∀ T : {s : Finset F // s.card = t},
      (Finset.univ.filter (fun v : {x : F // x ∈ T.val} → F =>
        incidenceMap F t μ ⟨T, v⟩ ≠ 0)).card =
      if T ∈ HitT then (Fintype.card F - 1) * (Fintype.card F) ^ (t - 1) else 0 := by
    intro T
    by_cases hhit : T ∈ HitT
    · simp only [hhit, ↓reduceIte, incidenceMap, LinearMap.coe_mk, AddHom.coe_mk]
      rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hhit).right with ⟨α₀, hα₀T, hα₀K⟩
      have hc := card_linear_form_ne_zero (fun x : {x : F // x ∈ T.val} => μ x.val)
        ⟨α₀, hα₀T⟩ (Finset.mem_filter.mp hα₀K).right
      rwa [Fintype.card_coe, T.property] at hc
    · simp only [hhit, ↓reduceIte, incidenceMap, LinearMap.coe_mk, AddHom.coe_mk]
      have hdisj : Disjoint T.val K := by
        by_contra hnd
        exact hhit (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      push Not
      refine Finset.sum_eq_zero (fun x _ => ?_)
      have hx0 : μ x.val = 0 := by
        by_contra hne
        exact Finset.disjoint_left.mp hdisj x.property
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hx0, zero_mul]
  rw [Finset.sum_congr rfl (fun T _ => hT_fiber T), Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, smul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter,
    card_incidenceSet_hit t K]

private lemma rsPerp_zero {F : Type} [Field F] [Fintype F] (r : ℕ) (j : Fin (r + 1)) :
    ∑ α : F, (0 : F → F) α * α ^ (j : ℕ) = 0 := by
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]

private lemma rsPerp_add {F : Type} [Field F] [Fintype F] {r : ℕ} {a b : F → F}
    (ha : ∀ j : Fin (r + 1), ∑ α : F, a α * α ^ (j : ℕ) = 0)
    (hb : ∀ j : Fin (r + 1), ∑ α : F, b α * α ^ (j : ℕ) = 0) (j : Fin (r + 1)) :
    ∑ α : F, (a + b) α * α ^ (j : ℕ) = 0 := by
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, ha j, hb j, add_zero]

private lemma rsPerp_smul {F : Type} [Field F] [Fintype F] {r : ℕ} (c : F) {a : F → F}
    (ha : ∀ j : Fin (r + 1), ∑ α : F, a α * α ^ (j : ℕ) = 0) (j : Fin (r + 1)) :
    ∑ α : F, (c • a) α * α ^ (j : ℕ) = 0 := by
  simp only [Pi.smul_apply, smul_eq_mul]
  have hsm : ∑ α : F, (c * a α) * α ^ (j : ℕ) = c * ∑ α : F, a α * α ^ (j : ℕ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [hsm, ha j, mul_zero]

/-- Dual of the degree-`≤ r` Reed–Solomon code over `F`: functions `μ : F → F` orthogonal to all
monomials `α ↦ α^j` for `j ≤ r`. -/
private def rsPerp (F : Type) [Field F] [Fintype F] (r : ℕ) : Submodule F (F → F) where
  carrier := {μ | ∀ j : Fin (r + 1), ∑ α : F, μ α * α ^ (j : ℕ) = 0}
  zero_mem' := rsPerp_zero r
  add_mem' := fun ha hb => rsPerp_add ha hb
  smul_mem' := fun c _ ha => rsPerp_smul c ha

/-- Every nonzero vector `μ ∈ rsPerp F r` has support cardinality at least `r + 2`. -/
private lemma rsPerp_min_support {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} {μ : F → F} (hμ : μ ∈ rsPerp F r) (hne : μ ≠ 0) :
    r + 2 ≤ (Finset.univ.filter (fun α : F => μ α ≠ 0)).card := by
  set K := Finset.univ.filter (fun α : F => μ α ≠ 0)
  by_contra hlt
  push Not at hlt
  have hKne : K.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext α
    by_contra hα
    have hmem : α ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩
    rw [hemp] at hmem
    exact Finset.notMem_empty _ hmem
  rcases hKne with ⟨α₀, hα₀K⟩
  let P : Polynomial F := ∏ β ∈ K.erase α₀, (Polynomial.X - Polynomial.C β)
  have hP_deg : P.natDegree ≤ r := by
    have hdeg := Polynomial.natDegree_prod_of_monic (K.erase α₀)
      (fun β => Polynomial.X - Polynomial.C β) (fun β _ => Polynomial.monic_X_sub_C β)
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one] at hdeg
    rw [show P.natDegree = (K.erase α₀).card from hdeg, Finset.card_erase_of_mem hα₀K]
    omega
  have hsum0 : ∑ α : F, μ α * P.eval α = 0 := by
    rw [show (∑ α : F, μ α * P.eval α) = ∑ α : F, μ α * P.eval (id α) from rfl,
      sum_mul_poly_eval_eq_sum_coeff (k := r + 1) μ id P (Nat.lt_succ_of_le hP_deg)]
    exact Finset.sum_eq_zero (fun j _ => by simp only [id_eq, hμ j, mul_zero])
  have hsum_single : ∑ α : F, μ α * P.eval α = μ α₀ * P.eval α₀ := by
    refine Finset.sum_eq_single α₀ (fun α _ hαne => ?_) (fun h => absurd (Finset.mem_univ _) h)
    by_cases hαK : α ∈ K
    · have hPα : P.eval α = 0 := by
        simp only [P, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hαne, hαK⟩)
          (by simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])
      rw [hPα, mul_zero]
    · have hμα : μ α = 0 := by
        by_contra hnz
        exact hαK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      rw [hμα, zero_mul]
  have hPα₀_ne : P.eval α₀ ≠ 0 := by
    simp only [P, Polynomial.eval_prod]
    rw [Finset.prod_ne_zero_iff]
    intro β hβ
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase hβ).symm
  exact mul_ne_zero (Finset.mem_filter.mp hα₀K).right hPα₀_ne (hsum_single ▸ hsum0)

/-- Constructive minimum-support witness `μ₀ ∈ rsPerp F r` whose exact support is any given
`(r + 2)`-element subset `S₀ ⊆ F`. -/
private lemma rsPerp_min_support_witness {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} {S₀ : Finset F} (hS₀ : S₀.card = r + 2) :
    ∃ μ₀ ∈ rsPerp F r, Finset.univ.filter (fun α : F => μ₀ α ≠ 0) = S₀ := by
  obtain ⟨αstar, hαstar⟩ := Finset.card_pos.mp (by omega : 0 < S₀.card)
  let R₀ := S₀.erase αstar
  have hR₀_card : R₀.card = r + 1 := by
    rw [Finset.card_erase_of_mem hαstar, hS₀]
    omega
  let μ₀ : F → F := fun α =>
    if α = αstar then -1
    else if α ∈ R₀ then (Lagrange.basis R₀ id α).eval αstar
    else 0
  have hμ₀_mem : μ₀ ∈ rsPerp F r := by
    intro j
    have hXj_deg : (Polynomial.X ^ (j : ℕ) : Polynomial F).degree < R₀.card := by
      rw [hR₀_card]
      exact lt_of_le_of_lt (Polynomial.degree_X_pow_le _) (WithBot.coe_lt_coe.mpr j.isLt)
    have hRsum : ∑ α ∈ R₀, (Lagrange.basis R₀ id α).eval αstar * α ^ (j : ℕ) = αstar ^ (j : ℕ) := by
      simpa only [Polynomial.eval_pow, Polynomial.eval_X, id_eq] using
        (Lagrange.eval_eq_sum_eval_basis_mul_eval (s := R₀) (v := id) (Set.injOn_id _) hXj_deg
          αstar).symm
    have hsum_eq : ∑ α : F, μ₀ α * α ^ (j : ℕ) =
        -(αstar ^ (j : ℕ)) + ∑ α ∈ R₀, (Lagrange.basis R₀ id α).eval αstar * α ^ (j : ℕ) := by
      rw [← Finset.sum_subset (Finset.subset_univ S₀)]
      · rw [← Finset.add_sum_erase _ _ hαstar, show μ₀ αstar = -1 from ite_eq_left rfl, neg_one_mul]
        congr 1
        refine Finset.sum_congr rfl (fun α hα => ?_)
        simp only [μ₀, ite_eq_right (Finset.ne_of_mem_erase hα), ite_eq_left hα]
      · intro α _ hαS
        have hne : α ≠ αstar := fun h => hαS (h ▸ hαstar)
        have hnotR : α ∉ R₀ := fun h => hαS (Finset.mem_of_mem_erase h)
        simp only [μ₀, ite_eq_right hne, ite_eq_right hnotR, zero_mul]
    rw [hsum_eq, hRsum, neg_add_cancel]
  refine ⟨μ₀, hμ₀_mem, ?_⟩
  ext α
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, μ₀]
  by_cases h1 : α = αstar
  · subst h1
    rw [ite_eq_left rfl]
    exact iff_of_true (neg_ne_zero.mpr one_ne_zero) hαstar
  · by_cases h2 : α ∈ R₀
    · rw [ite_eq_right h1, ite_eq_left h2]
      refine iff_of_true ?_ (Finset.mem_of_mem_erase h2)
      exact Lagrange.eval_basis_ne_zero (Set.injOn_id _) h2 (fun _ hβ _ =>
        (Finset.ne_of_mem_erase hβ).symm)
    · rw [ite_eq_right h1, ite_eq_right h2]
      exact iff_of_false (not_not.mpr rfl) (fun hS => h2 (Finset.mem_erase.mpr ⟨h1, hS⟩))

/-- Every point `curveEval u β` along the biorthogonal incidence curve lies within relative
Hamming distance `(1 - 1/q)(t / q)` of `(rsPerp F r).map (incidenceMap F t)`. -/
private lemma incidenceCode_curve_proximity {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {r t : ℕ} (ht : 1 ≤ t) (htq : t ≤ Fintype.card F)
    (w_u : Fin (r + 1) → F → F)
    (hw_orth : ∀ s j : Fin (r + 1), ∑ α : F, w_u s α * α ^ (j : ℕ) = if s = j then 1 else 0)
    (β : F) :
    ∃ c ∈ (rsPerp F r).map (incidenceMap F t),
      (hammingDist (curveEval (fun s => incidenceMap F t (w_u s)) β) c : ℝ) /
          (Fintype.card (IncidenceDom F t) : ℝ) ≤
        (1 - 1 / (Fintype.card F : ℝ)) * ((t : ℝ) / (Fintype.card F : ℝ)) := by
  classical
  set q := Fintype.card F
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hchoose_pos : (0 : ℝ) < (Nat.choose q t : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos htq)
  let δ_β : F → F := fun α => if α = β then 1 else 0
  let μ_β : F → F := fun α => (∑ s : Fin (r + 1), β ^ (s : ℕ) * w_u s α) - δ_β α
  have hμ_β_mem : μ_β ∈ rsPerp F r := by
    intro j
    simp only [μ_β, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ α : F, (∑ s : Fin (r + 1), β ^ (s : ℕ) * w_u s α) * α ^ (j : ℕ) = β ^ (j : ℕ) := by
      calc ∑ α : F, (∑ s : Fin (r + 1), β ^ (s : ℕ) * w_u s α) * α ^ (j : ℕ)
          = ∑ α : F, ∑ s : Fin (r + 1), β ^ (s : ℕ) * (w_u s α * α ^ (j : ℕ)) := by
            refine Finset.sum_congr rfl (fun α _ => ?_)
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = ∑ s : Fin (r + 1), β ^ (s : ℕ) * ∑ α : F, w_u s α * α ^ (j : ℕ) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.mul_sum])
        _ = ∑ s : Fin (r + 1), β ^ (s : ℕ) * (if s = j then 1 else 0) :=
            Finset.sum_congr rfl (fun s _ => by rw [hw_orth s j])
        _ = β ^ (j : ℕ) := by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : ∑ α : F, δ_β α * α ^ (j : ℕ) = β ^ (j : ℕ) := by
      simp only [δ_β, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1, h2, sub_self]
  refine ⟨incidenceMap F t μ_β, Submodule.mem_map_of_mem hμ_β_mem, ?_⟩
  have hdiff_eq : curveEval (fun s => incidenceMap F t (w_u s)) β - incidenceMap F t μ_β =
      incidenceMap F t δ_β := by
    have hcurve_eq : curveEval (fun s => incidenceMap F t (w_u s)) β =
        incidenceMap F t (fun α => ∑ s : Fin (r + 1), β ^ (s : ℕ) * w_u s α) := by
      ext ⟨T, v⟩
      simp only [curveEval, incidenceMap, LinearMap.coe_mk, AddHom.coe_mk]
      calc ∑ s : Fin (r + 1), β ^ (s : ℕ) * ∑ x : {x : F // x ∈ T.val}, w_u s x.val * v x
          = ∑ s : Fin (r + 1), ∑ x : {x : F // x ∈ T.val}, (β ^ (s : ℕ) * w_u s x.val) * v x := by
            refine Finset.sum_congr rfl (fun s _ => ?_)
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun _ _ => by ring)
        _ = ∑ x : {x : F // x ∈ T.val}, (∑ s : Fin (r + 1), β ^ (s : ℕ) * w_u s x.val) * v x := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl (fun _ _ => by rw [Finset.sum_mul])
    rw [hcurve_eq, ← map_sub]
    congr 1
    ext α
    simp only [Pi.sub_apply, μ_β, sub_sub_cancel]
  have hhd : hammingDist (curveEval (fun s => incidenceMap F t (w_u s)) β) (incidenceMap F t μ_β) =
      hammingDist (incidenceMap F t δ_β) 0 := by
    rw [← hdiff_eq, hammingDist_zero_right, Cslib.ForMathlib.hammingNorm_sub]
  have hsupp_δ : Finset.univ.filter (fun α : F => δ_β α ≠ 0) = {β} := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, δ_β]
    by_cases h : α = β
    · subst h
      rw [ite_eq_left rfl]
      exact iff_of_true one_ne_zero rfl
    · rw [ite_eq_right h]
      exact iff_of_false (not_not.mpr rfl) h
  rw [hhd, hammingDist_incidenceMap t δ_β, hsupp_δ, Finset.card_singleton, card_incidenceDom,
    incidence_weight_ratio ht htq]
  have hch_id : 1 - (Nat.choose (q - 1) t : ℝ) / (Nat.choose q t : ℝ) = (t : ℝ) / (q : ℝ) := by
    have hpascal := Nat.choose_eq_choose_pred_add (by omega : 0 < q) ht
    have hnat : q * Nat.choose (q - 1) t = (q - t) * Nat.choose q t := by
      have habs := Nat.add_one_mul_choose_eq (q - 1) (t - 1)
      rw [show (q - 1) + 1 = q by omega, show (t - 1) + 1 = t by omega] at habs
      have h3 : q * Nat.choose q t =
          q * Nat.choose (q - 1) (t - 1) + q * Nat.choose (q - 1) t := by
        rw [← mul_add, ← hpascal]
      have h4 : (q - t) * Nat.choose q t + t * Nat.choose q t = q * Nat.choose q t := by
        rw [← add_mul, Nat.sub_add_cancel htq]
      nlinarith
    have hreal : (q : ℝ) * (Nat.choose (q - 1) t : ℝ) =
        ((q : ℝ) - (t : ℝ)) * (Nat.choose q t : ℝ) := by
      rw [← Nat.cast_sub htq]
      exact_mod_cast hnat
    field_simp [hq_pos.ne', hchoose_pos.ne']
    linarith
  rw [hch_id]

/-- Any family `w_tilde : Fin (r + 1) → F → F` biorthogonal to the first `r + 1` monomials
`1, α, …, α^r` must have joint support of cardinality at least `r + 1`. -/
private lemma biorthog_support_card_ge {F : Type} [Field F] [Fintype F] [DecidableEq F] {r : ℕ}
    (w_tilde : Fin (r + 1) → F → F)
    (hwt_orth : ∀ s j : Fin (r + 1), ∑ α : F, w_tilde s α * α ^ (j : ℕ) = if s = j then 1 else 0) :
    r + 1 ≤ (Finset.univ.filter (fun α : F => ∃ s : Fin (r + 1), w_tilde s α ≠ 0)).card := by
  set K := Finset.univ.filter (fun α : F => ∃ s : Fin (r + 1), w_tilde s α ≠ 0)
  by_contra hlt
  push Not at hlt
  let P : Polynomial F := ∏ α ∈ K, (Polynomial.X - Polynomial.C α)
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun α _ => Polynomial.monic_X_sub_C α)
  have hP_deg : P.natDegree = K.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun α _ => Polynomial.monic_X_sub_C α)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have hP_coeff0 : ∀ s : Fin (r + 1), P.coeff (s : ℕ) = 0 := by
    intro s
    have hLHS : ∑ α : F, w_tilde s α * P.eval α = 0 := by
      refine Finset.sum_eq_zero (fun α _ => ?_)
      by_cases hαK : α ∈ K
      · have hPα : P.eval α = 0 := by
          simp only [P, Polynomial.eval_prod]
          exact Finset.prod_eq_zero hαK
            (by simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])
        rw [hPα, mul_zero]
      · have hws0 : w_tilde s α = 0 := by
          by_contra hne
          exact hαK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hne⟩)
        rw [hws0, zero_mul]
    have hRHS : ∑ α : F, w_tilde s α * P.eval α = P.coeff (s : ℕ) := by
      rw [show (∑ α : F, w_tilde s α * P.eval α) = ∑ α : F, w_tilde s α * P.eval (id α) from rfl,
        sum_mul_poly_eval_eq_sum_coeff (k := r + 1) (w_tilde s) id P (by omega)]
      calc ∑ j : Fin (r + 1), P.coeff (j : ℕ) * ∑ α : F, w_tilde s α * α ^ (j : ℕ)
          = ∑ j : Fin (r + 1), P.coeff (j : ℕ) * (if s = j then 1 else 0) :=
            Finset.sum_congr rfl (fun j _ => by rw [hwt_orth s j])
        _ = P.coeff (s : ℕ) := by
            simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact hRHS.symm.trans hLHS
  exact one_ne_zero (hP_monic.coeff_natDegree.symm.trans (hP_coeff0 ⟨P.natDegree, by omega⟩))

/-- Correlated-distance lower bound for the biorthogonal incidence curve against every tuple of
codewords `v : Fin (r + 1) → IncidenceDom F t → F` in `(rsPerp F r).map (incidenceMap F t)`. -/
private lemma incidenceCode_corrDist_lower {F : Type} [Field F] [Fintype F] [DecidableEq F]
    {r t : ℕ} (ht : 1 ≤ t) (htq : t ≤ Fintype.card F)
    (w_u : Fin (r + 1) → F → F)
    (hw_orth : ∀ s j : Fin (r + 1), ∑ α : F, w_u s α * α ^ (j : ℕ) = if s = j then 1 else 0)
    (v : Fin (r + 1) → IncidenceDom F t → F)
    (hvC : ∀ j, v j ∈ (rsPerp F r).map (incidenceMap F t)) :
    (1 - 1 / (Fintype.card F : ℝ)) *
        (1 - ((Nat.choose (Fintype.card F - (r + 1)) t : ℝ) /
              (Nat.choose (Fintype.card F) t : ℝ))) ≤
      ((Finset.univ.filter (fun i : IncidenceDom F t =>
          ∃ j : Fin (r + 1), incidenceMap F t (w_u j) i ≠ v j i)).card : ℝ) /
        (Fintype.card (IncidenceDom F t) : ℝ) := by
  classical
  set q := Fintype.card F
  choose μ_v hμ_v_mem hμ_v_eq using hvC
  let w_tilde : Fin (r + 1) → F → F := fun s α => w_u s α - μ_v s α
  have hdiff_s : ∀ s : Fin (r + 1),
      incidenceMap F t (w_u s) - v s = incidenceMap F t (w_tilde s) := fun s => by
    rw [← hμ_v_eq s, ← map_sub]
    rfl
  have hwt_orth : ∀ s j : Fin (r + 1),
      ∑ α : F, w_tilde s α * α ^ (j : ℕ) = if s = j then 1 else 0 := fun s j => by
    simp only [w_tilde, sub_mul, Finset.sum_sub_distrib, hw_orth s j, hμ_v_mem s j, sub_zero]
  let K := Finset.univ.filter (fun α : F => ∃ s : Fin (r + 1), w_tilde s α ≠ 0)
  have hK_ge : r + 1 ≤ K.card := biorthog_support_card_ge w_tilde hwt_orth
  let HitT := (Finset.univ : Finset {s : Finset F // s.card = t}).filter
    (fun T => ¬ Disjoint T.val K)
  have hdis_lb_nat : (Nat.choose q t - Nat.choose (q - K.card) t) * ((q - 1) * q ^ (t - 1)) ≤
      (Finset.univ.filter (fun p : IncidenceDom F t =>
        ∃ s : Fin (r + 1), incidenceMap F t (w_u s) p ≠ v s p)).card := by
    conv_rhs =>
      rw [Finset.card_filter, Fintype.sum_sigma]
      simp only [← Finset.card_filter]
    calc (Nat.choose q t - Nat.choose (q - K.card) t) * ((q - 1) * q ^ (t - 1))
        = HitT.card * ((q - 1) * q ^ (t - 1)) := by rw [card_incidenceSet_hit t K]
      _ = ∑ _T ∈ HitT, ((q - 1) * q ^ (t - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ T ∈ HitT, (Finset.univ.filter (fun val : {x : F // x ∈ T.val} → F =>
            ∃ s : Fin (r + 1), incidenceMap F t (w_u s) ⟨T, val⟩ ≠ v s ⟨T, val⟩)).card := by
          refine Finset.sum_le_sum (fun T hT => ?_)
          rcases Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hT).right with ⟨α₀, hα₀T, hα₀K⟩
          rcases (Finset.mem_filter.mp hα₀K).right with ⟨s₀, hs₀⟩
          have hc := card_linear_form_ne_zero (fun x : {x : F // x ∈ T.val} => w_tilde s₀ x.val)
            ⟨α₀, hα₀T⟩ hs₀
          rw [Fintype.card_coe, T.property] at hc
          rw [← hc]
          refine Finset.card_le_card (fun val hval => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hval ⊢
          refine ⟨s₀, fun heq => hval ?_⟩
          have h0 : (incidenceMap F t (w_u s₀) - v s₀) ⟨T, val⟩ = 0 := sub_eq_zero.mpr heq
          rw [hdiff_s s₀] at h0
          simpa only [incidenceMap, LinearMap.coe_mk, AddHom.coe_mk] using h0
      _ ≤ ∑ T : {s : Finset F // s.card = t},
            (Finset.univ.filter (fun val : {x : F // x ∈ T.val} → F =>
              ∃ s : Fin (r + 1), incidenceMap F t (w_u s) ⟨T, val⟩ ≠ v s ⟨T, val⟩)).card :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hΩ_pos : (0 : ℝ) < (Fintype.card (IncidenceDom F t) : ℝ) := by
    rw [card_incidenceDom]
    exact Nat.cast_pos.mpr (mul_pos (Nat.choose_pos htq) (pow_pos (by omega) t))
  have hstep1 :
      (1 - 1 / (q : ℝ)) * (1 - (Nat.choose (q - K.card) t : ℝ) / (Nat.choose q t : ℝ)) ≤
        ((Finset.univ.filter (fun p : IncidenceDom F t =>
          ∃ s : Fin (r + 1), incidenceMap F t (w_u s) p ≠ v s p)).card : ℝ) /
          (Fintype.card (IncidenceDom F t) : ℝ) := by
    rw [card_incidenceDom, ← incidence_weight_ratio ht htq]
    have hΩ_pos' : (0 : ℝ) < ((Nat.choose q t * q ^ t : ℕ) : ℝ) := by
      rwa [card_incidenceDom] at hΩ_pos
    exact div_le_div_of_nonneg_right (by exact_mod_cast hdis_lb_nat) hΩ_pos'.le
  exact (incidence_weight_ratio_mono ht htq hK_ge).trans hstep1

/-- **Theorem 8 (Incidence-Code Sharpness of the Degree-`r` Proximity-Gap Phase Transition).**
For every finite field `F` and parameters `r, t ≥ 1` with `t + r + 2 ≤ |F|`, there exists a
finite coordinate space `Ω`, a linear code `C ≤ (Ω → F)`, and a degree-`r` curve `u` whose
relative minimum distance is exactly `(1 - 1/q)(1 - C(q - (r + 2), t) / C(q, t))`, whose every
curve evaluation `curveEval u β` lies within relative distance `(1 - 1/q)(t / q)` of `C`, and
whose joint correlated distance to `C` is at least `(1 - 1/q)(1 - C(q - (r + 1), t) / C(q, t))`. -/
theorem sharpness_incidenceCode_phaseTransition
    (F : Type) [Field F] [Fintype F] [DecidableEq F]
    {r t : ℕ} (_hr : 1 ≤ r) (ht : 1 ≤ t) (htq : t + r + 2 ≤ Fintype.card F) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : DecidableEq Ω)
      (C : Submodule F (Ω → F)) (u : Fin (r + 1) → Ω → F),
      0 < Fintype.card Ω ∧
      (∀ c ∈ C, c ≠ 0 →
        (1 - 1 / (Fintype.card F : ℝ)) *
          (1 - ((Nat.choose (Fintype.card F - (r + 2)) t : ℝ) /
                (Nat.choose (Fintype.card F) t : ℝ))) ≤
          (hammingDist c 0 : ℝ) / (Fintype.card Ω : ℝ)) ∧
      (∃ c ∈ C, c ≠ 0 ∧
        (hammingDist c 0 : ℝ) / (Fintype.card Ω : ℝ) =
          (1 - 1 / (Fintype.card F : ℝ)) *
            (1 - ((Nat.choose (Fintype.card F - (r + 2)) t : ℝ) /
                  (Nat.choose (Fintype.card F) t : ℝ)))) ∧
      (∀ β : F, ∃ c ∈ C,
        (hammingDist (curveEval u β) c : ℝ) / (Fintype.card Ω : ℝ) ≤
          (1 - 1 / (Fintype.card F : ℝ)) * ((t : ℝ) / (Fintype.card F : ℝ))) ∧
      (∀ v : Fin (r + 1) → Ω → F, (∀ j, v j ∈ C) →
        (1 - 1 / (Fintype.card F : ℝ)) *
          (1 - ((Nat.choose (Fintype.card F - (r + 1)) t : ℝ) /
                (Nat.choose (Fintype.card F) t : ℝ))) ≤
          ((Finset.univ.filter (fun i => ∃ j, u j i ≠ v j i)).card : ℝ) /
            (Fintype.card Ω : ℝ)) := by
  classical
  set q := Fintype.card F
  have ht_le_q : t ≤ q := by omega
  have hΩ_pos : 0 < Fintype.card (IncidenceDom F t) := by
    rw [card_incidenceDom]
    exact mul_pos (Nat.choose_pos ht_le_q) (pow_pos (by omega) t)
  have hr2_le : r + 2 ≤ (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    omega
  have hr1_le : r + 1 ≤ (Finset.univ : Finset F).card := by
    rw [Finset.card_univ]
    omega
  obtain ⟨S₀, _, hS₀_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) hr2_le
  obtain ⟨R₀, _, hR₀_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset F)) hr1_le
  let w_u : Fin (r + 1) → F → F := fun s α =>
    if α ∈ R₀ then (Lagrange.basis R₀ id α).coeff (s : ℕ) else 0
  have hw_orth : ∀ s j : Fin (r + 1), ∑ α : F, w_u s α * α ^ (j : ℕ) = if s = j then 1 else 0 := by
    intro s j
    rw [← Finset.sum_subset (Finset.subset_univ R₀)]
    · have h := Lagrange.coeff_eq_sum_coeff_basis_smul_eval (R := F) (s := R₀) (v := id)
        (Set.injOn_id _) (q := Polynomial.X ^ (j : ℕ))
        (lt_of_le_of_lt (Polynomial.natDegree_X_pow_le _) (hR₀_card.symm ▸ j.isLt)) (s : ℕ)
      trans ∑ α ∈ R₀, (Lagrange.basis R₀ id α).coeff (s : ℕ) * α ^ (j : ℕ)
      · exact Finset.sum_congr rfl (fun α hα => by simp only [w_u, ite_eq_left hα])
      · simpa only [Polynomial.coeff_X_pow, Polynomial.eval_pow, Polynomial.eval_X,
          Algebra.algebraMap_self, RingHom.id_apply, id_eq, smul_eq_mul, Fin.ext_iff] using h.symm
    · intro α _ hα
      simp only [w_u, ite_eq_right hα, zero_mul]
  refine ⟨IncidenceDom F t, inferInstance, inferInstance, (rsPerp F r).map (incidenceMap F t),
    fun s => incidenceMap F t (w_u s), hΩ_pos, ?_, ?_,
    fun β => incidenceCode_curve_proximity ht ht_le_q w_u hw_orth β,
    fun v hv => incidenceCode_corrDist_lower ht ht_le_q w_u hw_orth v hv⟩
  · intro c hcC hcne
    rcases hcC with ⟨μ, hμ, rfl⟩
    have hK_ge := rsPerp_min_support hμ (fun h0 => hcne (by rw [h0, map_zero]))
    rw [hammingDist_incidenceMap t μ, card_incidenceDom,
      incidence_weight_ratio ht ht_le_q]
    exact incidence_weight_ratio_mono ht ht_le_q hK_ge
  · obtain ⟨μ₀, hμ₀_mem, hμ₀_supp⟩ := rsPerp_min_support_witness hS₀_card
    have hwt0 : hammingDist (incidenceMap F t μ₀) 0 =
        (Nat.choose q t - Nat.choose (q - (r + 2)) t) * ((q - 1) * q ^ (t - 1)) := by
      have h := hammingDist_incidenceMap t μ₀
      dsimp only at h
      rwa [hμ₀_supp, hS₀_card] at h
    have hΦμ₀_ne : incidenceMap F t μ₀ ≠ 0 := by
      intro h0
      rw [h0, hammingDist_self] at hwt0
      have hpascal := Nat.choose_eq_choose_pred_add (by omega : 0 < q) ht
      have hlt_ch : Nat.choose (q - (r + 2)) t < Nat.choose q t := by
        have hpos : 0 < Nat.choose (q - 1) (t - 1) := Nat.choose_pos (by omega)
        have hle : Nat.choose (q - (r + 2)) t ≤ Nat.choose (q - 1) t :=
          Nat.choose_le_choose t (by omega)
        omega
      have hpos_prod :
          0 < (Nat.choose q t - Nat.choose (q - (r + 2)) t) * ((q - 1) * q ^ (t - 1)) :=
        mul_pos (Nat.sub_pos_of_lt hlt_ch) (mul_pos (by omega) (pow_pos (by omega) _))
      omega
    refine ⟨incidenceMap F t μ₀, Submodule.mem_map_of_mem hμ₀_mem, hΦμ₀_ne, ?_⟩
    rw [hwt0, card_incidenceDom, incidence_weight_ratio ht ht_le_q]

end Cslib.Code.LinearCodeIOPP
