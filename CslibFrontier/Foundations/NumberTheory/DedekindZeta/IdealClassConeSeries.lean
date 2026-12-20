/-
Copyright (c) 2026 The FLT Project, Axiom Math, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project, Axiom Math, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.IdealElementDecomposition
public import Mathlib.NumberTheory.LSeries.Basic
public import Mathlib.NumberTheory.NumberField.DedekindZeta

import CslibFrontier.Foundations.NumberTheory.DedekindZeta.IdealNormSeries
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# Ideal-class and fundamental-cone Dirichlet series

Connects the Dedekind zeta function `NumberField.dedekindZeta K s` (on `1 < s.re`) to the ideal
class partial zeta functions `partialDedekindZeta K C s` and the torsion-multiplicity-weighted
fundamental-cone zeta series `fundamentalConeZeta K J s` over `idealSet K J`
([Hecke1917Zeta, §3, pp. 84–86]).

Adapted from `AxiomMath/DedekindZetaZeroFree`
(`https://github.com/AxiomMath/DedekindZetaZeroFree`, commit
`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, Apache 2.0, `LFunctions.Dedekind.IdealClassConeSeries`,
itself derived from `LeanPool/lean-pool` commit `68aa6ee63d20ad76bcc15f595adfc72949991f06`),
reusing `CslibFrontier.Foundations.NumberTheory.DedekindZeta.IdealNormSeries` and
`CslibFrontier.Foundations.NumberTheory.NumberFieldTheta.IdealElementDecomposition`.

## Main definitions

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.principalIdealNormCount` and
  `Cslib.ForMathlib.NumberTheory.DedekindZeta.fundamentalConeNormCount`: principal-ideal and
  fundamental-cone element counts at a given norm.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.principalIdealZeta`,
  `Cslib.ForMathlib.NumberTheory.DedekindZeta.fundamentalConeZeta`, and
  `Cslib.ForMathlib.NumberTheory.DedekindZeta.partialDedekindZeta`: the corresponding Dirichlet
  `LSeries`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.inverseClassIdealRepresentative`: chosen nonzero
  integral ideal representative of `C⁻¹` for each `C : ClassGroup (𝓞 K)`.

## Main results

* `Cslib.ForMathlib.NumberTheory.DedekindZeta.fundamentalConeNormCount_eq_torsion_mul`:
  `|idealSet K J|_n = principalIdealNormCount K J n * torsionOrder K`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.hasSum_idealSet_inverseNormPower`:
  `HasSum (fun a ↦ (idealSetIntNorm K J a : ℂ) ^ (-s)) (fundamentalConeZeta K J s)` for `1 < s.re`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.hasSum_partialDedekindZeta`:
  `HasSum` over nonzero integral ideals in class `C` for `1 < s.re`.
* `partialDedekindZeta_eq_normalized_fundamentalConeZeta`: expresses `partialDedekindZeta`
  via `fundamentalConeZeta`.
* `Cslib.ForMathlib.NumberTheory.DedekindZeta.sum_partialDedekindZeta`:
  `∑ C, partialDedekindZeta K C s = NumberField.dedekindZeta K s` for `1 < s.re`.

## References

* E. Hecke, *Über die Zetafunktion beliebiger algebraischer Zahlkörper* [Hecke1917Zeta], §3,
  pp. 84–86.
-/

public section

noncomputable section

open Ideal IsDedekindDomain NumberField NumberField.Units Submodule
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open Cslib.ForMathlib.NumberTheory.NumberFieldTheta
open scoped nonZeroDivisors

namespace Cslib.ForMathlib.NumberTheory.DedekindZeta

variable (K : Type*) [Field K] [NumberField K]

/-- Number of nonzero principal ideals divisible by `J` of absolute norm `n`. -/
@[expose] def principalIdealNormCount (J : (Ideal (𝓞 K))⁰) (n : ℕ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ //
    (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧ absNorm (I : Ideal (𝓞 K)) = n}

/-- Number of elements of `idealSet K J` of canonical-embedding norm `n`. -/
@[expose] def fundamentalConeNormCount (J : (Ideal (𝓞 K))⁰) (n : ℕ) : ℕ :=
  Nat.card {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) = n}

private def classIdealNormCount (C : ClassGroup (𝓞 K)) (n : ℕ) : ℕ :=
  Nat.card {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) = n}

/-- Dirichlet series of nonzero principal ideals divisible by `J`. -/
@[expose] def principalIdealZeta (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (principalIdealNormCount K J n : ℂ)) s

/-- Dirichlet series of `idealSet K J` elements weighted by `torsionOrder K`. -/
@[expose] def fundamentalConeZeta (J : (Ideal (𝓞 K))⁰) (s : ℂ) : ℂ :=
  LSeries (fun n ↦ (fundamentalConeNormCount K J n : ℂ)) s

/-- Partial Dedekind zeta function of ideal class `C` ([Hecke1917Zeta, §3, p. 84]). -/
@[expose] def partialDedekindZeta (C : ClassGroup (𝓞 K)) (s : ℂ) : ℂ :=
  LSeries (fun n ↦
    (Nat.card {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C ∧ absNorm (I : Ideal (𝓞 K)) = n} :
      ℂ)) s

/-- Each norm fiber of `idealSet K J` has size `principalIdealNormCount K J n * torsionOrder K`.
-/
theorem fundamentalConeNormCount_eq_torsion_mul (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    fundamentalConeNormCount K J n = principalIdealNormCount K J n * torsionOrder K := by
  classical
  rw [fundamentalConeNormCount, principalIdealNormCount, torsionOrder, ← Nat.card_prod]
  exact Nat.card_congr (idealSetEquivNorm K J n)

private theorem hasSum_fiber_inversePower {α : Type*} (ν : α → ℕ) (hν : ∀ x, ν x ≠ 0)
    (hfin : ∀ n, Finite {x : α // ν x = n}) {s : ℂ}
    (hs : Summable (fun x : α ↦ ‖(ν x : ℂ) ^ (-s)‖)) :
    LSeriesSummable (fun n ↦ (Nat.card {x : α // ν x = n} : ℂ)) s ∧
      HasSum (fun x : α ↦ (ν x : ℂ) ^ (-s))
        (LSeries (fun n ↦ (Nat.card {x : α // ν x = n} : ℂ)) s) := by
  let e := Equiv.sigmaFiberEquiv ν
  have hsum : Summable (fun p : Σ n, {x : α // ν x = n} ↦ (ν p.snd.val : ℂ) ^ (-s)) :=
    hs.of_norm.comp_injective e.injective
  have hnorm : Summable (fun p : Σ n, {x : α // ν x = n} ↦ ‖(ν p.snd.val : ℂ) ^ (-s)‖) :=
    hs.comp_injective e.injective
  have hterm (n : ℕ) : HasSum (fun x : {x : α // ν x = n} ↦ (ν x.val : ℂ) ^ (-s))
      (LSeries.term (fun m ↦ (Nat.card {x : α // ν x = m} : ℂ)) s n) := by
    have := hfin n
    let : Fintype {x : α // ν x = n} := Fintype.ofFinite _
    convert hasSum_fintype (fun x : {x : α // ν x = n} ↦ (ν x.val : ℂ) ^ (-s)) using 1
    rcases eq_or_ne n 0 with rfl | hn
    · rw [LSeries.term_zero, eq_comm]
      exact Finset.sum_eq_zero fun x _ ↦ absurd x.property (hν x.val)
    · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
        Finset.sum_congr rfl fun x _ ↦ by rw [x.property], Finset.sum_const, nsmul_eq_mul,
        Nat.card_eq_fintype_card, Finset.card_univ]
  have hls : LSeriesSummable (fun n ↦ (Nat.card {x : α // ν x = n} : ℂ)) s := by
    rw [LSeriesSummable, ← summable_norm_iff]
    refine (hnorm.sigma' (fun n ↦ have := hfin n; Summable.of_finite)).congr fun n ↦ ?_
    have := hfin n
    let : Fintype {x : α // ν x = n} := Fintype.ofFinite _
    rcases eq_or_ne n 0 with rfl | hn
    · rw [LSeries.term_zero, norm_zero, tsum_fintype]
      exact Finset.sum_eq_zero fun (x : {x : α // ν x = 0}) _ ↦ absurd x.property (hν x.val)
    · have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hterm_norm : ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
      rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast, hterm_norm, tsum_fintype]
      calc ∑ x : {x : α // ν x = n}, ‖(ν x.val : ℂ) ^ (-s)‖
          = ∑ _x : {x : α // ν x = n}, (n : ℝ) ^ (-s.re) :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [x.property, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0,
                Complex.neg_re]
        _ = (Nat.card {x : α // ν x = n} : ℝ) / (n : ℝ) ^ s.re := by
            rw [Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card, Finset.card_univ,
              Real.rpow_neg hn0.le, div_eq_mul_inv]
  refine ⟨hls, e.hasSum_iff.mp ?_⟩
  have heq : (∑' p : Σ n, {x : α // ν x = n}, (ν p.snd.val : ℂ) ^ (-s)) =
      LSeries (fun n ↦ (Nat.card {x : α // ν x = n} : ℂ)) s := by
    rw [hsum.tsum_sigma' (fun n ↦ have := hfin n; Summable.of_finite),
      tsum_congr fun n ↦ (hterm n).tsum_eq]
    rfl
  exact heq ▸ hsum.hasSum

private lemma finite_idealAbsNorm_fiber {P : (Ideal (𝓞 K))⁰ → Prop} (n : ℕ) :
    Finite {I : {I : (Ideal (𝓞 K))⁰ // P I} // absNorm (I.val : Ideal (𝓞 K)) = n} := by
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  let f : {I : {I : (Ideal (𝓞 K))⁰ // P I} // absNorm (I.val : Ideal (𝓞 K)) = n} →
      {I : Ideal (𝓞 K) // absNorm I = n} := fun I ↦ ⟨I.val.val.val, I.property⟩
  exact Finite.of_injective f fun _ _ h ↦ by grind

private lemma summable_norm_subtype_ideal {P : (Ideal (𝓞 K))⁰ → Prop}
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun I : {I : (Ideal (𝓞 K))⁰ // P I} ↦
      ‖(absNorm (I.val : Ideal (𝓞 K)) : ℂ) ^ (-s)‖) :=
  (summable_norm_idealAbsNorm_cpow K hs).comp_injective fun _ _ h ↦ by grind

private theorem hasSum_subtype_ideal {P : (Ideal (𝓞 K))⁰ → Prop} {N : ℕ → ℕ}
    (hN : ∀ n, Nat.card {I : (Ideal (𝓞 K))⁰ // P I ∧ absNorm (I : Ideal (𝓞 K)) = n} = N n)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : {I : (Ideal (𝓞 K))⁰ // P I} ↦ (absNorm (I.val : Ideal (𝓞 K)) : ℂ) ^ (-s))
      (LSeries (fun n ↦ (N n : ℂ)) s) := by
  have h := (hasSum_fiber_inversePower (fun I : {I : (Ideal (𝓞 K))⁰ // P I} ↦
    absNorm (I.val : Ideal (𝓞 K))) (fun I ↦ absNorm_ne_zero_of_nonZeroDivisors I.val)
    (finite_idealAbsNorm_fiber K) (summable_norm_subtype_ideal K hs)).right
  rwa [LSeries_congr (fun {n} _ ↦ congrArg Nat.cast <| (Nat.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter P (fun I ↦ absNorm (I : Ideal (𝓞 K)) = n))).trans
    (hN n)) s] at h

private theorem hasSum_principalIdealAbove (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} ↦
      (absNorm (I.val : Ideal (𝓞 K)) : ℂ) ^ (-s)) (principalIdealZeta K J s) :=
  hasSum_subtype_ideal K (fun _ ↦ Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ and_assoc)) hs

private theorem lSeriesSummable_classIdealNormCount (C : ClassGroup (𝓞 K))
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n ↦ (classIdealNormCount K C n : ℂ)) s := by
  have h := (hasSum_fiber_inversePower (fun I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} ↦
    absNorm (I.val : Ideal (𝓞 K))) (fun I ↦ absNorm_ne_zero_of_nonZeroDivisors I.val)
    (finite_idealAbsNorm_fiber K) (summable_norm_subtype_ideal K hs)).left
  rwa [LSeriesSummable_congr s (fun {n} _ ↦ congrArg Nat.cast <| Nat.card_congr
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ ClassGroup.mk0 I = C)
      (fun I ↦ absNorm (I : Ideal (𝓞 K)) = n)))] at h

/-- Every element of `idealSet K J` has nonzero integral norm `idealSetIntNorm K J a`. -/
theorem idealSetIntNorm_ne_zero (J : (Ideal (𝓞 K))⁰) (a : idealSet K J) :
    idealSetIntNorm K J a ≠ 0 := by
  have hpos := fundamentalCone.norm_pos_of_mem a.prop.left
  rw [← intNorm_idealSetEquiv_apply a] at hpos
  change 0 < (idealSetIntNorm K J a : ℝ) at hpos
  exact Nat.cast_ne_zero.mp hpos.ne'

private lemma finite_idealSetIntNorm_fiber (J : (Ideal (𝓞 K))⁰) (n : ℕ) :
    Finite {a : idealSet K J // idealSetIntNorm K J a = n} := by
  classical
  have _ : Finite {I : {I : (Ideal (𝓞 K))⁰ //
      (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} //
      absNorm (I.val : Ideal (𝓞 K)) = n} := finite_idealAbsNorm_fiber K n
  let e₁ : {a : idealSet K J // idealSetIntNorm K J a = n} ≃
      {a : idealSet K J // mixedEmbedding.norm (a : mixedSpace K) = n} :=
    Equiv.subtypeEquivRight fun a ↦ by rw [← intNorm_idealSetEquiv_apply a]; exact_mod_cast Iff.rfl
  let e₂ : {I : {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} //
      absNorm (I.val : Ideal (𝓞 K)) = n} × torsion K ≃
      {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)) ∧
        absNorm (I : Ideal (𝓞 K)) = n} × torsion K :=
    Equiv.prodCongrLeft fun _ ↦ (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun I : (Ideal (𝓞 K))⁰ ↦ (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K)))
      (fun I ↦ absNorm (I : Ideal (𝓞 K)) = n)).trans (Equiv.subtypeEquivRight fun _ ↦ and_assoc)
  exact Finite.of_equiv _ (e₂.trans (idealSetEquivNorm K J n).symm |>.trans e₁.symm)

/-- Absolute convergence of `(idealSetIntNorm K J a : ℂ) ^ (-s)` over `idealSet K J` for
`1 < s.re` and `HasSum` to `fundamentalConeZeta K J s`. -/
theorem hasSum_idealSet_inverseNormPower (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun a : idealSet K J ↦ (idealSetIntNorm K J a : ℂ) ^ (-s))
      (fundamentalConeZeta K J s) := by
  classical
  let eNorm (a : idealSet K J) : ℕ := idealSetIntNorm K J a
  have hsum_norm : Summable (fun a : idealSet K J ↦ ‖(eNorm a : ℂ) ^ (-s)‖) := by
    let e : (idealSet K J) ≃ {I : {I : (Ideal (𝓞 K))⁰ // IsPrincipal (I : Ideal (𝓞 K))} //
        (J : Ideal (𝓞 K)) ∣ I.val} × torsion K :=
      (idealSetEquiv K J).trans <|
        (Equiv.subtypeEquiv (integerSetEquiv K) fun a ↦ by
          change (preimageOfMemIntegerSet a : 𝓞 K) ∈ (J : Ideal (𝓞 K)) ↔
            (J : Ideal (𝓞 K)) ∣ ((integerSetEquiv K a).fst : Ideal (𝓞 K))
          rw [integerSetEquiv_apply_fst, Ideal.dvd_span_singleton]).trans <|
        Equiv.prodSubtypeFstEquivSubtypeProd
    let inj : {I : {I : (Ideal (𝓞 K))⁰ // IsPrincipal (I : Ideal (𝓞 K))} //
        (J : Ideal (𝓞 K)) ∣ I.val} → Ideal (𝓞 K) := fun I ↦ (I.val.val : Ideal (𝓞 K))
    have hinj : Function.Injective inj := fun I₁ I₂ h ↦ Subtype.ext (Subtype.ext (Subtype.ext h))
    let : Fintype (torsion K) := Fintype.ofFinite _
    have hsum_prod : Summable (fun p : {I : {I : (Ideal (𝓞 K))⁰ //
        IsPrincipal (I : Ideal (𝓞 K))} // (J : Ideal (𝓞 K)) ∣ I.val} × torsion K ↦
        ‖(absNorm (inj p.fst) : ℂ) ^ (-s)‖) :=
      (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun _ ↦ Summable.of_finite, by
        simpa [tsum_fintype, nsmul_eq_mul, mul_comm] using
          ((summable_norm_idealAbsNorm_cpow K hs).comp_injective hinj).mul_left
            (Fintype.card (torsion K) : ℝ)⟩
    refine (hsum_prod.comp_injective e.injective).congr fun a ↦ ?_
    have hnorm : (eNorm a : ℂ) = (absNorm (inj (e a).fst) : ℂ) := by
      congr 1
      change idealSetIntNorm K J a =
        absNorm (Ideal.span {(preimageOfMemIntegerSet (idealSetMap K J a) : 𝓞 K)})
      rw [idealSetIntNorm, intNorm, Ideal.absNorm_span_singleton]
      rfl
    dsimp only [Function.comp_apply]
    rw [hnorm]
  have h := (hasSum_fiber_inversePower eNorm (idealSetIntNorm_ne_zero K J)
    (finite_idealSetIntNorm_fiber K J) hsum_norm).right
  have hl : LSeries (fun n ↦ (fundamentalConeNormCount K J n : ℂ)) s =
      LSeries (fun n ↦ (Nat.card {x : idealSet K J // eNorm x = n} : ℂ)) s :=
    LSeries_congr (fun {n} _ ↦ congrArg Nat.cast <| by
      rw [fundamentalConeNormCount]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun a ↦ by
        rw [← intNorm_idealSetEquiv_apply a]; exact Nat.cast_inj)) s
  change HasSum (fun a : idealSet K J ↦ (eNorm a : ℂ) ^ (-s))
    (LSeries (fun n ↦ (fundamentalConeNormCount K J n : ℂ)) s)
  rw [hl]
  exact h

/-- `fundamentalConeZeta K J s = torsionOrder K * principalIdealZeta K J s`. -/
theorem fundamentalConeZeta_eq_torsion_mul_principalIdealZeta (J : (Ideal (𝓞 K))⁰) (s : ℂ) :
    fundamentalConeZeta K J s = (torsionOrder K : ℂ) * principalIdealZeta K J s := by
  have hcoeff : (fun n ↦ (fundamentalConeNormCount K J n : ℂ)) =
      (torsionOrder K : ℂ) • (fun n ↦ (principalIdealNormCount K J n : ℂ)) := by
    funext n
    rw [fundamentalConeNormCount_eq_torsion_mul, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_comm]
  rw [fundamentalConeZeta, hcoeff, LSeries_smul, principalIdealZeta]

/-- `principalIdealZeta K J s = (absNorm J : ℂ) ^ (-s) * partialDedekindZeta K (mk0 J)⁻¹ s`
([Hecke1917Zeta, §3, p. 84]). -/
theorem principalIdealZeta_eq_inverseNormPower_mul_partialDedekindZeta
    (J : (Ideal (𝓞 K))⁰) {s : ℂ} (hs : 1 < s.re) :
    principalIdealZeta K J s =
      (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) * partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s := by
  let e₁ : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹} ≃
      {I : (Ideal (𝓞 K))⁰ // J ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} :=
    ((Equiv.dvd J).subtypeEquiv fun I ↦ by
      rw [← ClassGroup.mk0_eq_one_iff (SetLike.coe_mem _)]
      change ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ ↔ ClassGroup.mk0 (J * I) = 1
      rw [_root_.map_mul]
      exact ⟨fun h ↦ by simp [h], mul_eq_one_iff_eq_inv'.mp⟩).trans
      (Equiv.subtypeSubtypeEquivSubtypeInter _ _)
  let e := e₁.trans (Equiv.subtypeEquivRight fun I ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe])
  have hclass := (hasSum_subtype_ideal K (P := fun I ↦ ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹)
    (N := fun n ↦ Nat.card {I : (Ideal (𝓞 K))⁰ //
      ClassGroup.mk0 I = (ClassGroup.mk0 J)⁻¹ ∧ absNorm (I : Ideal (𝓞 K)) = n})
    (fun _ ↦ rfl) hs).mul_left ((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s))
  have habove : HasSum (fun I : {I : (Ideal (𝓞 K))⁰ //
      (J : Ideal (𝓞 K)) ∣ I ∧ IsPrincipal (I : Ideal (𝓞 K))} ↦
      (absNorm (I.val : Ideal (𝓞 K)) : ℂ) ^ (-s))
      ((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) * partialDedekindZeta K (ClassGroup.mk0 J)⁻¹ s) := by
    refine e.hasSum_iff.mp ?_
    unfold partialDedekindZeta
    convert hclass using 1
    funext I
    change (absNorm ((J * I.val : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) : ℂ) ^ (-s) = _
    rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_cpow]
  exact (hasSum_principalIdealAbove K J hs).unique habove

/-- Chosen nonzero integral ideal representative of `C⁻¹` for `C : ClassGroup (𝓞 K)`. -/
def inverseClassIdealRepresentative (C : ClassGroup (𝓞 K)) : (Ideal (𝓞 K))⁰ :=
  Classical.choose (ClassGroup.mk0_surjective (R := 𝓞 K) C⁻¹)

/-- The class of `inverseClassIdealRepresentative K C` equals `C⁻¹`. -/
@[simp] theorem mk0_inverseClassIdealRepresentative (C : ClassGroup (𝓞 K)) :
    ClassGroup.mk0 (inverseClassIdealRepresentative K C) = C⁻¹ :=
  Classical.choose_spec (ClassGroup.mk0_surjective (R := 𝓞 K) C⁻¹)

/-- Relation between `partialDedekindZeta K C s` and `fundamentalConeZeta K J s` when `mk0 J = C⁻¹`
([Hecke1917Zeta, §3, pp. 84–86]). -/
theorem partialDedekindZeta_eq_normalized_fundamentalConeZeta_of_mk0
    (C : ClassGroup (𝓞 K)) (J : (Ideal (𝓞 K))⁰)
    (hJ : ClassGroup.mk0 J = C⁻¹) {s : ℂ} (hs : 1 < s.re) :
    partialDedekindZeta K C s =
      (torsionOrder K : ℂ)⁻¹ * (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
        fundamentalConeZeta K J s := by
  have hcone := fundamentalConeZeta_eq_torsion_mul_principalIdealZeta K J s
  have hprinc := principalIdealZeta_eq_inverseNormPower_mul_partialDedekindZeta K J hs
  rw [hprinc, show (ClassGroup.mk0 J)⁻¹ = C by simp [hJ]] at hcone
  have ht : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  have hn : (absNorm (J : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (absNorm_ne_zero_of_nonZeroDivisors J)
  have hpow : (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s * (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
    rw [← Complex.cpow_add s (-s) hn, add_neg_cancel, Complex.cpow_zero]
  calc
    partialDedekindZeta K C s =
        ((torsionOrder K : ℂ)⁻¹ * (torsionOrder K : ℂ)) *
          ((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s * (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
          partialDedekindZeta K C s := by rw [inv_mul_cancel₀ ht, hpow, one_mul, one_mul]
    _ = (torsionOrder K : ℂ)⁻¹ * (absNorm (J : Ideal (𝓞 K)) : ℂ) ^ s *
          ((torsionOrder K : ℂ) * ((absNorm (J : Ideal (𝓞 K)) : ℂ) ^ (-s) *
            partialDedekindZeta K C s)) := by ring
    _ = _ := by rw [← hcone]

/-- Specialization of `partialDedekindZeta_eq_normalized_fundamentalConeZeta_of_mk0` to
`inverseClassIdealRepresentative K C`. -/
theorem partialDedekindZeta_eq_normalized_fundamentalConeZeta
    (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    partialDedekindZeta K C s =
      (torsionOrder K : ℂ)⁻¹ *
        (absNorm (inverseClassIdealRepresentative K C : Ideal (𝓞 K)) : ℂ) ^ s *
        fundamentalConeZeta K (inverseClassIdealRepresentative K C) s :=
  partialDedekindZeta_eq_normalized_fundamentalConeZeta_of_mk0 K C
    (inverseClassIdealRepresentative K C) (mk0_inverseClassIdealRepresentative K C) hs

private theorem sum_classIdealNormCount {n : ℕ} (hn : n ≠ 0) :
    ∑ C : ClassGroup (𝓞 K), classIdealNormCount K C n =
      Nat.card {I : Ideal (𝓞 K) // absNorm I = n} := by
  classical
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  let e₀ : {I : Ideal (𝓞 K) // absNorm I = n} ≃
      {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} :=
    { toFun := fun I ↦ ⟨⟨I.val, mem_nonZeroDivisors_iff_ne_zero.mpr fun hI ↦
        hn (I.property.symm.trans (hI ▸ Ideal.absNorm_bot))⟩, I.property⟩
      invFun := fun I ↦ ⟨I.val.val, I.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let : Fintype {I : (Ideal (𝓞 K))⁰ // absNorm (I : Ideal (𝓞 K)) = n} :=
    Fintype.ofEquiv _ e₀
  let eC (C : ClassGroup (𝓞 K)) : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C ∧
      absNorm (I : Ideal (𝓞 K)) = n} ≃ {I : {I : (Ideal (𝓞 K))⁰ //
        absNorm (I : Ideal (𝓞 K)) = n} // ClassGroup.mk0 I.val = C} :=
    ((Equiv.subtypeSubtypeEquivSubtypeInter
      (fun I : (Ideal (𝓞 K))⁰ ↦ absNorm (I : Ideal (𝓞 K)) = n)
      (fun I ↦ ClassGroup.mk0 I = C)).trans
      (Equiv.subtypeEquivRight fun _ ↦ and_comm)).symm
  let : Fintype (Σ C : ClassGroup (𝓞 K), {I : {I : (Ideal (𝓞 K))⁰ //
      absNorm (I : Ideal (𝓞 K)) = n} // ClassGroup.mk0 I.val = C}) := by infer_instance
  have hsigma := Nat.card_congr (Equiv.sigmaFiberEquiv (fun I : {I : (Ideal (𝓞 K))⁰ //
      absNorm (I : Ideal (𝓞 K)) = n} ↦ ClassGroup.mk0 I.val))
  have he₀ := Nat.card_congr e₀
  rw [he₀, ← hsigma, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun C _ ↦ ?_
  rw [classIdealNormCount, Nat.card_congr (eC C), Nat.card_eq_fintype_card]

/-- Splitting of `NumberField.dedekindZeta K s` into ideal-class partial zeta functions
([Hecke1917Zeta, §3, p. 84 and p. 88]). -/
theorem sum_partialDedekindZeta {s : ℂ} (hs : 1 < s.re) :
    ∑ C : ClassGroup (𝓞 K), partialDedekindZeta K C s = NumberField.dedekindZeta K s := by
  classical
  change ∑ C : ClassGroup (𝓞 K), LSeries (fun n ↦ (classIdealNormCount K C n : ℂ)) s = _
  rw [NumberField.dedekindZeta,
    ← LSeries_sum (fun C _ ↦ lSeriesSummable_classIdealNormCount K C hs)]
  refine LSeries_congr (fun {n} hn ↦ ?_) s
  simp only [Finset.sum_apply]
  exact_mod_cast sum_classIdealNormCount K hn

/-- `partialDedekindZeta K C s` equals the Dirichlet series sum over nonzero integral ideals in
ideal class `C` for `1 < s.re` ([Hecke1917Zeta, §3, p. 84]). -/
theorem hasSum_partialDedekindZeta (C : ClassGroup (𝓞 K)) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : {I : (Ideal (𝓞 K))⁰ // ClassGroup.mk0 I = C} ↦
      (absNorm (I.val : Ideal (𝓞 K)) : ℂ) ^ (-s)) (partialDedekindZeta K C s) :=
  hasSum_subtype_ideal K (fun _ ↦ rfl) hs

end Cslib.ForMathlib.NumberTheory.DedekindZeta

end
