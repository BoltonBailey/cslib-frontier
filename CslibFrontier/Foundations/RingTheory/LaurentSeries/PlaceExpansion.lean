/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.FieldTheory.Perfect
import CslibFrontier.Foundations.RingTheory.LaurentSeries.ParameterExpansion
import CslibFrontier.Foundations.RingTheory.Teichmuller
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.Algebra.Field.ZMod -- shake: keep
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Laurent series at an equal prime-characteristic discrete valuation

In equal prime characteristic `p`, a choice of uniformizer embeds the fraction field into Laurent
series over the perfect residue field. Regular elements expand as power series with their actual
residue as constant term. The coefficient section is chosen in the completion, so the original
valuation ring need not contain a copy of its residue field.

`exists_powerSeriesExpansion` gives the regular expansion. `exists_laurentExpansion`
extends it to the fraction field.
-/

public section

open scoped PowerSeries LaurentSeries nonZeroDivisors

namespace Cslib.ForMathlib.IsDiscreteValuationRing

open IsLocalRing Ideal
open Cslib.ForMathlib.PowerSeries (exists_parameterExpansion)
open Cslib.ForMathlib.Perfection (residueSection mk_residueSection)

variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

/-- Power-series expansion of the elements regular at a place of equal prime characteristic `p`
with perfect residue field. -/
theorem exists_powerSeriesExpansion (p : ℕ) [Fact p.Prime] [CharP A p]
    [PerfectRing (ResidueField A) p]
    (π : A) (hπ : Irreducible π) :
    ∃ f : A →+* PowerSeries (ResidueField A), Function.Injective f ∧ f π = PowerSeries.X ∧
      ∀ a, PowerSeries.constantCoeff (f a) = residue A a := by
  let S := AdicCompletion (maximalIdeal A) A
  let i := algebraMap A S
  have hi : Function.Injective i := AdicCompletion.of_injective (maximalIdeal A) A
  let := charP_of_injective_ringHom hi p
  let τ : ResidueField A ≃+* ResidueField S :=
    RingEquiv.ofBijective (ResidueField.map i) (AdicCompletion.residueField_map_bijective A)
  let r := τ.symm.toRingHom.comp (residue S)
  let : CharP (S ⧸ maximalIdeal S) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal S)), CharP.cast_eq_zero S p, map_zero])
  have : PerfectRing (S ⧸ maximalIdeal S) p := by
    refine PerfectRing.ofSurjective _ _ fun y => ?_
    obtain ⟨x, hx⟩ := (PerfectRing.bijective_frobenius (p := p)).2 (τ.symm y)
    exact ⟨τ x, (map_pow τ x p).symm.trans ((congrArg τ hx).trans (τ.apply_symm_apply y))⟩
  let c := (residueSection p (maximalIdeal S)).comp τ.toRingHom
  have hs (b : ResidueField A) : r (c b) = b := by
    change τ.symm (Ideal.Quotient.mk _ (residueSection p _ (τ b))) = b
    exact (congrArg (fun y : S ⧸ maximalIdeal S => τ.symm y)
      (mk_residueSection p (maximalIdeal S) (τ b))).trans (τ.symm_apply_apply b)
  have hm : maximalIdeal S = Ideal.span {i π} := by
    refine (AdicCompletion.maximalIdeal_eq_map (R := A)).trans ?_
    change Ideal.map i (maximalIdeal A) = _
    exact (congrArg (Ideal.map i) hπ.maximalIdeal_eq).trans (by
      rw [Ideal.map_span, Set.image_singleton])
  have hk (b : S) : r b = 0 ↔ i π ∣ b := by
    change τ.symm (residue S b) = 0 ↔ _
    rw [map_eq_zero, residue_eq_zero_iff, hm, Ideal.mem_span_singleton]
  have hreg : IsLeftRegular (i π) := by
    have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S)
      (mem_nonZeroDivisors_of_ne_zero hπ.ne_zero)
    exact fun x y he => h (by simpa only [Algebra.smul_def] using he)
  have hsep (b : S) (hb : ∀ n : ℕ, i π ^ n ∣ b) : b = 0 := by
    apply IsHausdorff.haus' (I := maximalIdeal S)
    intro n
    simpa only [SModEq.zero, smul_eq_mul, Ideal.mul_top, hm, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] using hb n
  obtain ⟨f, hf, hu, hr, _⟩ := exists_parameterExpansion (i π) hreg r c hs hk hsep
  refine ⟨f.comp i, hf.comp hi, hu, fun a => (hr (i a)).trans ?_⟩
  change τ.symm (residue S (i a)) = _
  rw [← ResidueField.map_residue]
  simpa only [τ, RingEquiv.ofBijective_apply] using τ.symm_apply_apply (residue A a)

/-- A Laurent expansion at a discrete valuation of equal prime characteristic `p` with perfect
residue field sends the chosen uniformizer to `X` and every regular element to a power series with
the specified residue. -/
theorem exists_laurentExpansion (K : Type*) [Field K] [Algebra A K] [IsFractionRing A K]
    (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing (ResidueField A) p]
    (π : A) (hπ : Irreducible π) :
    ∃ φ : K →+* LaurentSeries (ResidueField A),
      φ (algebraMap A K π) = HahnSeries.single 1 1 ∧
      ∀ a : A, ∃ F : PowerSeries (ResidueField A),
        φ (algebraMap A K a) = (F : LaurentSeries (ResidueField A)) ∧
          PowerSeries.constantCoeff F = residue A a := by
  obtain ⟨f, hf, hX, hr⟩ := exists_powerSeriesExpansion p π hπ
  let g := (HahnSeries.ofPowerSeries ℤ (ResidueField A)).comp f
  have hg : Function.Injective g := (HahnSeries.ofPowerSeries_injective ..).comp hf
  refine ⟨IsFractionRing.lift hg, ?_, fun a => ⟨f a, IsFractionRing.lift_algebraMap hg a, hr a⟩⟩
  rw [IsFractionRing.lift_algebraMap]
  simp [g, hX]

private example [Fact (Nat.Prime 2)] :
    (∃ f : PowerSeries (ZMod 2) →+* PowerSeries (IsLocalRing.ResidueField (PowerSeries (ZMod 2))),
      Function.Injective f ∧ f PowerSeries.X = PowerSeries.X ∧
      ∀ a, PowerSeries.constantCoeff (f a) = residue (PowerSeries (ZMod 2)) a) ∧
    IsEmpty (PerfectRing ℚ 0) := by
  have : CharP (PowerSeries (ZMod 2)) 2 :=
    charP_of_injective_ringHom (PowerSeries.C_injective (R := ZMod 2)) 2
  have : CharP (IsLocalRing.ResidueField (PowerSeries (ZMod 2))) 2 :=
    (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
      rw [← map_natCast (residue (PowerSeries (ZMod 2))),
        CharP.cast_eq_zero (PowerSeries (ZMod 2)) 2, map_zero])
  have : PerfectRing (IsLocalRing.ResidueField (PowerSeries (ZMod 2))) 2 := by
    refine PerfectRing.ofSurjective _ 2 fun y => ⟨y, ?_⟩
    obtain ⟨g, rfl⟩ := residue_surjective (R := PowerSeries (ZMod 2)) y
    have hsub : residue (PowerSeries (ZMod 2)) g =
        residue (PowerSeries (ZMod 2)) (PowerSeries.C (PowerSeries.constantCoeff g)) := by
      rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
        PowerSeries.irreducible_X.maximalIdeal_eq, Ideal.mem_span_singleton,
        PowerSeries.X_dvd_iff]
      simp
    have hc : PowerSeries.constantCoeff g ^ 2 = PowerSeries.constantCoeff g := by
      rcases PowerSeries.constantCoeff g with ⟨_ | _ | n, hn⟩
      · rfl
      · rfl
      · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn)) (Nat.not_lt_zero n)
    rw [hsub, frobenius_def, ← map_pow, ← map_pow, hc]
  refine ⟨exists_powerSeriesExpansion 2 PowerSeries.X PowerSeries.irreducible_X, ?_⟩
  exact ⟨fun _ => zero_ne_one <|
    (PerfectRing.bijective_frobenius (R := ℚ) (p := 0)).1 (by simp)⟩

end Cslib.ForMathlib.IsDiscreteValuationRing
