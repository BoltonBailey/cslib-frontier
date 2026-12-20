/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierSector
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SpanningSector

/-!
# The exterior value at a fixed spectral placement

The value in Equation (8.1) is the supremum over nonzero sectors of their biased
spectral prices per copy. Spanning supplies give a nonempty supremum. Without any nonzero
sector, the real supremum takes its default value. The number
of entries bounds the spectral point, and the binomial dimensions bound its logarithm
linearly in the number of copies [OpenAI2026HamiltonianPermanent, Section 8].

## Main definitions

* `SupplierSectorIndex` records a nonzero sector and its positive copy count.
* `supplierExteriorValue` takes the supremum of `SupplierSectorIndex.score`.

## Main results

* `isLUB_supplierExteriorValue` and `supplierExteriorValue_shift` give the least upper bound
  and common bias shift for spanning families.
* `supplierExteriorValue_mono_bias` and `dist_supplierExteriorValue_le` give monotonicity and a
  Lipschitz bound in the bias, including families with no sectors.
* `supplierExteriorValue_mono` compares spanning families at nonnegative rates.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Equation (8.1)][OpenAI2026HamiltonianPermanent]
-/

public section

open Module Finset

namespace Cslib.PartyTensor

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] {n : ℕ}

/-- Coordinates on the top exterior power, normalized at degree zero. -/
@[expose] noncomputable def topVolume (K E : Type*) [Field K] [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] : ⋀[K]^(finrank K E) E ≃ₗ[K] K :=
  if h : finrank K E = 0 then h.symm ▸ exteriorPower.zeroEquiv K E
  else LinearEquiv.ofFinrankEq _ _ (by simp)

/-- With no suppliers the sole entry is one precisely when the target has dimension zero. -/
theorem supplierSector_entry_fin_zero (A : Fin 0 → Submodule K E) (h : ℕ) (p : Fin 0 → ℕ)
    (x : ∀ i, (supplierSector A h p (topVolume K (Fin h → E))).Index i) :
    (supplierSector A h p (topVolume K (Fin h → E))).entry x =
      if h * finrank K E = 0 then 1 else 0 := by
  split_ifs with he
  · have hd : finrank K (Fin h → E) = 0 := by simpa [Module.finrank_pi_fintype] using he
    change topVolume K (Fin h → E) (DirectSum.decompose (fun j : ℕ => ⋀[K]^j _) 1 _) = 1
    rw [topVolume, dite_eq_left hd]
    suffices ∀ d (hd0 : d = 0),
        (hd0.symm ▸ exteriorPower.zeroEquiv K (Fin h → E) : ⋀[K]^d (Fin h → E) ≃ₗ[K] K)
          (DirectSum.decompose (fun j : ℕ => ⋀[K]^j _) 1 d) = 1 from this _ hd
    rintro _ rfl
    rw [← ExteriorAlgebra.ιMulti_zero_apply (R := K) (M := Fin h → E) Fin.elim0,
      ← exteriorPower.ιMulti_apply_coe, DirectSum.decompose_coe, DirectSum.of_eq_same,
      exteriorPower.zeroEquiv_ιMulti]
  · by_contra hx
    exact he (by simpa using (sum_degree_of_supplierSector_ne_zero _ _ _ _ x hx).symm)

/-- A nonzero fixed-degree sector at a positive number of copies. -/
structure SupplierSectorIndex (A : Fin n → Submodule K E) where
  /-- Number of copies used by the sector. -/
  copies : ℕ
  copies_pos : 0 < copies
  /-- Exterior degree supplied by each input. -/
  degree : Fin n → ℕ
  nonzero : ∃ x, (supplierSector A copies degree (topVolume K (Fin copies → E))).entry x ≠ 0

namespace SupplierSectorIndex

variable {A : Fin n → Submodule K E} (w : SupplierSectorIndex A)

/-- The actual exterior tensor at the copy count and degrees of a nonzero sector. -/
@[expose] noncomputable def tensor : PartyTensor K (Fin n) :=
  supplierSector A w.copies w.degree (topVolume K (Fin w.copies → E))

theorem nonempty_of_spanning (hA : ⨆ i, A i = ⊤) : Nonempty (SupplierSectorIndex A) :=
  let ⟨p, hp⟩ := exists_nonzero_supplierSector A hA 1 (topVolume K (Fin 1 → E))
  ⟨⟨1, one_pos, p, hp⟩⟩

theorem sum_degree : ∑ i, w.degree i = w.copies * finrank K E :=
  w.nonzero.elim (sum_degree_of_supplierSector_ne_zero _ _ _ _)

theorem degree_le (i : Fin n) : w.degree i ≤ w.copies * finrank K (A i) :=
  let ⟨x, _⟩ := w.nonzero
  Nat.choose_ne_zero_iff.mp <| (card_supplierSector_index A w.copies w.degree _ i).symm ▸
    (Fintype.card_pos_iff.mpr (⟨x i⟩ : Nonempty (w.tensor.Index i))).ne'

/-- Each leg of a nonzero sector has at most `2 ^ (copies * dim)` index values. -/
theorem log_card_index_le (i : Fin n) : Real.log (Fintype.card (w.tensor.Index i)) ≤
    (w.copies * finrank K (A i) : ℕ) * Real.log 2 := by
  obtain ⟨x, _⟩ := w.nonzero
  rw [← Real.log_pow]
  refine Real.log_le_log (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x i⟩)) ?_
  rw [tensor, card_supplierSector_index]
  exact_mod_cast Nat.choose_le_two_pow _ _

/-- Spectral price plus bias credit, divided by the number of copies. -/
@[expose] noncomputable def score (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ) : ℝ :=
  (r * Real.log (F w.tensor) + ∑ i, θ i * w.degree i) / w.copies

theorem score_shift (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ) (t : ℝ) :
    w.score F r (fun i => θ i + t) = w.score F r θ + t * finrank K E := by
  have hd : (∑ i, (w.degree i : ℝ)) = (w.copies : ℝ) * finrank K E := by
    exact_mod_cast w.sum_degree
  simp only [score, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hd]
  field_simp [w.copies_pos.ne']
  ring

/-- Every nonzero sector has price at least one and log price bounded by its bit count. -/
theorem price_bounds (F : SpectralPoint K (Fin n)) :
    1 ≤ F w.tensor ∧
    Real.log (F w.tensor) ≤ ∑ i, (w.copies * finrank K (A i) : ℕ) * Real.log 2 := by
  obtain rfl | hn := eq_or_ne n 0
  · have he : AntisymmRel (· ≤ ·) w.tensor 1 :=
      antisymmRel_of_equiv (fun i => i.elim0) fun x => by
        simpa only [tensor, one_entry, ite_eq_left (show w.copies * finrank K E = 0 by
          simpa using w.sum_degree.symm)] using supplierSector_entry_fin_zero A w.copies w.degree x
    simp [(F.toUpperFunctional.congr he).trans F.map_one]
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨x, hx⟩ := w.nonzero
  have hone : 1 ≤ F w.tensor := F.toUpperFunctional.one_le hx
  refine ⟨hone, (Real.log_le_log (zero_lt_one.trans_le hone)
    (F.toUpperFunctional.le_card w.tensor)).trans ?_⟩
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod fun i _ =>
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr (⟨x i⟩ : Nonempty (w.tensor.Index i))).ne']
  exact Finset.sum_le_sum fun i _ => w.log_card_index_le i

/-- The number of entries bounds the score uniformly in the number of copies. -/
theorem score_le (F : SpectralPoint K (Fin n)) {r : ℝ} (hr : 0 ≤ r)
    (θ : Fin n → ℝ) : w.score F r θ ≤
      ∑ i, (r * Real.log 2 + |θ i|) * finrank K (A i) := by
  rw [score, div_le_iff₀ (Nat.cast_pos.mpr w.copies_pos)]
  refine (add_le_add (mul_le_mul_of_nonneg_left (w.price_bounds F).2 hr)
    (Finset.sum_le_sum fun i _ => mul_le_mul (le_abs_self _)
      (Nat.cast_le.mpr (w.degree_le i)) (Nat.cast_nonneg _) (abs_nonneg _))).trans_eq ?_
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Nat.cast_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

end SupplierSectorIndex

/-- The exterior supplier value at a fixed placement, with the spectral point and rate at
that placement as parameters [OpenAI2026HamiltonianPermanent, Equation (8.1)]. -/
@[expose] noncomputable def supplierExteriorValue (A : Fin n → Submodule K E)
    (F : SpectralPoint K (Fin n)) (r : ℝ) (θ : Fin n → ℝ) : ℝ :=
  ⨆ w : SupplierSectorIndex A, w.score F r θ

variable (A : Fin n → Submodule K E) (F : SpectralPoint K (Fin n)) {r : ℝ}

private theorem bddAbove_sectorScores (θ : Fin n → ℝ) :
    BddAbove (Set.range fun w : SupplierSectorIndex A => w.score F r θ) := by
  refine ⟨_, Set.forall_mem_range.mpr (fun w => le_trans ?_
    (w.score_le F (abs_nonneg r) θ))⟩
  exact div_le_div_of_nonneg_right (add_le_add_left (mul_le_mul_of_nonneg_right
    (le_abs_self r) (Real.log_nonneg (w.price_bounds F).1)) _) (Nat.cast_nonneg _)

/-- For spanning suppliers the real value is a least upper bound of the actual sector scores. -/
theorem isLUB_supplierExteriorValue (hA : ⨆ i, A i = ⊤)
    (θ : Fin n → ℝ) : IsLUB (Set.range fun w : SupplierSectorIndex A => w.score F r θ)
      (supplierExteriorValue A F r θ) :=
  isLUB_csSup ((SupplierSectorIndex.nonempty_of_spanning hA).elim fun w => ⟨_, w, rfl⟩)
    (bddAbove_sectorScores A F θ)

/-- Every nonzero sector gives a lower bound on the value. -/
theorem SupplierSectorIndex.score_le_value (w : SupplierSectorIndex A)
    (θ : Fin n → ℝ) : w.score F r θ ≤ supplierExteriorValue A F r θ :=
  le_ciSup (bddAbove_sectorScores A F θ) w

/-- Increasing the bias at any subset of sites can only increase the exterior value. -/
theorem supplierExteriorValue_mono_bias
    {θ θ' : Fin n → ℝ} (hθ : θ ≤ θ') :
    supplierExteriorValue A F r θ ≤ supplierExteriorValue A F r θ' :=
  ciSup_mono (bddAbove_sectorScores A F θ') fun w => by
    dsimp only [SupplierSectorIndex.score]
    gcongr
    exact hθ _

private theorem shift_of_nonempty [Nonempty (SupplierSectorIndex A)]
    (θ : Fin n → ℝ) (t : ℝ) :
    supplierExteriorValue A F r (fun i => θ i + t) =
      supplierExteriorValue A F r θ + t * finrank K E := by
  simp only [supplierExteriorValue, SupplierSectorIndex.score_shift]
  exact ((OrderIso.addRight (t * finrank K E)).map_ciSup
    (bddAbove_sectorScores A F (r := r) θ)).symm

/-- Shifting all the biases by the same amount adds that amount times the target dimension. -/
theorem supplierExteriorValue_shift (hA : ⨆ i, A i = ⊤)
    (θ : Fin n → ℝ) (t : ℝ) :
    supplierExteriorValue A F r (fun i => θ i + t) =
      supplierExteriorValue A F r θ + t * finrank K E :=
  have := SupplierSectorIndex.nonempty_of_spanning hA
  shift_of_nonempty A F θ t

/-- Enlarging subspaces preserves each nonzero sector and can only increase its spectral
price. Taking the supremum gives monotonicity for the exterior value. -/
theorem supplierExteriorValue_mono (B : Fin n → Submodule K E) (hAB : ∀ i, A i ≤ B i)
    (hA : ⨆ i, A i = ⊤) (hr : 0 ≤ r) (θ : Fin n → ℝ) :
    supplierExteriorValue A F r θ ≤ supplierExteriorValue B F r θ := by
  have := SupplierSectorIndex.nonempty_of_spanning hA
  refine ciSup_le fun w => ?_
  have hle : w.tensor ≤ supplierSector B w.copies w.degree (topVolume K (Fin w.copies → E)) :=
    supplierSector_mono hAB _ _ _
  refine le_trans ?_ ((⟨w.copies, w.copies_pos, w.degree,
    ((CoveredBy.single hle).exists_entry_ne_zero w.nonzero.choose_spec).choose_spec⟩ :
      SupplierSectorIndex B).score_le_value B F θ)
  dsimp only [SupplierSectorIndex.score, SupplierSectorIndex.tensor]
  gcongr
  · exact zero_lt_one.trans_le (w.price_bounds F).1
  · exact F.monotone hle

/-- At a fixed placement the exterior value changes by at most the target dimension
times the largest change in bias. -/
theorem dist_supplierExteriorValue_le
    (θ θ' : Fin n → ℝ) :
    dist (supplierExteriorValue A F r θ) (supplierExteriorValue A F r θ') ≤
      dist θ θ' * finrank K E := by
  cases isEmpty_or_nonempty (SupplierSectorIndex A)
  · simp only [supplierExteriorValue, Real.iSup_of_isEmpty, dist_self]
    positivity
  have bound (a b : Fin n → ℝ) : supplierExteriorValue A F r a -
      supplierExteriorValue A F r b ≤ dist a b * finrank K E := by
    rw [sub_le_iff_le_add', ← shift_of_nonempty A F]
    exact supplierExteriorValue_mono_bias A F fun i =>
      sub_le_iff_le_add'.mp <| (le_abs_self _).trans (dist_le_pi_dist a b i)
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨bound θ θ', dist_comm θ' θ ▸ bound θ' θ⟩

end Cslib.PartyTensor
