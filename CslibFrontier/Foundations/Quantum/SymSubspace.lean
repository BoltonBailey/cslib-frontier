/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Data.Fintype.Vector
import CslibFrontier.Foundations.Data.Fintype.FiberEquiv
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Symmetric subspace of a tensor power

This module develops the symmetric subspace `Sym^k(ℂ^ι) ⊆ (ℂ^ι)^{⊗ k}` on basis tuples
`Fin k → ι` ([Watrous2018]), providing the permutation unitaries `permMatrix π`, the orthogonal
symmetric projector `symProj k ι`, permutation-invariance and Bose-symmetry predicates, the
canonical orthonormal isometry `symIsometry k ι` indexed by `Sym ι k` (whose cardinality
`Nat.choose (Fintype.card ι + k - 1) k` is `Sym.card_sym_eq_choose`), and the `k`-copy
tensor-power pure state `tensorPowerState k ψ` with its isometric compression into `Sym ι k`.

## Main definitions

* `Cslib.Quantum.permMatrix`: unitary permutation matrix `(permMatrix π) u v = δ_{u ∘ π, v}`.
* `Cslib.Quantum.symProj`: orthogonal projector `(k!)⁻¹ ∑_{π ∈ S_k} permMatrix π` onto `Sym^k`.
* `Cslib.Quantum.IsPermInvariant`: `S_k`-conjugation invariance `P_π ρ P_πᴴ = ρ`.
* `Cslib.Quantum.IsBoseSymmetric`: left-invariance `P_π ρ = ρ` (support inside `Sym^k`).
* `Cslib.Quantum.tupleToSym`, `Cslib.Quantum.symFiber`: canonical quotient `(Fin k → ι) → Sym ι k`
  and its fibers.
* `Cslib.Quantum.symIsometry`: orthonormal isometry `Sym ι k → (Fin k → ι)` with range `Sym^k`.
* `Cslib.Quantum.tensorPowerState`: the `k`-fold tensor-power pure state `ψ^{⊗ k}`.

## Main results

* `Cslib.Quantum.permMatrix_mul`, `Cslib.Quantum.permMatrix_mem_unitaryGroup`: `permMatrix` is a
  unitary representation of `Equiv.Perm (Fin k)`.
* `Cslib.Quantum.symProj_idem`, `Cslib.Quantum.symProj_posSemidef`: `symProj` is an orthogonal
  projector.
* `Cslib.Quantum.isBoseSymmetric_iff_symProj_mul`: equivalence of Bose symmetry and
  `symProj * ρ = ρ`.
* `Cslib.Quantum.symIsometry_conjTranspose_mul`, `Cslib.Quantum.symIsometry_mul_conjTranspose`:
  `symIsometry` is an isometry onto `Sym^k` (`Vᴴ V = 1`, `V Vᴴ = symProj`).
* `Cslib.Quantum.isBoseSymmetric_pureState_tensorPowerState`: `|ψ^{⊗ k}⟩⟨ψ^{⊗ k}|` is Bose-symmetric
  and compresses isometrically onto `Sym ι k`.

## References

* [Watrous2018]
-/

public section

namespace Cslib.Quantum

open Matrix Finset
open Cslib.ForMathlib.Equiv (exists_apply_eq_iff_map_univ_eq)
open scoped BigOperators ComplexOrder

variable {ι : Type*}

/-! ### Permutation unitaries on `(Fin k → ι)` -/

section PermMatrix

variable {k : ℕ}

private def tuplePerm (π : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k → ι) :=
  Equiv.arrowCongr π⁻¹ (Equiv.refl ι)

variable [DecidableEq ι]

/-- Unitary permutation matrix acting on `(Fin k → ι)` by `(permMatrix π *ᵥ ψ) u = ψ (u ∘ π)`. -/
def permMatrix (π : Equiv.Perm (Fin k)) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  fun u v => if u ∘ π = v then 1 else 0

@[simp] theorem permMatrix_apply (π : Equiv.Perm (Fin k)) (u v : Fin k → ι) :
    permMatrix π u v = if u ∘ π = v then 1 else 0 := by
  rfl

private theorem permMatrix_eq_tuplePerm (π : Equiv.Perm (Fin k)) :
    (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ) = (tuplePerm π).permMatrix ℂ := by
  ext u v
  simp only [permMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, tuplePerm, eq_comm]
  rfl

@[simp] theorem permMatrix_one :
    (permMatrix (1 : Equiv.Perm (Fin k)) : Matrix (Fin k → ι) (Fin k → ι) ℂ) = 1 := by
  rw [permMatrix_eq_tuplePerm, show tuplePerm (ι := ι) (1 : Equiv.Perm (Fin k)) = 1 from rfl,
    Matrix.permMatrix_one]

theorem permMatrix_mul [Fintype ι] (π₁ π₂ : Equiv.Perm (Fin k)) :
    (permMatrix (π₁ * π₂) : Matrix (Fin k → ι) (Fin k → ι) ℂ) =
      permMatrix π₁ * permMatrix π₂ := by
  rw [permMatrix_eq_tuplePerm, permMatrix_eq_tuplePerm, permMatrix_eq_tuplePerm,
    show tuplePerm (ι := ι) (π₁ * π₂) = tuplePerm π₂ * tuplePerm π₁ from rfl, Matrix.permMatrix_mul]

theorem permMatrix_conjTranspose (π : Equiv.Perm (Fin k)) :
    (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ)ᴴ = permMatrix π⁻¹ := by
  rw [permMatrix_eq_tuplePerm, permMatrix_eq_tuplePerm, Matrix.conjTranspose_permMatrix,
    show (tuplePerm (ι := ι) π)⁻¹ = tuplePerm π⁻¹ from rfl]

theorem permMatrix_mul_conjTranspose [Fintype ι] (π : Equiv.Perm (Fin k)) :
    (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ) * (permMatrix π)ᴴ = 1 := by
  rw [permMatrix_conjTranspose, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

theorem permMatrix_conjTranspose_mul [Fintype ι] (π : Equiv.Perm (Fin k)) :
    (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ)ᴴ * permMatrix π = 1 := by
  rw [permMatrix_conjTranspose, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]

theorem permMatrix_mem_unitaryGroup [Fintype ι] (π : Equiv.Perm (Fin k)) :
    (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ) ∈ Matrix.unitaryGroup (Fin k → ι) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (permMatrix_mul_conjTranspose π)

/-- Left multiplication by `permMatrix π` permutes rows by `u ↦ u ∘ π`. -/
theorem permMatrix_mul_apply [Fintype ι] {α : Type*} (π : Equiv.Perm (Fin k))
    (M : Matrix (Fin k → ι) α ℂ) (u : Fin k → ι) (a : α) :
    ((permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ) * M) u a = M (u ∘ π) a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (u ∘ π) (fun _ _ hv => by simp [hv.symm]) (by simp)]
  simp

theorem permMatrix_mulVec [Fintype ι] (π : Equiv.Perm (Fin k)) (ψ : (Fin k → ι) → ℂ)
    (u : Fin k → ι) :
    (permMatrix π *ᵥ ψ) u = ψ (u ∘ π) := by
  rw [permMatrix_eq_tuplePerm, Matrix.permMatrix_mulVec]
  rfl

end PermMatrix

/-! ### Orthogonal symmetric projector and Bose symmetry -/

section SymProj

variable [DecidableEq ι]

/-- The orthogonal projector `Π_sym^{(k)} = (k!)⁻¹ ∑_{π ∈ S_k} P_π` onto `Sym^k(ℂ^ι)`. -/
noncomputable def symProj (k : ℕ) (ι : Type*) [DecidableEq ι] :
    Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  ((Nat.factorial k : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin k), permMatrix π

theorem symProj_apply (k : ℕ) (u v : Fin k → ι) :
    symProj k ι u v =
      ((Nat.factorial k : ℂ)⁻¹) *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin k) => u ∘ π = v)).card : ℂ) := by
  simp only [symProj, Matrix.smul_apply, Matrix.sum_apply, permMatrix_apply, smul_eq_mul,
    Finset.sum_boole]

theorem symProj_conjTranspose (k : ℕ) : (symProj k ι)ᴴ = symProj k ι := by
  simp only [symProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, permMatrix_conjTranspose,
    star_inv₀, Complex.star_def, Complex.conj_natCast]
  exact congrArg _ (Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun _ => rfl)

theorem permMatrix_mul_symProj [Fintype ι] (k : ℕ) (π : Equiv.Perm (Fin k)) :
    (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ) * symProj k ι = symProj k ι := by
  simp only [symProj, Matrix.mul_smul, Matrix.mul_sum, ← permMatrix_mul]
  exact congrArg _ (Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun _ => rfl)

theorem symProj_mul_permMatrix [Fintype ι] (k : ℕ) (π : Equiv.Perm (Fin k)) :
    symProj k ι * (permMatrix π : Matrix (Fin k → ι) (Fin k → ι) ℂ) = symProj k ι := by
  simp only [symProj, Matrix.smul_mul, Matrix.sum_mul, ← permMatrix_mul]
  exact congrArg _ (Fintype.sum_equiv (Equiv.mulRight π) _ _ fun _ => rfl)

/-- Permutation invariance `P_π ρ P_πᴴ = ρ` for all `π ∈ S_k`. -/
@[expose] def IsPermInvariant [Fintype ι] (k : ℕ) (ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ) : Prop :=
  ∀ π : Equiv.Perm (Fin k), permMatrix π * ρ * (permMatrix π)ᴴ = ρ

/-- Bose symmetry `P_π ρ = ρ` for all `π ∈ S_k` (left-invariance; for Hermitian matrices this
means `ρ` is supported on the symmetric subspace `Sym^k(ℂ^ι)`). -/
@[expose] def IsBoseSymmetric [Fintype ι] (k : ℕ) (ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ) : Prop :=
  ∀ π : Equiv.Perm (Fin k), permMatrix π * ρ = ρ

theorem isBoseSymmetric_iff_symProj_mul [Fintype ι] {k : ℕ}
    {ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ} :
    IsBoseSymmetric k ρ ↔ symProj k ι * ρ = ρ := by
  refine ⟨fun h => ?_, fun h π => by rw [← h, ← Matrix.mul_assoc, permMatrix_mul_symProj]⟩
  have hfact : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [symProj, Matrix.smul_mul, Matrix.sum_mul, show ∀ π, permMatrix π * ρ = ρ from h,
    sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hfact, one_smul]

theorem symProj_idem [Fintype ι] (k : ℕ) : symProj k ι * symProj k ι = symProj k ι :=
  isBoseSymmetric_iff_symProj_mul.mp (permMatrix_mul_symProj k)

theorem symProj_posSemidef [Finite ι] (k : ℕ) : (symProj k ι).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have h : (symProj k ι)ᴴ * symProj k ι = symProj k ι := by rw [symProj_conjTranspose, symProj_idem]
  exact h ▸ Matrix.posSemidef_conjTranspose_mul_self (symProj k ι)

theorem IsBoseSymmetric.mul_permMatrix [Fintype ι] {k : ℕ}
    {ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ}
    (hH : ρ.IsHermitian) (h : IsBoseSymmetric k ρ) (π : Equiv.Perm (Fin k)) :
    ρ * permMatrix π = ρ := by
  simpa only [Matrix.conjTranspose_mul, permMatrix_conjTranspose, inv_inv, hH.eq] using
    congrArg Matrix.conjTranspose (h π⁻¹)

theorem IsBoseSymmetric.mul_symProj [Fintype ι] {k : ℕ}
    {ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ}
    (hH : ρ.IsHermitian) (h : IsBoseSymmetric k ρ) :
    ρ * symProj k ι = ρ := by
  have h' := congrArg Matrix.conjTranspose (isBoseSymmetric_iff_symProj_mul.mp h)
  rwa [Matrix.conjTranspose_mul, symProj_conjTranspose, hH.eq] at h'

theorem IsBoseSymmetric.isPermInvariant [Fintype ι] {k : ℕ}
    {ρ : Matrix (Fin k → ι) (Fin k → ι) ℂ}
    (hH : ρ.IsHermitian) (h : IsBoseSymmetric k ρ) :
    IsPermInvariant k ρ := fun π => by
  rw [h π, permMatrix_conjTranspose, h.mul_permMatrix hH π⁻¹]

end SymProj

/-! ### Orthonormal basis and isometry for `Sym^k(ℂ^ι)` -/

section SymIsometry

/-- Map a `k`-tuple `u : Fin k → ι` to its unordered `k`-multiset in `Sym ι k`. -/
@[expose] def tupleToSym {k : ℕ} (u : Fin k → ι) : Sym ι k :=
  ⟨Finset.univ.val.map u, by simp only [Multiset.card_map, Finset.card_val, Finset.card_fin]⟩

theorem tupleToSym_eq_iff_exists_perm {k : ℕ} (u v : Fin k → ι) :
    tupleToSym u = tupleToSym v ↔ ∃ π : Equiv.Perm (Fin k), u ∘ π = v := by
  rw [← Sym.coe_injective.eq_iff]
  simpa only [tupleToSym, Sym.coe_mk, eq_comm (a := Finset.univ.val.map u), funext_iff,
    Function.comp_apply] using (exists_apply_eq_iff_map_univ_eq (f := v) (g := u)).symm

theorem tupleToSym_comp_perm {k : ℕ} (u : Fin k → ι) (π : Equiv.Perm (Fin k)) :
    tupleToSym (u ∘ π) = tupleToSym u :=
  ((tupleToSym_eq_iff_exists_perm u (u ∘ π)).mpr ⟨π, rfl⟩).symm

variable [Fintype ι] [DecidableEq ι]

/-- The fiber of `k`-tuples with underlying unordered multiset `s : Sym ι k`. -/
def symFiber {k : ℕ} (s : Sym ι k) : Finset (Fin k → ι) :=
  Finset.univ.filter (fun u => tupleToSym u = s)

theorem mem_symFiber {k : ℕ} {s : Sym ι k} {u : Fin k → ι} :
    u ∈ symFiber s ↔ tupleToSym u = s := by
  simp only [symFiber, Finset.mem_filter, Finset.mem_univ, true_and]

theorem symFiber_nonempty {k : ℕ} (s : Sym ι k) : (symFiber s).Nonempty := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep (s : Multiset ι)
  have hlen : l.length = k := by simpa [← hl] using s.prop
  refine ⟨fun i => l[i.val]'(i.isLt.trans_eq hlen.symm), mem_symFiber.mpr (Subtype.ext ?_)⟩
  change (Finset.univ : Finset (Fin k)).val.map _ = (s : Multiset ι)
  rw [← hl]
  exact congrArg Multiset.ofList (List.ext_getElem (by simp [hlen]) (by simp))

private theorem symFiber_card_pos {k : ℕ} (s : Sym ι k) : 0 < (symFiber s).card :=
  Finset.card_pos.mpr (symFiber_nonempty s)

private theorem inv_sqrt_symFiber_card_mul_self {k : ℕ} (s : Sym ι k) :
    ((Real.sqrt ((symFiber s).card : ℝ) : ℂ))⁻¹ *
      ((Real.sqrt ((symFiber s).card : ℝ) : ℂ))⁻¹ = (((symFiber s).card : ℂ))⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

/-- Orbit–stabilizer identity on a fiber `symFiber (tupleToSym u)`:
`|{π ∈ S_k | u ∘ π = v}| * |symFiber (tupleToSym u)| = k!` when `tupleToSym u = tupleToSym v`. -/
private theorem card_perm_comp_eq_mul_symFiber {k : ℕ} {u v : Fin k → ι}
    (h : tupleToSym u = tupleToSym v) :
    (Finset.univ.filter (fun π : Equiv.Perm (Fin k) => u ∘ π = v)).card *
        (symFiber (tupleToSym u)).card = Nat.factorial k := by
  have hfiber_eq : ∀ w ∈ symFiber (tupleToSym u),
      (univ.filter fun π : Equiv.Perm (Fin k) => u ∘ π = w).card =
      (univ.filter fun π : Equiv.Perm (Fin k) => u ∘ π = v).card := fun w hw => by
    obtain ⟨σ, rfl⟩ := (tupleToSym_eq_iff_exists_perm w v).mp ((mem_symFiber.mp hw).trans h)
    refine Finset.card_equiv (Equiv.mulRight σ) fun π => ?_
    simp only [mem_filter, mem_univ, true_and, Equiv.coe_mulRight, Equiv.Perm.coe_mul,
      ← Function.comp_assoc]
    exact ⟨fun h => h ▸ rfl, fun h => funext fun j => by simpa using congrFun h (σ⁻¹ j)⟩
  have hpart := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin k) => u ∘ π)
    (s := univ) (t := symFiber (tupleToSym u))
    fun π _ => mem_symFiber.mpr (tupleToSym_comp_perm u π)
  rw [sum_congr rfl hfiber_eq, sum_const, smul_eq_mul, mul_comm, card_univ,
    Fintype.card_perm, Fintype.card_fin] at hpart
  exact hpart.symm

/-- Canonical orthonormal isometry `V : ℂ^{Sym ι k} → ℂ^{Fin k → ι}` onto `Sym^k(ℂ^ι)`,
mapping each multiset `s` to the normalized Dicke state
`|symFiber s|^{-1/2} ∑_{u ∈ symFiber s} |u⟩`. -/
noncomputable def symIsometry (k : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (Fin k → ι) (Sym ι k) ℂ :=
  fun u s => if tupleToSym u = s then ((Real.sqrt ((symFiber s).card : ℝ) : ℂ))⁻¹ else 0

@[simp] theorem symIsometry_apply (k : ℕ) (u : Fin k → ι) (s : Sym ι k) :
    symIsometry k ι u s =
      if tupleToSym u = s then ((Real.sqrt ((symFiber s).card : ℝ) : ℂ))⁻¹ else 0 := by
  rfl

/-- `symIsometry` is an isometry: `Vᴴ V = 1`. -/
theorem symIsometry_conjTranspose_mul (k : ℕ) :
    (symIsometry k ι)ᴴ * symIsometry k ι = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, symIsometry_apply, Matrix.one_apply]
  by_cases hst : s = t
  · subst hst
    have hne : ((symFiber s).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (symFiber_card_pos s).ne'
    calc _ = ∑ u : Fin k → ι, if tupleToSym u = s then ((symFiber s).card : ℂ)⁻¹ else 0 :=
          sum_congr rfl fun u _ => by
            by_cases hu : tupleToSym u = s <;> simp [hu, inv_sqrt_symFiber_card_mul_self]
      _ = ∑ _ ∈ symFiber s, ((symFiber s).card : ℂ)⁻¹ := (sum_filter _ _).symm
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hne, ite_eq_left rfl]
  · simp only [hst, ↓reduceIte]
    exact sum_eq_zero fun u _ => by by_cases hu : tupleToSym u = s <;> simp [hu, hst]

/-- The range projector of `symIsometry` is `symProj`: `V Vᴴ = Π_sym^{(k)}`. -/
theorem symIsometry_mul_conjTranspose (k : ℕ) :
    symIsometry k ι * (symIsometry k ι)ᴴ = symProj k ι := by
  ext u v
  rw [symProj_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, symIsometry_apply]
  rw [Finset.sum_eq_single (tupleToSym u) (fun _ _ hs => by simp [hs.symm]) (by simp)]
  by_cases huv : tupleToSym u = tupleToSym v
  · simp only [↓reduceIte, huv.symm, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      inv_sqrt_symFiber_card_mul_self]
    have horbC : ((univ.filter fun π : Equiv.Perm (Fin k) => u ∘ π = v).card : ℂ) *
        ((symFiber (tupleToSym u)).card : ℂ) = (Nat.factorial k : ℂ) := by
      exact_mod_cast card_perm_comp_eq_mul_symFiber huv
    have hfact : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← horbC, mul_inv, mul_comm _ (_⁻¹), mul_assoc, inv_mul_cancel₀, mul_one]
    intro h0; rw [h0, zero_mul] at horbC; exact hfact horbC.symm
  · have hfilt : univ.filter (fun π : Equiv.Perm (Fin k) => u ∘ π = v) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun π _ hπ =>
        huv ((tupleToSym_eq_iff_exists_perm u v).mpr ⟨π, hπ⟩)
    simp [Ne.symm huv, hfilt]

theorem permMatrix_mul_symIsometry (k : ℕ) (π : Equiv.Perm (Fin k)) :
    permMatrix π * symIsometry k ι = symIsometry k ι := by
  ext u s
  simp only [permMatrix_mul_apply, symIsometry_apply, tupleToSym_comp_perm]

end SymIsometry

/-! ### `k`-copy tensor-power pure states and symmetric compression -/

section TensorPowerState

/-- The `k`-fold tensor-power pure state `ψ^{⊗ k} ∈ ℂ^{Fin k → ι}` with amplitudes
`(ψ^{⊗ k}) u = ∏ j, ψ (u j)`. -/
noncomputable def tensorPowerState (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin k → ι) :=
  WithLp.toLp 2 fun u => ∏ j : Fin k, ψ.ofLp (u j)

@[simp] theorem tensorPowerState_apply (k : ℕ) (ψ : EuclideanSpace ℂ ι) (u : Fin k → ι) :
    (tensorPowerState k ψ).ofLp u = ∏ j : Fin k, ψ.ofLp (u j) := by
  rfl

theorem norm_tensorPowerState [Fintype ι] (k : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ‖tensorPowerState k ψ‖ = ‖ψ‖ ^ k := by
  refine (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) k)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, ← pow_mul, mul_comm k 2, pow_mul, EuclideanSpace.norm_sq_eq,
    Fintype.sum_pow]
  simp only [tensorPowerState_apply, norm_prod, Finset.prod_pow]

theorem isDensityMatrix_pureState_tensorPowerState [Fintype ι] {k : ℕ} {ψ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (pureState (tensorPowerState k ψ)) :=
  isDensityMatrix_pureState (by rw [norm_tensorPowerState, hψ, one_pow])

theorem permMatrix_mulVec_tensorPowerState [Fintype ι] [DecidableEq ι] (k : ℕ)
    (π : Equiv.Perm (Fin k)) (ψ : EuclideanSpace ℂ ι) :
    permMatrix π *ᵥ (tensorPowerState k ψ).ofLp = (tensorPowerState k ψ).ofLp := by
  funext u
  rw [permMatrix_mulVec]
  simpa only [tensorPowerState_apply, Function.comp_apply] using
    Fintype.prod_equiv π (fun j => ψ.ofLp (u (π j))) (fun j => ψ.ofLp (u j)) fun _ => rfl

theorem isBoseSymmetric_pureState_tensorPowerState [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ψ : EuclideanSpace ℂ ι) :
    IsBoseSymmetric k (pureState (tensorPowerState k ψ)) := fun π => by
  ext u v
  rw [permMatrix_mul_apply, pureState_apply, pureState_apply,
    ← permMatrix_mulVec π (tensorPowerState k ψ).ofLp u, permMatrix_mulVec_tensorPowerState]

/-- Compressing `|ψ^{⊗ k}⟩⟨ψ^{⊗ k}|` via `symIsometry` produces a density matrix on `Sym ι k`. -/
theorem isDensityMatrix_symCompress_tensorPowerState [Fintype ι] [DecidableEq ι] {k : ℕ}
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix
      ((symIsometry k ι)ᴴ * pureState (tensorPowerState k ψ) * symIsometry k ι) := by
  have hdm := isDensityMatrix_pureState_tensorPowerState (k := k) hψ
  refine ⟨by simpa only [Matrix.conjTranspose_conjTranspose] using
      hdm.posSemidef.mul_mul_conjTranspose_same (symIsometry k ι)ᴴ, ?_⟩
  rw [Matrix.trace_mul_cycle, symIsometry_mul_conjTranspose,
    isBoseSymmetric_iff_symProj_mul.mp (isBoseSymmetric_pureState_tensorPowerState k ψ),
    hdm.trace_eq_one]

/-- Lifting the `Sym ι k`-compressed density matrix back by `symIsometry` recovers
`|ψ^{⊗ k}⟩⟨ψ^{⊗ k}|` identically. -/
theorem symIsometry_conj_symCompress_tensorPowerState [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ψ : EuclideanSpace ℂ ι) :
    symIsometry k ι *
      ((symIsometry k ι)ᴴ * pureState (tensorPowerState k ψ) * symIsometry k ι) *
      (symIsometry k ι)ᴴ =
      pureState (tensorPowerState k ψ) := by
  have hbose := isBoseSymmetric_pureState_tensorPowerState k ψ
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (symIsometry k ι) (symIsometry k ι)ᴴ, symIsometry_mul_conjTranspose,
    ← Matrix.mul_assoc (symProj k ι), isBoseSymmetric_iff_symProj_mul.mp hbose]
  exact hbose.mul_symProj (posSemidef_pureState _).isHermitian

end TensorPowerState

end Cslib.Quantum
