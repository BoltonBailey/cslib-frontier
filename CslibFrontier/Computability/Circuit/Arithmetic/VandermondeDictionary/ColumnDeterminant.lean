/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.Exterior
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierDeterminant

/-!
# Matrix coordinates of a column exterior sector

For each column, the standard exterior basis picks a subset of its copies. Wedge multiplication
lists the occupied positions by column, then by copy, precisely the order of the matrix exterior
form. All coordinates scale by the volume of the same copy-major ambient basis.
This gives the coordinate calculation used in [OpenAI2026HamiltonianPermanent, Section 8,
values.tex, lines 24–43].
-/

public section

namespace Cslib.Circuits

open Finset Module Cslib.PartyTensor
open Cslib.ForMathlib.Matrix (exteriorForm exteriorForm_eq_det_of_strictMono
  exteriorForm_eq_zero_of_degree)

variable {K : Type*} [Field K] {n k h : ℕ}

/-- Copies of a column, with each scalar multiplying the column in its own ambient copy. -/
@[expose] def copiedColumn (C : Matrix (Fin k) (Fin n) K) (h : ℕ) (i : Fin n) :
    (Fin h → K) →ₗ[K] (Fin h → Fin k → K) where
  toFun v e r := v e * C r i
  map_add' v w := by ext; simp [add_mul]
  map_smul' s v := by ext; simp [mul_assoc]

@[simp] theorem copiedColumn_apply (C : Matrix (Fin k) (Fin n) K) (i : Fin n) (v : Fin h → K)
    (e : Fin h) (r : Fin k) : copiedColumn C h i v e r = v e * C r i := rfl

variable {p : Fin n → ℕ} (T : ∀ i, Set.powersetCard (Fin h) (p i))

/-- The occupied positions concatenated in local exterior-basis order. -/
private noncomputable def columnPositions : List (Fin n × Fin h) :=
  (List.ofFn fun i => List.ofFn fun j => (i, Set.powersetCard.ofFinEmbEquiv.symm (T i) j)).flatten

private theorem columnPositions_length : (columnPositions T).length = ∑ i, p i := by
  simp [columnPositions, List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn]

private theorem mem_columnPositions (q : Fin n × Fin h) :
    q ∈ columnPositions T → q.2 ∈ (T q.1).val := by
  intro hq
  obtain ⟨l, hl, hq⟩ := List.mem_flatten.mp hq
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hq
  exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (T i) _).mp ⟨j, rfl⟩

private theorem columnPositions_sorted : (columnPositions T).Pairwise
    (fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2) := by
  apply List.pairwise_flatten.mpr
  constructor
  · intro l hl
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact List.pairwise_ofFn.mpr fun _ _ hj =>
      Or.inr ⟨rfl, (Set.powersetCard.ofFinEmbEquiv.symm (T i)).strictMono hj⟩
  · apply List.pairwise_ofFn.mpr
    intro i i' hii' a ha b hb
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j', rfl⟩ := List.mem_ofFn.mp hb
    exact Or.inl hii'

/-- In standard exterior coordinates the column supplier form is the matrix exterior form
times one nonzero scalar, independent of the local degrees and subsets. -/
theorem exists_columnSector_scalar (C : Matrix (Fin k) (Fin n) K) (h : ℕ)
    (vol : ⋀[K]^(finrank K (Fin h → Fin k → K)) (Fin h → Fin k → K) ≃ₗ[K] K) :
    ∃ a : K, a ≠ 0 ∧ ∀ (p : Fin n → ℕ) (T : ∀ i, Set.powersetCard (Fin h) (p i)),
      exteriorSectorForm (copiedColumn C h) p vol
        (fun i => (Pi.basisFun K (Fin h)).exteriorPower (p i) (T i)) =
          a * exteriorForm C h (fun i e => decide (e ∈ (T i).val)) := by
  classical
  let b : Basis (Fin (h * k)) K (Fin h → Fin k → K) :=
    Basis.ofEquivFun ((LinearEquiv.curry K K (Fin h) (Fin k)).symm.trans
      (LinearEquiv.funCongrLeft K K finProdFinEquiv.symm))
  refine ⟨vol b.topVector, (exteriorPower.isUnit_apply_topVector vol b).ne_zero, fun p T => ?_⟩
  let x := fun i e => decide (e ∈ (T i).val)
  have hx (i : Fin n) : (univ.filter fun e => x i e).card = p i := by
    have he : (univ.filter fun e => x i e) = (T i).val := by ext; simp [x]
    exact (congrArg Finset.card he).trans (T i).property
  by_cases hd : ∑ i, p i = h * k
  · let L := columnPositions T
    have hlen : L.length = h * k := (columnPositions_length T).trans hd
    let f := fun j : Fin (h * k) => L.get (j.cast hlen.symm)
    let v := fun i j => (Pi.basisFun K (Fin h)) (Set.powersetCard.ofFinEmbEquiv.symm (T i) j)
    let g := fun q : Fin n × Fin h => copiedColumn C h q.1 ((Pi.basisFun K (Fin h)) q.2)
    have hf (j) : x (f j).1 (f j).2 = true :=
      decide_eq_true (mem_columnPositions T _ (L.get_mem _))
    have hmono (i j : Fin (h * k)) (hij : i < j) :
        (f i).1 < (f j).1 ∨ (f i).1 = (f j).1 ∧ (f i).2 < (f j).2 :=
      List.pairwise_iff_get.mp (columnPositions_sorted T) _ _ hij
    have hfL : List.ofFn f = L := (List.ofFn_congr hlen L.get).symm.trans (List.ofFn_get L)
    have hc : List.ofFn (g ∘ f) = (List.ofFn fun i => List.ofFn fun j =>
        copiedColumn C h i (v i j)).flatten := by
      rw [← List.map_ofFn, hfL]
      simp only [L, columnPositions, List.map_flatten, List.map_ofFn, Function.comp_def, g, v]
    have hdet : b.det (g ∘ f) = exteriorForm C h x := by
      rw [exteriorForm_eq_det_of_strictMono C x (by simpa [hx] using hd) f hf hmono]
      change (b.toMatrix (g ∘ f)).det = _
      congr 1
      ext r j
      change ((Pi.basisFun K (Fin h)) (f j).2) (finProdFinEquiv.symm r).1 * _ = _
      rw [Pi.basisFun_apply, Pi.single_apply]
      simp [eq_comm]
    refine Eq.trans ?_ (congrArg (vol b.topVector * ·) hdet)
    simpa only [exteriorPower.basis_apply, exteriorPower.ιMulti_family, Function.comp_def, v]
      using exteriorSectorForm_ιMulti_eq_det (copiedColumn C h) p vol b v (g ∘ f) hc
  · have hr : finrank K (Fin h → Fin k → K) = h * k := by simp [Module.finrank_pi_fintype]
    rw [exteriorSectorForm_eq_zero _ _ _ (by rwa [hr]), zero_apply,
      exteriorForm_eq_zero_of_degree C x (by simpa [hx] using hd), mul_zero]

end Cslib.Circuits
