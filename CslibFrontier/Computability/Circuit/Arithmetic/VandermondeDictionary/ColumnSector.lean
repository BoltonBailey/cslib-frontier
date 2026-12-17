/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ParityCorrection
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierThreshold
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierIsomorphism
import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ColumnDeterminant

/-!
# Fixed-degree exterior sectors of a matrix

A column and the line it spans give equivalent local input spaces for the exterior form
under tensor restriction. At each party the subsets of the copies of the prescribed
cardinality give a basis. Encoding every subset as a Boolean word pads that basis by zero
on the words of the wrong weight.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Equation (8.1)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Module Cslib.PartyTensor SubspaceExpr.AdditiveSupplierValue

variable {K : Type} [Field K] {k n h : ℕ}

private theorem supplierSector_equiv_columnMap (C : Matrix (Fin k) (Fin n) K) (p : Fin n → ℕ)
    (vol : ⋀[K]^(finrank K (Fin h → Fin k → K)) (Fin h → Fin k → K) ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (supplierSector (colSub C) h p vol)
      (exteriorSectorTensor (copiedColumn C h) p vol) := by
  have hc : copiedColumn C h =
      fun i => (LinearMap.toSpanSingleton K _ fun r => C r i).compLeft (Fin h) := by
    funext i
    ext v e r
    simp [mul_comm]
  rw [hc]
  exact (exteriorSectorTensor_compLeft_equiv_supplierSector _ _
    (fun i => (LinearMap.span_singleton_eq_range K _ _).symm) h p vol).symm

private def wordSupport (x : Fin h → Bool) : Finset (Fin h) := univ.filter fun e => x e

private def supportWord {q : ℕ} (s : Set.powersetCard (Fin h) q) (e : Fin h) : Bool :=
  decide (e ∈ s.val)

private theorem wordSupport_supportWord {q : ℕ} (s : Set.powersetCard (Fin h) q) :
    wordSupport (supportWord s) = s.val := by
  ext e
  simp [wordSupport, supportWord]

private noncomputable def wordVector (K : Type) [Field K] (q : ℕ) (x : Fin h → Bool) :
    ⋀[K]^q (Fin h → K) :=
  if hx : (wordSupport x).card = q then
    (Pi.basisFun K (Fin h)).exteriorPower q ⟨wordSupport x, hx⟩
  else 0

private theorem wordVector_supportWord {q : ℕ} (s : Set.powersetCard (Fin h) q) :
    wordVector K q (supportWord s) = (Pi.basisFun K (Fin h)).exteriorPower q s := by
  have hs : s.val.card = q := s.property
  simp only [wordVector, wordSupport_supportWord, dite_eq_left hs]

private theorem exteriorSector_equiv_columnMap [Nonempty (Fin n)] (C : Matrix (Fin k) (Fin n) K)
    (p : Fin n → ℕ) (vol : ⋀[K]^(finrank K (Fin h → Fin k → K)) (Fin h → Fin k → K) ≃ₗ[K] K) :
    AntisymmRel (· ≤ ·) (exteriorSectorTensor (copiedColumn C h) p vol) (exteriorSector C h p) := by
  classical
  let M := copiedColumn C h
  obtain ⟨a, ha, hdet⟩ := exists_columnSector_scalar C h vol
  have hentry (S : ∀ i, Set.powersetCard (Fin h) (p i)) : exteriorSectorForm M p vol
      (fun i => (Pi.basisFun K (Fin h)).exteriorPower (p i) (S i)) =
      a * C.exteriorForm h (fun i => supportWord (S i)) := hdet p S
  let F := exteriorSectorForm M p vol
  let B (i : Fin n) := (Pi.basisFun K (Fin h)).exteriorPower (p i)
  let W := multilinearTensor F (fun i => wordVector K (p i))
  let T := exteriorSector C h p
  have hpad : W = T.withEntry (fun x => a * T.entry x) := by
    have he : W.entry = fun x => a * T.entry x := by
      funext x
      change F (fun i => wordVector K (p i) (x i)) = a *
        (if ∀ i, (wordSupport (x i)).card = p i then C.exteriorForm h x else 0)
      split_ifs with hx
      · let S (i : Fin n) : Set.powersetCard (Fin h) (p i) := ⟨_, hx i⟩
        have hchar (i : Fin n) : supportWord (S i) = x i := by
          funext e
          simp [supportWord, S, wordSupport]
        simpa only [wordVector, dite_eq_left (hx _), hchar, F, S] using hentry S
      · obtain ⟨i, hi⟩ := not_forall.mp hx
        rw [mul_zero]
        exact F.map_coord_zero i (dite_eq_right hi)
    exact congrArg T.withEntry he
  have hb : multilinearTensor F (fun i => B i) ≤ W := by
    apply le_of_entry_eq (fun i s => supportWord s)
    intro x
    change F (fun i => B i (x i)) = F (fun i => wordVector K (p i) (supportWord (x i)))
    exact congrArg F (funext fun i => (wordVector_supportWord (K := K) (x i)).symm)
  have hclass : AntisymmRel (· ≤ ·) (exteriorSectorTensor M p vol) W :=
    ⟨(multilinearTensor_le_basis F _ B).trans hb,
      multilinearTensor_le_basis F _ (fun i => finBasis K _)⟩
  rw [hpad] at hclass
  exact hclass.trans (antisymmRel_withEntry_mul T (isUnit_iff_ne_zero.mpr ha))

/-- The supplier sector of the column spans and the matrix exterior sector restrict to each
other at every copy count and local degree vector. -/
theorem supplierSector_equiv_exteriorSector [Nonempty (Fin n)] (C : Matrix (Fin k) (Fin n) K)
    (h : ℕ) (p : Fin n → ℕ) : AntisymmRel (· ≤ ·)
      (supplierSector (colSub C) h p (topVolume K (Fin h → Fin k → K))) (exteriorSector C h p) :=
  (supplierSector_equiv_columnMap C p _).trans (exteriorSector_equiv_columnMap C p _)

end Cslib.Circuits
