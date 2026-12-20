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
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierPlacement
import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ColumnDeterminant
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierTransport

/-!
# Exterior sectors and the exterior value of a matrix

A column and the subspace it spans give equivalent local input spaces for the exterior form
under tensor restriction. At each party the subsets of the copies of the prescribed
cardinality give a basis. Encoding every subset as a Boolean word pads that basis by zero
on the words of the wrong weight.

So at every copy count and degree vector, the sector of the matrix and the sector of its
column spans have the same spectral price. Taking suprema over the nonzero sectors, the
exterior value of a matrix with spanning columns is the placed supplier value of its column
spans.

## Main results

* `Cslib.Circuits.supplierSector_equiv_exteriorSector`: the supplier sector of the column spans
  and the matrix exterior sector restrict to each other.
* `Cslib.Circuits.exteriorValue_eq_supplierValue`: for spanning columns, the exterior value of
  the matrix is the placed supplier value of its column spans.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 8,
  “Exterior tensors at a prescribed placement”, Equation (8.1) and the paragraph after it
  (p. 36)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Module Cslib.PartyTensor SubspaceExpr.AdditiveSupplierValue
open Cslib.ForMathlib.Matrix (exteriorForm exteriorForm_eq_det_of_strictMono
  exteriorForm_eq_zero_of_degree)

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
      a * exteriorForm C h (fun i => supportWord (S i)) := hdet p S
  let F := exteriorSectorForm M p vol
  let B (i : Fin n) := (Pi.basisFun K (Fin h)).exteriorPower (p i)
  let W := multilinearTensor F (fun i => wordVector K (p i))
  let T := exteriorSector C h p
  have hpad : W = T.withEntry (fun x => a * T.entry x) := by
    have he : W.entry = fun x => a * T.entry x := by
      funext x
      change F (fun i => wordVector K (p i) (x i)) = a *
        (if ∀ i, (wordSupport (x i)).card = p i then exteriorForm C h x else 0)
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
theorem supplierSector_equiv_exteriorSector (C : Matrix (Fin k) (Fin n) K) (h : ℕ)
    (p : Fin n → ℕ) : AntisymmRel (· ≤ ·)
      (supplierSector (colSub C) h p (topVolume K (Fin h → Fin k → K))) (exteriorSector C h p) := by
  obtain rfl | hn := eq_or_ne n 0
  · refine antisymmRel_of_equiv (fun i => i.elim0) fun x => ?_
    rw [supplierSector_entry_fin_zero]
    simp only [exteriorSector, IsEmpty.forall_iff, ↓reduceIte, Module.finrank_fin_fun]
    split_ifs with hz
    · have : IsEmpty (Fin (h * k)) := hz ▸ inferInstance
      rw [exteriorForm_eq_det_of_strictMono C _ (by simpa using hz.symm) isEmptyElim isEmptyElim
        isEmptyElim, Matrix.det_isEmpty]
    · exact (exteriorForm_eq_zero_of_degree C _ (by simpa using Ne.symm hz)).symm
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    exact (supplierSector_equiv_columnMap C p _).trans (exteriorSector_equiv_columnMap C p _)

variable {X : Type*} [PseudoMetricSpace X] [DecidableEq X]

/-- For spanning columns, the exterior value of the matrix equals the placed supplier value of
its column spans, each span placed at the site and with the bias of its column. -/
theorem exteriorValue_eq_supplierValue (S : SpectralSpace K X)
    (C : Matrix (Fin k) (Fin n) K) (hC : ⨆ i, colSub C i = ⊤) (y : Fin n → X) (θ : Fin n → ℝ) :
    exteriorValue S.toPricedSpace C y θ =
      (S.supplierValue (colSub C) (fun i => (y i, θ i)) : EReal) := by
  let F := S.point y
  let r := S.delta (univ.image y)
  rw [S.supplierValue_eq_enumeration (Equiv.refl _)]
  change _ = (supplierExteriorValue (colSub C) F r θ : EReal)
  have he := supplierSector_equiv_exteriorSector C
  have hprice (w : SupplierSectorIndex (colSub C)) :
      S.toPricedSpace.price y (exteriorSector C w.copies w.degree) =
        r * Real.log (F w.tensor) :=
    S.toPricedSpace.price_congr y (he w.copies w.degree).symm
  apply le_antisymm
  · refine exteriorValue_le fun h hh p x hx => ?_
    let w : SupplierSectorIndex (colSub C) :=
      ⟨h, hh, p, ((CoveredBy.single (he h p).2).exists_entry_ne_zero hx).choose_spec⟩
    have hw : w.score F r θ ≤ _ := w.score_le_value (colSub C) F θ
    rw [SupplierSectorIndex.score, ← hprice w] at hw
    exact EReal.coe_le_coe hw
  · by_contra! hlt
    obtain ⟨t, ht, htv⟩ := EReal.exists_between_coe_real hlt
    have := SupplierSectorIndex.nonempty_of_spanning hC
    apply (EReal.coe_lt_coe_iff.mp htv).not_ge
    refine ciSup_le fun w => EReal.coe_le_coe_iff.mp (le_trans ?_ ht.le)
    have hn := ((CoveredBy.single (he w.copies w.degree).1).exists_entry_ne_zero
      w.nonzero.choose_spec).choose_spec
    have hle := le_exteriorValue S.toPricedSpace C y θ w.copies_pos hn
    rwa [hprice w] at hle

end Cslib.Circuits
