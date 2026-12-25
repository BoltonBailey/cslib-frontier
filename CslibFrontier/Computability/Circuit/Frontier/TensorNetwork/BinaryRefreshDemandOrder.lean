/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshRegionMaximum
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshRegions
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeRegionAdmission
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGraphWords
import CslibFrontier.Foundations.Data.Fin.Prod

/-!
# Numbering the two ends of each old arc in the refresh demand table

Every old arc contributes its width once at its departure and once at its arrival. The resulting
permutation visits each dense tie address exactly once.
The width law is `demandOrder_width`. The address computation `demandPermutation_read`
uses the dart word on the first pass and its stored route on the second.
Read backwards, the numbering names the old dart `planTieArc` of each tie of a region. That dart
leaves or enters the region (`demandOrder_symm_mem_incidentArcs`), and the tie has its width
(`blockWidth_eq_planTieArc`).
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open PortRefresh RotationMap BitString ShrinkVertexStep NativeIndexedPayload
open BundlePlan.NativeRegionAdmission

variable {n p r : ℕ} (L : Level n (2 ^ p) (p + r))

/-- Select the departure or arrival dart. -/
private def endDart (t : Fin 2) : Equiv.Perm (Arc n (2 ^ p) (p + r)) :=
  if t = 0 then Equiv.refl _ else L.route

private def rearrange : Fin 2 × (((Fin n × BitString r) × Fin (2 ^ p)) × Fin (2 ^ p)) ≃
    (Fin n × BitString r) × RefreshTie (Fin (2 ^ p)) where
  toFun := fun (t, (x, k), j) => (x, t, j, k)
  invFun := fun (x, t, j, k) => (t, (x, k), j)
  left_inv _ := rfl
  right_inv _ := rfl

/-- One old arc, at a specified end, addresses exactly one numbered region and tie. -/
def demandOrder : Fin 2 × Arc n (2 ^ p) (p + r) ≃
    (Fin n × BitString r) × RefreshTie (Fin (2 ^ p)) :=
  (Equiv.prodShear (Equiv.refl _) (endDart L)).trans
    (((Equiv.refl _).prodCongr (input L).edges).trans rearrange)

private theorem input_route (e : Arc n (2 ^ p) (p + r)) :
    (input L).edges (L.route e) =
      (base L ((input L).edges e).1, arrival L ((input L).edges e).1 ((input L).edges e).2) := by
  have h := (input L).target_eq e
  exact Prod.ext (Prod.ext (congrArg Prod.fst h).symm rfl) (congrArg Prod.snd h).symm

/-- The tie at either end has the width of the old arc. -/
theorem demandOrder_width {K : Type} (N : L.Network K) (t : Fin 2)
    (e : Arc n (2 ^ p) (p + r)) :
    (plan L N).blockWidth (demandOrder L (t, e)).1 (demandOrder L (t, e)).2 = N.width e := by
  by_cases side : t = 0
  · subst t
    change N.width ((input L).edges.symm ((input L).edges e)) = N.width e
    rw [Equiv.symm_apply_apply]
  · have mov : endDart L t e = L.route e := by simp [endDart, side]
    change (plan L N).blockWidth ((input L).edges (endDart L t e)).1.1
      (t, ((input L).edges (endDart L t e)).2, ((input L).edges (endDart L t e)).1.2) = _
    rw [mov, input_route]
    simp only [BundlePlan.blockWidth, ite_eq_right side, plan, Prod.mk.eta, Equiv.symm_apply_apply]
    change N.width ((input L).edges.symm ((input L).edges e)) = _
    rw [Equiv.symm_apply_apply]

/-- The old dart at either end of a tie of a region leaves or enters that region. -/
theorem demandOrder_symm_mem_incidentArcs (y : Fin n × BitString r)
    (a : RefreshTie (Fin (2 ^ p))) : ((demandOrder L).symm (y, a)).2 ∈ incidentArcs L {y} := by
  obtain ⟨⟨t, e⟩, h⟩ := (demandOrder L).surjective (y, a)
  obtain rfl : y = (demandOrder L (t, e)).1 := congrArg Prod.fst h.symm
  rw [← h, Equiv.symm_apply_apply]
  by_cases side : t = 0
  · subst t
    exact Or.inl (Set.mem_singleton_iff.mpr rfl)
  · have mov : endDart L t e = L.route e := by simp [endDart, side]
    change (oldSite ((input L).edges e)).1 ∈ {((input L).edges (endDart L t e)).1.1} ∨
      (base L ((input L).edges e).1).1 ∈ {((input L).edges (endDart L t e)).1.1}
    rw [mov, input_route]
    exact Or.inr (Set.mem_singleton_iff.mpr rfl)

/-- The old dart whose width the tie `a` of region `y` carries. -/
@[expose] def planTieArc (y : Fin n × BitString r) (a : RefreshTie (Fin (2 ^ p))) :
    Arc n (2 ^ p) (p + r) :=
  ((demandOrder L).symm (y, a)).2

/-- A tie of a region has the width of the old dart that it reads. -/
theorem blockWidth_eq_planTieArc {K : Type} (N : L.Network K) (y : Fin n × BitString r)
    (a : RefreshTie (Fin (2 ^ p))) :
    (plan L N).blockWidth y a = N.width (planTieArc L y a) := by
  have h := demandOrder_width L N ((demandOrder L).symm (y, a)).1 ((demandOrder L).symm (y, a)).2
  simp only [Prod.mk.eta, Equiv.apply_symm_apply] at h
  exact h

/-- Dense row-major offset, computed from the departure or arrival dart word. -/
@[expose] def demandCell (p r side dart : ℕ) : ℕ :=
  let P := 2 ^ p
  let pos := dart / P
  let slot := pos / 2 ^ r % P
  let port := dart % P
  ((regionWord p r dart * 2 + side) * P + port) * P + slot

private theorem demandCell_eq (t : Fin 2) (e : Arc n (2 ^ p) (p + r)) :
    let dest := demandOrder L (t, e)
    demandCell p r t.val (arcNumber _ _ _ (endDart L t e)).val =
      (finProdFinEquiv (regionNumber dest.1.1 dest.1.2, tieOrder (2 ^ p) dest.2)).val := by
  intro dest
  generalize hm : endDart L t e = d
  have destEq : dest = (((input L).edges d).1.1, t, ((input L).edges d).2,
      ((input L).edges d).1.2) := by
    subst d
    rfl
  rw [destEq]
  obtain ⟨⟨v, k⟩, bits⟩ := d
  obtain ⟨⟨j, g⟩, hb⟩ := (portSplit p r).symm.surjective bits
  subst bits
  let dart := oldDart (v, k) g j
  change demandCell p r t.val (arcNumber _ _ _ dart).val =
    (finProdFinEquiv (regionNumber ((input L).edges dart).1.1.1 ((input L).edges dart).1.1.2,
      tieOrder (2 ^ p) (t, ((input L).edges dart).2, ((input L).edges dart).1.2))).val
  have edges : (input L).edges dart = (((v, g), k), j) := by
    change (fun ((x, k), j, g) => (((x, g), k), j)) ((v, k), portSplit p r _) = _
    simp
  rw [edges]
  have dj : (arcNumber _ _ _ dart).val % 2 ^ p = j.val := by
    rw [show (arcNumber _ _ _ dart).val = _ from oldDart_word (v, k) g j,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  have dk : (arcNumber _ _ _ dart).val / 2 ^ p / 2 ^ r % 2 ^ p = k.val := by
    rw [oldDart_dropPort]
    simp only [dart, oldDart, Equiv.apply_symm_apply]
    rw [positionWord, Nat.mul_comm (finProdFinEquiv (v, k)).val,
      Nat.mul_add_div (Nat.two_pow_pos r),
      Nat.div_eq_of_lt (equivFin r g).isLt, Nat.add_zero,
      finProdFinEquiv_val_mod]
  have region : regionWord p r (arcNumber _ _ _ dart).val = (regionNumber v g).val := by
    rw [regionWord_arc]
    simp [dart, sourceRegion, oldDart]
  simp only [demandCell, region, dk, dj, tieOrder, Equiv.trans_apply, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply, finProdFinEquiv_apply_val]
  ring

/-- Number the two passes over the physical old arc tape. -/
@[expose] def demandSources (n p r : ℕ) :
    Fin 2 × Arc n (2 ^ p) (p + r) ≃ Fin (2 * (n * 2 ^ p * 2 ^ (p + r))) :=
  ((Equiv.refl (Fin 2)).prodCongr (arcNumber ..)).trans finProdFinEquiv

/-- A region-major tape of all old widths has two words per old arc. -/
theorem demandSize (n p r : ℕ) :
    n * 2 ^ r * (2 * (2 ^ p * 2 ^ p)) = 2 * (n * 2 ^ p * 2 ^ (p + r)) := by
  rw [pow_add]
  ring

/-- Dense physical address of a region and one of its old ties. -/
@[expose] noncomputable def demandTargets (n p r : ℕ) :
    (Fin n × BitString r) × RefreshTie (Fin (2 ^ p)) ≃
    Fin (2 * (n * 2 ^ p * 2 ^ (p + r))) :=
  (((Equiv.ofBijective _ (regionNumber_bijective n r)).prodCongr
    (tieOrder (2 ^ p))).trans finProdFinEquiv).trans
    (finCongr (demandSize n p r))

/-- Scatter from the two passes over old arcs into region-major order. -/
noncomputable def demandPermutation : Equiv.Perm (Fin (2 * (n * 2 ^ p * 2 ^ (p + r)))) :=
  (demandSources n p r).symm.trans ((demandOrder L).trans (demandTargets n p r))

/-- The destination of each pass is the tie selected by the endpoint order. -/
theorem demandPermutation_source (t : Fin 2) (e : Arc n (2 ^ p) (p + r)) :
    demandPermutation L (demandSources n p r (t, e)) =
      demandTargets n p r (demandOrder L (t, e)) := by
  simp only [demandPermutation, Equiv.trans_apply, Equiv.symm_apply_apply]

private theorem demandPermutation_cell (i : Fin (2 * (n * 2 ^ p * 2 ^ (p + r)))) :
    let (t, e) := (demandSources n p r).symm i
    (demandPermutation L i).val = demandCell p r t.val (arcNumber _ _ _ (endDart L t e)).val := by
  obtain ⟨⟨t, e⟩, rfl⟩ := (demandSources n p r).surjective i
  simp only [Equiv.symm_apply_apply, demandPermutation_source]
  exact (demandCell_eq L t e).symm

/-- The machine needs the old dart word and its stored route word. -/
theorem demandPermutation_read (i : Fin (2 * (n * 2 ^ p * 2 ^ (p + r))))
    (routes : ℕ → ℕ) (reads : ∀ e, routes (arcNumber _ _ _ e).val =
      (arcNumber _ _ _ (L.route e)).val) :
    let count := n * 2 ^ p * 2 ^ (p + r)
    let dart := i.val % count
    let side := i.val / count
    (demandPermutation L i).val =
      demandCell p r side (if side = 0 then dart else routes dart) := by
  intro count dart side
  let a := (demandSources n p r).symm i
  have hs : a.1.val = side := rfl
  have he : (arcNumber _ _ _ a.2).val = dart :=
    congrArg Fin.val ((arcNumber _ _ _).apply_symm_apply _)
  have addr : (demandPermutation L i).val =
      demandCell p r a.1.val (arcNumber _ _ _ (endDart L a.1 a.2)).val := demandPermutation_cell L i
  rw [addr, hs]
  by_cases h : side = 0
  · have zero : a.1 = 0 := Fin.ext (hs.trans h)
    rw [ite_eq_left h, zero]
    exact congrArg _ he
  · have nonzero : a.1 ≠ 0 := fun eq => h (hs.symm.trans (congrArg Fin.val eq))
    rw [ite_eq_right h, ← he, reads]
    simp only [endDart, ite_eq_right nonzero]

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
