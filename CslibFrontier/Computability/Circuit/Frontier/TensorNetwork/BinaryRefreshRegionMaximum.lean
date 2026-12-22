/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.NativeIndexedRefreshPayload
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.BinaryRefreshGraphWords
import CslibFrontier.Foundations.Data.Fin.Prod

/-!
# Region maxima from the numbered refresh input

Each old dart contributes to the maximum of its departure and arrival regions.
Both region numbers are decoded from the preceding numbered width and route tapes.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering

open BitString PortRefresh NativeIndexedPayload ShrinkVertexStep

/-- Drop the consumed port and old slot from a dart number to obtain its region. -/
@[expose] def regionWord (p r dart : ℕ) : ℕ :=
  let pos := dart / 2 ^ p
  (pos / 2 ^ r / 2 ^ p) * 2 ^ r + pos % 2 ^ r

variable {n p r : ℕ} {K : Type}
variable (L : Level n (2 ^ p) (p + r)) (N : L.Network K)

/-- The old source region, forgetting the consumed port. -/
@[expose] def sourceRegion (e : Arc n (2 ^ p) (p + r)) : Fin n × BitString r :=
  let ((v, _), lane) := e
  (v, (portSplit p r lane).snd)

/-- Region decoding on the actual old arc numbering. -/
theorem regionWord_arc (e : Arc n (2 ^ p) (p + r)) :
    regionWord p r (arcNumber _ _ _ e).val =
      (regionNumber (sourceRegion e).fst (sourceRegion e).snd).val := by
  obtain ⟨⟨v, j⟩, lane⟩ := e
  let g := (portSplit p r lane).snd
  change regionWord p r (arcNumber _ _ _ ((v, j), lane)).val = (regionNumber v g).val
  unfold regionWord
  rw [oldDart_dropPort]
  change (positionWord (v, j) g / 2 ^ r / 2 ^ p) * 2 ^ r +
    positionWord (v, j) g % 2 ^ r = _
  simp only [positionWord, regionNumber]
  rw [Nat.mul_comm (finProdFinEquiv (v, j)).val, Nat.mul_add_div (Nat.two_pow_pos r),
    Nat.div_eq_of_lt (equivFin r g).isLt, Nat.add_zero, finProdFinEquiv_val_div,
    Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (equivFin r g).isLt]

/-- Every region tape position has exactly one base vertex and suffix. -/
theorem regionNumber_bijective (n r : ℕ) :
    Function.Bijective (fun x : Fin n × BitString r => regionNumber x.1 x.2) := by
  let coord := (Equiv.refl (Fin n)).prodCongr (equivFin r)
  have eq : (fun x : Fin n × BitString r => regionNumber x.1 x.2) = finProdFinEquiv ∘ coord := by
    funext x
    apply Fin.ext
    change x.1.val * 2 ^ r + (equivFin r x.2).val = (equivFin r x.2).val + 2 ^ r * x.1.val
    ac_rfl
  rw [eq]
  exact finProdFinEquiv.bijective.comp coord.bijective

/-- Region decoding of an in-range physical word stays in the region tape. -/
theorem regionWord_lt {a : ℕ} (ha : a < n * 2 ^ p * 2 ^ (p + r)) :
    regionWord p r a < n * 2 ^ r := by
  let e := (arcNumber n (2 ^ p) (p + r)).symm ⟨a, ha⟩
  have hw : (arcNumber n (2 ^ p) (p + r) e).val = a :=
    congrArg Fin.val ((arcNumber n (2 ^ p) (p + r)).apply_symm_apply ⟨a, ha⟩)
  rw [← hw, regionWord_arc]
  exact (regionNumber _ _).isLt

/-- The departure block of an input dart in bundle coordinates. -/
private theorem sourceRegion_eq (e : Arc n (2 ^ p) (p + r)) :
    sourceRegion e = (oldSite ((input L).edges e)).fst := by
  obtain ⟨⟨v, j⟩, lane⟩ := e
  rfl

/-- The arrival block of an input dart in bundle coordinates. -/
private theorem arrivalRegion_eq (e : Arc n (2 ^ p) (p + r)) :
    sourceRegion (L.route e) = (oldTarget (base L) (arrival L) ((input L).edges e)).fst :=
  (congrArg Prod.fst ((input L).target_eq e)).symm

/-- The width contributed by one numbered dart to an incident region. -/
@[expose] def incidentWidth (x : Fin n × BitString r) (e : Arc n (2 ^ p) (p + r)) : ℕ :=
  if sourceRegion e = x ∨ sourceRegion (L.route e) = x then N.width e else 0

/-- The maximum over all touching numbered darts is the maximum over the actual dense ties. -/
theorem incidentWidth_sup (x : Fin n × BitString r) :
    Finset.univ.sup (incidentWidth L N x) = Finset.univ.sup ((plan L N).blockWidth x) := by
  classical
  apply le_antisymm
  · apply Finset.sup_le
    intro e _
    rw [incidentWidth, sourceRegion_eq L, arrivalRegion_eq L]
    rcases h : (input L).edges e with ⟨a, j⟩
    have e_eq : (input L).edges.symm (a, j) = e := by
      rw [← h, Equiv.symm_apply_apply]
    change (if a.fst = x ∨ (base L a).fst = x then N.width e else 0) ≤ _
    split
    next he =>
      rcases he with ha | hb
      · obtain ⟨y, k⟩ := a
        change y = x at ha
        subst y
        calc
          N.width e = (plan L N).blockWidth x (0, j, k) := by
            change N.width e = N.width ((input L).edges.symm ((x, k), j))
            rw [e_eq]
          _ ≤ _ := Finset.le_sup (Finset.mem_univ _)
      · let b := base L a
        have b_eq : b = (x, b.snd) := Prod.ext hb rfl
        calc
          N.width e = (plan L N).blockWidth x (1, arrival L a j, b.snd) := by
            rw [BundlePlan.blockWidth, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
            change N.width e = N.width ((input L).edges.symm
              ((base L).symm (x, b.snd), (arrival L ((base L).symm (x, b.snd))).symm
                (arrival L a j)))
            rw [← b_eq, show (base L).symm b = a from (base L).symm_apply_apply a,
              Equiv.symm_apply_apply, e_eq]
          _ ≤ _ := Finset.le_sup (Finset.mem_univ _)
    next => exact Nat.zero_le _
  · apply Finset.sup_le
    rintro ⟨t, j, k⟩ _
    by_cases h : t = 0
    · subst t
      let e := (input L).edges.symm ((x, k), j)
      have hs : sourceRegion e = x := by
        rw [sourceRegion_eq L, Equiv.apply_symm_apply]
      calc
        (plan L N).blockWidth x (0, j, k) = incidentWidth L N x e := by
          rw [incidentWidth, ite_eq_left (Or.inl hs)]
          rfl
        _ ≤ _ := Finset.le_sup (Finset.mem_univ _)
    · let a := (base L).symm (x, k)
      let e := (input L).edges.symm (a, (arrival L a).symm j)
      have ht : sourceRegion (L.route e) = x := by
        rw [arrivalRegion_eq L, Equiv.apply_symm_apply]
        change (base L a).fst = x
        rw [show base L a = (x, k) from (base L).apply_symm_apply (x, k)]
      calc
        (plan L N).blockWidth x (t, j, k) = incidentWidth L N x e := by
          rw [incidentWidth, ite_eq_left (Or.inr ht), BundlePlan.blockWidth, ite_eq_right h]
          rfl
        _ ≤ _ := Finset.le_sup (Finset.mem_univ _)

end Cslib.Circuits.Frontier.ShrinkPacking.BinaryLane.RefreshNumbering
