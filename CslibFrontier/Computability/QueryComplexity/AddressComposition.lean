/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.QueryComplexity.Measures
public import Mathlib.Data.Nat.Choose.Basic
import CslibFrontier.Computability.QueryComplexity.Monotone
import CslibFrontier.Computability.QueryComplexity.Threshold

/-!
# Amplifying the number of relevant variables by monotone addressing

Put a fresh copy of a nonconstant monotone function g at each address of weight r among 2r bits.
Output false below that layer and true above it. The resulting monotone function has
certificate complexity and sensitivity exactly r larger than those of g. Every variable
is relevant provided g depends on each of its inputs and has at least one input.

Taking the OR of two disjoint two-bit ANDs as g gives 2r + 4 * choose(2r,r) variables at
sensitivity r + 2. For r ≥ 2 this is strictly more than balanced single-bit addressing
at the same sensitivity. For instance r = 2 gives 28 instead of 26. Tuza’s construction
in [Talbot2003], p. 3, uses a related four-point arrangement for intersecting families,
sharing four points per complementary pair. Here each address gets its own data block.

## Main results

* `exists_monotone_address_composition` proves the additive sensitivity formula.
* `exists_monotone_of_sensitivity_add_two` gives the four-bit lower bound.

## References

* [J. Talbot, *The number of k-intersections of an intersecting family of r-sets*][Talbot2003],
  p. 3 (Tuza).
* [J. Wellens, *Relationships between the number of inputs and other complexity measures of
  Boolean functions*][Wellens2022], §5, for Wegener's single-bit example.
-/

public section

namespace Cslib.QueryComplexity

open BitString Finset Function

namespace AddressComposition

variable {r m n : ℕ}

private abbrev Layer (r : ℕ) := ↥(weightLayer (2 * r) r)

private abbrev Layout (r m n : ℕ) := (Fin (2 * r) ⊕ Layer r × Fin m) ≃ Fin n

private def addr (e : Layout r m n) (i : Fin (2 * r)) := e (.inl i)

private def data (e : Layout r m n) (a : Layer r) (j : Fin m) := e (.inr (a, j))

private theorem addr_inj (e : Layout r m n) : Injective (addr e) :=
  fun _ _ h => Sum.inl.inj (e.injective h)

private theorem data_inj (e : Layout r m n) (a : Layer r) : Injective (data e a) :=
  fun _ _ h => (Prod.mk.inj (Sum.inr.inj (e.injective h))).2

private theorem addr_ne_data (e : Layout r m n) (a : Layer r) (j : Fin m) (i : Fin (2 * r)) :
    addr e i ≠ data e a j := fun h => Sum.inl_ne_inr (e.injective h)

private def read (e : Layout r m n) (g : BooleanFunction m) (x : BitString n) : Bool :=
  if h : weight (x ∘ addr e) = r then
    g (x ∘ data e ⟨_, mem_weightLayer.mpr h⟩)
  else decide (r < weight (x ∘ addr e))

private theorem read_at (e : Layout r m n) (g : BooleanFunction m) {x : BitString n}
    {a : Layer r} (hx : x ∘ addr e = a.val) : read e g x = g (x ∘ data e a) := by
  simp only [read, hx, dite_eq_left (mem_weightLayer.mp a.property)]

private theorem read_mono (e : Layout r m n) {g : BooleanFunction m} (hg : Monotone g) :
    Monotone (read e g) := fun x y hxy => by
  have ha : x ∘ addr e ≤ y ∘ addr e := fun i => hxy _
  rcases (monotone_weight ha).eq_or_lt with h | h
  · simp only [read, eq_of_le_of_weight_eq ha h]
    split <;> [exact hg fun i => hxy _; exact le_rfl]
  · rcases lt_or_ge (weight (x ∘ addr e)) r with hx | hx
    · simp [read, hx.ne, hx.not_gt]
    · simp [read, (hx.trans_lt h).ne', hx.trans_lt h]

private theorem card_matching {a : BitString (2 * r)} (ha : weight a = r) (b : Bool) :
    #{i | a i = b} = r := by
  cases b
  · simp only [card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin, ha]; omega
  · exact ha

-- Keep the r address bits matching the output. A compatible address either agrees
-- completely or has moved off the middle layer in the direction of the output.
private theorem read_of_matches {e : Layout r m n} {g : BooleanFunction m} {a : Layer r}
    {y : BitString n} {b : Bool} (h : ∀ i, a.val i = b → y (addr e i) = b)
    (hd : g (y ∘ data e a) = b) : read e g y = b := by
  have ha := mem_weightLayer.mp a.property
  cases b
  · have hle : y ∘ addr e ≤ a.val := fun i => by cases hi : a.val i <;> simp [h i, hi]
    rcases (monotone_weight hle).eq_or_lt with he | hl
    · exact (read_at e g (eq_of_le_of_weight_eq hle he)).trans hd
    · simp [read, (hl.trans_eq ha).ne, (hl.trans_eq ha).not_gt]
  · have hle : a.val ≤ y ∘ addr e := fun i => by cases hi : a.val i <;> simp [h i, hi]
    rcases (monotone_weight hle).eq_or_lt with he | hl
    · exact (read_at e g (eq_of_le_of_weight_eq hle he).symm).trans hd
    · simp [read, (ha.symm.trans_lt hl).ne', ha.symm.trans_lt hl]

private theorem certificate_middle (e : Layout r m n) (g : BooleanFunction m)
    (x : BitString n) (hx : weight (x ∘ addr e) = r) :
    certificateComplexityAt (read e g) x ≤ r + certificateComplexity g := by
  let a : Layer r := ⟨_, mem_weightLayer.mpr hx⟩
  obtain ⟨T, ht, he⟩ := exists_isCertificate_card_eq g (x ∘ data e a)
  exact (certificateComplexityAt_le
    (S := (univ.filter (a.val · = g (x ∘ data e a))).image (addr e) ∪ T.image (data e a))
    fun y hy => (read_at e g (a := a) rfl).symm ▸ read_of_matches
      (fun i hi => (hy _ (mem_union_left _ (mem_image_of_mem _
        (mem_filter.mpr ⟨mem_univ _, hi⟩)))).trans hi)
      (ht _ fun j hj => hy _ (mem_union_right _ (mem_image_of_mem _ hj)))).trans <|
    (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans_eq (card_matching hx _))
      (card_image_le.trans (he.le.trans (certificateComplexityAt_le_certificateComplexity _ _))))

-- Away from the middle, a certificate for the adjacent threshold suffices.
private theorem certificate_outside (e : Layout r m n) (g : BooleanFunction m)
    (x : BitString n) (hx : weight (x ∘ addr e) ≠ r) :
    certificateComplexityAt (read e g) x ≤ r + 1 := by
  let j := if r < weight (x ∘ addr e) then r + 1 else r
  obtain ⟨S, hs, he⟩ := exists_isCertificate_card_eq (threshold (2 * r) j) (x ∘ addr e)
  refine (certificateComplexityAt_le (S := S.image (addr e)) fun y hy => ?_).trans <|
    card_image_le.trans (he.le.trans ((certificateComplexityAt_threshold_le _).trans (by grind)))
  have h := hs (y ∘ addr e) fun i hi => hy _ (mem_image_of_mem _ hi)
  simp only [threshold_apply, decide_eq_decide, j] at h
  simp only [read, dite_eq_right hx]
  split_ifs at h ⊢ <;> grind

-- Each middle-layer input simultaneously realizes r address flips and every
-- sensitive flip of the active copy of g.
private theorem middle_edges (e : Layout r m n) (g : BooleanFunction m) (a : Layer r)
    (x : BitString m) :
    ∃ y, (∀ i, a.val i = g x → IsSensitiveCoord (read e g) y (addr e i)) ∧
      ∀ j, IsSensitiveCoord g x j → IsSensitiveCoord (read e g) y (data e a j) := by
  let y : BitString n := (Sum.elim a.val (fun p : Layer r × Fin m => x p.2)) ∘ e.symm
  have ha : y ∘ addr e = a.val := funext fun _ => by simp [y, addr]
  have hd : y ∘ data e a = x := funext fun _ => by simp [y, data]
  refine ⟨y, fun i hi => ?_, fun j hj => by
    rwa [IsSensitiveCoord, read_at e g ha,
      read_at e g ((update_comp_eq_of_forall_ne y _ (addr_ne_data e a j)).trans ha),
      update_comp_eq_of_injective _ (data_inj e a), hd,
      show y (data e a j) = x j from congrFun hd j]⟩
  rw [IsSensitiveCoord, read_at e g ha, hd, ← hi, show y (addr e i) = a.val i from congrFun ha i]
  simp only [read, update_comp_eq_of_injective _ (addr_inj e), ha]
  cases h : a.val i
  · simp [weight_update_true h, mem_weightLayer.mp a.property]
  · have hl : weight (update a.val i false) < r :=
      Nat.lt_of_succ_le ((weight_update_false h).trans (mem_weightLayer.mp a.property)).le
    simp [hl.ne, hl.not_gt]

private theorem sensitivity_lower (e : Layout r m n) (g : BooleanFunction m) :
    r + sensitivity g ≤ sensitivity (read e g) := by
  obtain ⟨a, ha⟩ := weightLayer_nonempty (n := 2 * r) (k := r) (by omega)
  obtain ⟨x, _, hx⟩ := exists_mem_eq_sup univ univ_nonempty (sensitivityAt g)
  obtain ⟨y, hy, hd⟩ := middle_edges e g ⟨a, ha⟩ x
  let S := (univ.filter (a · = g x)).image (addr e)
  let T := (sensitiveCoords g x).image (data e ⟨a, ha⟩)
  have hdis : Disjoint S T := disjoint_left.mpr fun _ hb hb' =>
    match mem_image.mp hb, mem_image.mp hb' with
    | ⟨i, _, hi⟩, ⟨j, _, hj⟩ => addr_ne_data e ⟨a, ha⟩ j i (hi.trans hj.symm)
  have hc : r + sensitivity g = #(S ∪ T) := by
    rw [card_union_of_disjoint hdis, card_image_of_injective _ (addr_inj e),
      card_image_of_injective _ (data_inj e _), card_matching (mem_weightLayer.mp ha) (g x)]
    exact congrArg (r + ·) hx
  exact hc ▸ card_le_sensitivity_of_forall_isSensitiveCoord (x := y) fun _ hi =>
    (mem_union.mp hi).elim
      (fun h =>
        let ⟨j, hj, e⟩ := mem_image.mp h
        e ▸ hy j (mem_filter.mp hj).2)
      (fun h =>
        let ⟨j, hj, e⟩ := mem_image.mp h
        e ▸ hd j (mem_sensitiveCoords.mp hj))

private theorem all_relevant (e : Layout r m n) {g : BooleanFunction m}
    (hg : ∀ j, ∃ x, IsSensitiveCoord g x j) (hs : Surjective g) :
    ∀ i, ∃ y, IsSensitiveCoord (read e g) y i := fun i => by
  obtain ⟨j | ⟨a, j⟩, rfl⟩ := e.surjective i
  · obtain ⟨a, ha⟩ := weightLayer_nonempty (n := 2 * r) (k := r) (by omega)
    obtain ⟨x, hx⟩ := hs (a j)
    exact (middle_edges e g ⟨a, ha⟩ x).imp fun _ h => h.1 j hx.symm
  · obtain ⟨x, hx⟩ := hg j
    exact (middle_edges e g a x).imp fun _ h => h.2 j hx

end AddressComposition

open AddressComposition

/-- Monotone addressing on 2r address bits adds r to sensitivity and certificate complexity,
while multiplying the number of data bits by the size of the middle layer. -/
theorem exists_monotone_address_composition {m : ℕ} (r : ℕ) (hm : 0 < m) {g : BooleanFunction m}
    (hg : Monotone g) (hr : ∀ j, ∃ x, IsSensitiveCoord g x j) :
    ∃ f : BooleanFunction (2 * r + (2 * r).choose r * m), Monotone f ∧
      sensitivity f = r + sensitivity g ∧ certificateComplexity f = r + certificateComplexity g ∧
      ∀ i, ∃ x, IsSensitiveCoord f x i := by
  let e : Layout r m (2 * r + (2 * r).choose r * m) :=
    Fintype.equivFinOfCardEq (by simp [card_weightLayer])
  obtain ⟨x, hx⟩ := hr ⟨0, hm⟩
  have hs : Surjective g := fun b => if hb : g x = b then ⟨x, hb⟩ else
    ⟨_, (Bool.not_eq_iff.mpr (Ne.symm hx)).symm.trans (Bool.not_eq_iff.mpr hb)⟩
  have hp : 1 ≤ sensitivity g :=
    (card_pos.mpr ⟨_, mem_sensitiveCoords.mpr hx⟩).trans_le (sensitivityAt_le_sensitivity g x)
  have hf := read_mono e hg
  have hub : sensitivity (read e g) ≤ r + sensitivity g := by
    rw [← certificateComplexity_eq_sensitivity_of_monotone hf,
      ← certificateComplexity_eq_sensitivity_of_monotone hg]
    exact Finset.sup_le fun y _ =>
      if h : weight (y ∘ addr e) = r then certificate_middle e g y h else
      certificateComplexity_eq_sensitivity_of_monotone hg ▸
        (certificate_outside e g y h).trans (Nat.add_le_add_left hp _)
  have he := hub.antisymm (sensitivity_lower e g)
  exact ⟨read e g, hf, he, by
    rw [certificateComplexity_eq_sensitivity_of_monotone hf,
      certificateComplexity_eq_sensitivity_of_monotone hg, he], all_relevant e hr hs⟩

/-- Four data bits at every middle-layer address suffice for sensitivity r + 2.
The function depends on every coordinate and has the same certificate complexity. -/
theorem exists_monotone_of_sensitivity_add_two (r : ℕ) :
    ∃ f : BooleanFunction (2 * r + (2 * r).choose r * 4), Monotone f ∧ sensitivity f = r + 2 ∧
      certificateComplexity f = r + 2 ∧ ∀ i, ∃ x, IsSensitiveCoord f x i := by
  let g : BooleanFunction 4 := fun x => (x 0 && x 1) || (x 2 && x 3)
  have hm : Monotone g := fun _ _ h =>
    sup_le_sup (inf_le_inf (h 0) (h 1)) (inf_le_inf (h 2) (h 3))
  have hr : ∀ i, ∃ x, IsSensitiveCoord g x i := fun i =>
    ⟨fun j => decide (j.val / 2 = i.val / 2), by
      unfold g
      revert i
      decide⟩
  have hs : sensitivity g = 2 := by
    unfold g
    decide
  simpa only [certificateComplexity_eq_sensitivity_of_monotone hm, hs] using
    exists_monotone_address_composition r (by decide : 0 < 4) hm hr

end Cslib.QueryComplexity
