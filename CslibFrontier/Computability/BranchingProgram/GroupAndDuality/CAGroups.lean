/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.GroupAndDuality.Duality
public import Mathlib.GroupTheory.SpecificGroups.Alternating
import CslibFrontier.Foundations.GroupTheory.Perm.FiveCycle
import Mathlib.Tactic.Group

/-!
# Concrete CA-group and TI-centralizer proofs for `S₃`, `A₄`, and `A₅`

This module proves that `S₃ = Equiv.Perm (Fin 3)`, `A₄ = alternatingGroup (Fin 4)`, and
`A₅ = alternatingGroup (Fin 5)` are CA-groups (every non-identity element has an abelian
centralizer) and hence TI-centralizer groups by `IsCAGroup.isTICentralizerGroup`.

## Main results

* `Cslib.BranchingPrograms.GroupAndDuality.isCAGroup_perm3`,
  `Cslib.BranchingPrograms.GroupAndDuality.isTICentralizerGroup_perm3`: `S₃` is CA and
  TI-centralizer.
* `Cslib.BranchingPrograms.GroupAndDuality.isCAGroup_alternating4`,
  `Cslib.BranchingPrograms.GroupAndDuality.isTICentralizerGroup_alternating4`: `A₄` is CA and
  TI-centralizer.
* `Cslib.BranchingPrograms.GroupAndDuality.isCAGroup_alternating5`,
  `Cslib.BranchingPrograms.GroupAndDuality.isTICentralizerGroup_alternating5`: `A₅` is CA and
  TI-centralizer.
-/

public section

namespace Cslib.BranchingPrograms.GroupAndDuality

open Equiv Equiv.Perm

/-- `S₃ = Perm (Fin 3)` is a CA-group (hence a TI-centralizer group). -/
theorem isCAGroup_perm3 : IsCAGroup (Perm (Fin 3)) := by
  have h : ∀ a x y : Perm (Fin 3), a ≠ 1 → a * x = x * a → a * y = y * a → x * y = y * x := by
    decide
  intro a ha x hx y hy
  exact h a x y ha (Subgroup.mem_centralizer_singleton_iff.mp hx).symm.eq
    (Subgroup.mem_centralizer_singleton_iff.mp hy).symm.eq

theorem isTICentralizerGroup_perm3 : IsTICentralizerGroup (Perm (Fin 3)) :=
  isCAGroup_perm3.isTICentralizerGroup

/-- A permutation commuting with `p` matches `p ^ k` on the entire `p`-orbit of `x0`
once it matches `p ^ k` at `x0`. -/
private theorem perm_comm_apply_eq_pow {α : Type*} {p z : Perm α}
    (h : p * z = z * p) {x0 : α} {k m : ℕ} (hx : z x0 = (p ^ k) x0) :
    z ((p ^ m) x0) = (p ^ k) ((p ^ m) x0) := by
  have hm : (p ^ m) * z = z * (p ^ m) := Commute.pow_left h m
  have h1 : (p ^ m) (z x0) = z ((p ^ m) x0) := congrArg (fun q : Perm α => q x0) hm
  rw [← h1, hx, ← Perm.mul_apply, ← Perm.mul_apply, ← pow_add, ← pow_add, add_comm]

/-- Helper: conjugating inside `S_w` suffices to prove centralizer abelianness inside `A_w`. -/
private theorem centralizer_abelian_alternating_of_perm_conj {w : ℕ}
    {a r : alternatingGroup (Fin w)}
    (hct : r.val.cycleType = a.val.cycleType)
    (hr : ∀ x y : alternatingGroup (Fin w),
      (r : Perm (Fin w)) * x.val = x.val * r.val →
      (r : Perm (Fin w)) * y.val = y.val * r.val →
      x.val * y.val = y.val * x.val) :
    ∀ x ∈ Subgroup.centralizer ({a} : Set (alternatingGroup (Fin w))),
      ∀ y ∈ Subgroup.centralizer ({a} : Set (alternatingGroup (Fin w))), x * y = y * x := by
  obtain ⟨u, hc⟩ := Equiv.Perm.isConj_iff_cycleType_eq.mpr hct
  let c : Perm (Fin w) := (u : Perm (Fin w))
  have hca : c * r.val * c⁻¹ = a.val := by
    rw [show c * r.val = a.val * c from hc, mul_inv_cancel_right]
  let conjA (z : alternatingGroup (Fin w)) : alternatingGroup (Fin w) :=
    ⟨c⁻¹ * z.val * c, by
      rw [mem_alternatingGroup, map_mul, map_mul, map_inv, z.property]
      group⟩
  have hcomm (z : alternatingGroup (Fin w))
      (hz : z ∈ Subgroup.centralizer ({a} : Set (alternatingGroup (Fin w)))) :
      r.val * (conjA z).val = (conjA z).val * r.val := by
    have haz : a.val * z.val = z.val * a.val :=
      congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.mp hz).symm.eq
    calc r.val * (c⁻¹ * z.val * c) = c⁻¹ * ((c * r.val * c⁻¹) * z.val) * c := by group
      _ = c⁻¹ * (a.val * z.val) * c := by rw [hca]
      _ = c⁻¹ * (z.val * a.val) * c := by rw [haz]
      _ = c⁻¹ * (z.val * (c * r.val * c⁻¹)) * c := by rw [← hca]
      _ = (c⁻¹ * z.val * c) * r.val := by group
  intro x hx y hy
  have hxy := hr (conjA x) (conjA y) (hcomm x hx) (hcomm y hy)
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  calc x.val * y.val = c * ((c⁻¹ * x.val * c) * (c⁻¹ * y.val * c)) * c⁻¹ := by group
    _ = c * ((c⁻¹ * y.val * c) * (c⁻¹ * x.val * c)) * c⁻¹ := by rw [hxy]
    _ = y.val * x.val := by group

/-- Helper: products of 2 swaps lie in `alternatingGroup (Fin w)`. -/
private theorem mem_alt_two {w : ℕ} {i j k l : Fin w} (h1 : i ≠ j) (h2 : k ≠ l) :
    Equiv.swap i j * Equiv.swap k l ∈ alternatingGroup (Fin w) := by
  rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2]
  rfl

/-- Two even permutations that agree outside a set of cardinality at most `2` are equal. -/
private theorem eq_of_mem_alt_agree_outside {α : Type*} [Fintype α] [DecidableEq α]
    {v : Perm α} {z : alternatingGroup α} (hv : v ∈ alternatingGroup α)
    {S : Finset α} (hS : S.card ≤ 2) (hagree : ∀ i, i ∉ S → z.val i = v i) :
    z.val = v := by
  have hu : v⁻¹ * z.val = 1 := by
    have hsub : (v⁻¹ * z.val).supportFinset ⊆ S := fun i hi => by
      by_contra hnot
      simp only [Equiv.Perm.mem_supportFinset_iff, Perm.mul_apply, hagree i hnot,
        Perm.inv_def, Equiv.symm_apply_apply, ne_eq, not_true_eq_false] at hi
    have hcard : (v⁻¹ * z.val).supportFinset.card ≤ 2 := (Finset.card_le_card hsub).trans hS
    rcases Nat.le_succ_iff.mp hcard with hle1 | h2
    · exact Equiv.Perm.card_supportFinset_le_one.mp hle1
    · obtain ⟨x, y, hxy, heq⟩ := Equiv.Perm.card_supportFinset_eq_two.mp h2
      have hsign : Perm.sign (v⁻¹ * z.val) = 1 := mul_mem (inv_mem hv) z.property
      rw [heq, Perm.sign_swap hxy] at hsign
      exact absurd hsign (by decide)
  calc z.val = v * (v⁻¹ * z.val) := by group
    _ = v := by rw [hu, mul_one]

/-- Every non-identity even permutation on `≤ 5` points has cycle type `{5}`, `{3}`, or `{2, 2}`. -/
private theorem cycleType_alternating_le_five {w : ℕ} (hw : w ≤ 5) {a : alternatingGroup (Fin w)}
    (ha : a ≠ 1) :
    a.val.cycleType = {5} ∨ a.val.cycleType = {3} ∨ a.val.cycleType = {2, 2} := by
  have hsum : a.val.cycleType.sum ≤ 5 := by
    rw [Equiv.Perm.sum_cycleType]
    exact (Finset.card_le_univ _).trans (by simpa only [Fintype.card_fin] using hw)
  have hge2 : ∀ k ∈ a.val.cycleType, 2 ≤ k := fun _ hk => Equiv.Perm.two_le_of_mem_cycleType hk
  have hne0 : a.val.cycleType ≠ 0 := fun h => ha (Subtype.ext (Equiv.Perm.cycleType_eq_zero.mp h))
  have hsign : Perm.sign a.val = 1 := a.property
  rw [Equiv.Perm.sign_of_cycleType] at hsign
  obtain ⟨l, hl⟩ := Quotient.exists_rep a.val.cycleType
  change (l : Multiset ℕ) = a.val.cycleType at hl
  rw [← hl] at hsum hge2 hne0 hsign ⊢
  match l with
  | [] => exact absurd rfl hne0
  | [k] =>
    have hk : 2 ≤ k := hge2 k (by simp)
    simp only [Multiset.sum_coe, Multiset.coe_card, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil] at hsum hsign
    have : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact absurd hsign (by decide)
    · exact Or.inr (Or.inl rfl)
    · exact absurd hsign (by decide)
    · exact Or.inl rfl
  | [k1, k2] =>
    have hk1 : 2 ≤ k1 := hge2 k1 (by simp)
    have hk2 : 2 ≤ k2 := hge2 k2 (by simp)
    simp only [Multiset.sum_coe, Multiset.coe_card, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil] at hsum hsign
    have : (k1 = 2 ∧ k2 = 2) ∨ (k1 = 2 ∧ k2 = 3) ∨ (k1 = 3 ∧ k2 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr (Or.inr rfl)
    · exact absurd hsign (by decide)
    · exact absurd hsign (by decide)
  | k1 :: k2 :: k3 :: t =>
    have hk1 : 2 ≤ k1 := hge2 k1 (by simp)
    have hk2 : 2 ≤ k2 := hge2 k2 (by simp)
    have hk3 : 2 ≤ k3 := hge2 k3 (by simp)
    simp only [Multiset.sum_coe, List.sum_cons] at hsum
    omega

/-- If `r ∈ A_w` shares `a`'s cycle type and acts transitively via `i ↦ (r ^ i) x0` outside a set
`S` of size `≤ 2` that no `r`-commuting element maps `x0` into, then `C_{A_w}(a)` is abelian. -/
private theorem centralizer_abelian_of_cyclic_orbit {w : ℕ} {a : alternatingGroup (Fin w)}
    {p : Perm (Fin w)} (hp : p ∈ alternatingGroup (Fin w))
    (hct : p.cycleType = a.val.cycleType) {x0 : Fin w} {S : Finset (Fin w)} (hS : S.card ≤ 2)
    (h0 : ∀ i : Fin w, i ∉ S → (p ^ i.val) x0 = i)
    (hz0 : ∀ z : alternatingGroup (Fin w), p * z.val = z.val * p → z.val x0 ∉ S) :
    ∀ x ∈ Subgroup.centralizer ({a} : Set (alternatingGroup (Fin w))),
      ∀ y ∈ Subgroup.centralizer ({a} : Set (alternatingGroup (Fin w))), x * y = y * x :=
  centralizer_abelian_alternating_of_perm_conj (r := ⟨p, hp⟩) hct fun x y hx hy => by
    have hx' := eq_of_mem_alt_agree_outside (pow_mem hp _) hS fun i hi => by
      simpa only [h0 i hi] using perm_comm_apply_eq_pow hx (h0 _ (hz0 x hx)).symm (m := i.val)
    have hy' := eq_of_mem_alt_agree_outside (pow_mem hp _) hS fun i hi => by
      simpa only [h0 i hi] using perm_comm_apply_eq_pow hy (h0 _ (hz0 y hy)).symm (m := i.val)
    rw [hx', hy', ← pow_add, ← pow_add, add_comm]

/-- Two even permutations commuting with `r` that agree at `x0` and outside `S ∪ {x0, r x0}`
(`|S| ≤ 2`) are equal. -/
private theorem eq_of_comm_agree01 {α : Type*} [Fintype α] [DecidableEq α]
    {r v : Perm α} {z : alternatingGroup α} (hv : v ∈ alternatingGroup α)
    (hrz : r * z.val = z.val * r) (hrv : r * v = v * r)
    {x0 : α} (h0 : z.val x0 = v x0) {S : Finset α} (hS : S.card ≤ 2)
    (hrest : ∀ i, i ∉ S → i ≠ x0 → i ≠ r x0 → z.val i = v i) : z.val = v :=
  eq_of_mem_alt_agree_outside hv hS fun i hi => by
    by_cases hix : i = x0
    · exact hix ▸ h0
    · by_cases hir : i = r x0
      · subst hir
        have hz1 := (congrArg (fun q : Perm α => q x0) hrz).symm
        have hv1 := (congrArg (fun q : Perm α => q x0) hrv).symm
        exact hz1.trans ((congrArg r h0).trans hv1.symm)
      · exact hrest i hi hix hir

/-- Helper: in `A₄`, every even permutation commuting with `(0 1)(2 3)` lies in `V₄`. -/
private theorem a4_r22_comm_mem (z : alternatingGroup (Fin 4))
    (hrz : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3) * z.val =
      z.val * (Equiv.swap 0 1 * Equiv.swap 2 3)) :
    z.val = 1 ∨ z.val = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
      z.val = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ z.val = Equiv.swap 0 3 * Equiv.swap 1 2 := by
  let r : Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hstep (v : Perm (Fin 4)) (hv_alt : v ∈ alternatingGroup (Fin 4)) (hrv : r * v = v * r)
      (h0 : z.val 0 = v 0) : z.val = v :=
    eq_of_comm_agree01 hv_alt hrz hrv h0 (S := {2, 3}) (by decide) fun i hi h0' h1' => by
      fin_cases i
      · exact absurd rfl h0'
      · exact absurd (by decide) h1'
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
  match hz0 : z.val 0 with
  | 0 => exact Or.inl (hstep 1 (one_mem _) (by decide) hz0)
  | 1 => exact Or.inr (Or.inl (hstep r (mem_alt_two (by decide) (by decide)) (by decide) hz0))
  | 2 => exact Or.inr (Or.inr (Or.inl (hstep (Equiv.swap 0 2 * Equiv.swap 1 3)
      (mem_alt_two (by decide) (by decide)) (by decide) hz0)))
  | 3 => exact Or.inr (Or.inr (Or.inr (hstep (Equiv.swap 0 3 * Equiv.swap 1 2)
      (mem_alt_two (by decide) (by decide)) (by decide) hz0)))

/-- `A₄ = alternatingGroup (Fin 4)` is a CA-group (hence a TI-centralizer group). -/
theorem isCAGroup_alternating4 : IsCAGroup (alternatingGroup (Fin 4)) := by
  intro a ha
  rcases cycleType_alternating_le_five (by omega) ha with h5 | h3 | h22
  · exfalso
    have hsum : a.val.cycleType.sum ≤ 4 := by
      rw [Equiv.Perm.sum_cycleType]
      exact (Finset.card_le_univ _).trans (by simp)
    rw [h5] at hsum
    simp at hsum
  · let p3 : Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 0 1
    have h3c : p3.IsThreeCycle :=
      Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
    refine centralizer_abelian_of_cyclic_orbit h3c.mem_alternatingGroup
      (h3c.cycleType.trans h3.symm) (x0 := 0) (S := {3}) (by decide) (by decide) fun z hrz => ?_
    have hz3 : z.val 3 = 3 := (by decide : ∀ i : Fin 4, p3 i = i → i = 3) _
      (congrArg (fun q : Perm (Fin 4) => q 3) hrz)
    simp [hz3 ▸ z.val.injective.ne (by decide : (0 : Fin 4) ≠ 3)]
  · refine centralizer_abelian_alternating_of_perm_conj
      (r := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, mem_alt_two (by decide) (by decide)⟩)
      ((Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)).trans h22.symm)
      fun x y hx hy => ?_
    rcases a4_r22_comm_mem x hx with h1 | h1 | h1 | h1 <;>
      rcases a4_r22_comm_mem y hy with h2 | h2 | h2 | h2 <;>
      rw [h1, h2] <;> decide

theorem isTICentralizerGroup_alternating4 : IsTICentralizerGroup (alternatingGroup (Fin 4)) :=
  isCAGroup_alternating4.isTICentralizerGroup

/-- In `A₅`, every even permutation commuting with `r = (0 1)(2 3)` lies in `V₄`. -/
private theorem a5_r22_comm_mem (z : alternatingGroup (Fin 5))
    (hrz : (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) * z.val =
      z.val * (Equiv.swap 0 1 * Equiv.swap 2 3)) :
    z.val = 1 ∨ z.val = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
      z.val = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ z.val = Equiv.swap 0 3 * Equiv.swap 1 2 := by
  let r : Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hz4 : z.val 4 = 4 := (by decide : ∀ i : Fin 5, r i = i → i = 4) _
    (congrArg (fun q : Perm (Fin 5) => q 4) hrz)
  have hstep (v : Perm (Fin 5)) (hv_alt : v ∈ alternatingGroup (Fin 5)) (hrv : r * v = v * r)
      (h0 : z.val 0 = v 0) (hv4 : v 4 = 4) : z.val = v :=
    eq_of_comm_agree01 hv_alt hrz hrv h0 (S := {2, 3}) (by decide) fun i hi h0' h1' => by
      fin_cases i
      · exact absurd rfl h0'
      · exact absurd (by decide) h1'
      · exact absurd (by decide) hi
      · exact absurd (by decide) hi
      · exact hz4.trans hv4.symm
  match hz0 : z.val 0 with
  | 0 => exact Or.inl (hstep 1 (one_mem _) (by decide) hz0 rfl)
  | 1 => exact Or.inr (Or.inl (hstep r (mem_alt_two (by decide) (by decide))
      (by decide) hz0 (by decide)))
  | 2 => exact Or.inr (Or.inr (Or.inl (hstep (Equiv.swap 0 2 * Equiv.swap 1 3)
      (mem_alt_two (by decide) (by decide)) (by decide) hz0 (by decide))))
  | 3 => exact Or.inr (Or.inr (Or.inr (hstep (Equiv.swap 0 3 * Equiv.swap 1 2)
      (mem_alt_two (by decide) (by decide)) (by decide) hz0 (by decide))))
  | 4 => exact absurd (z.val.injective (hz0.trans hz4.symm)) (by decide)

/-- `A₅ = alternatingGroup (Fin 5)` is a CA-group (hence a TI-centralizer group). -/
theorem isCAGroup_alternating5 : IsCAGroup (alternatingGroup (Fin 5)) := by
  intro a ha
  rcases cycleType_alternating_le_five le_rfl ha with h5 | h3 | h22
  · let p5 : Perm (Fin 5) := ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3], by decide, by decide⟩
    have hr5_fc : Equiv.Perm.IsFiveCycle p5 := by
      rw [show p5 = ([0, 1, 2, 3, 4] : List (Fin 5)).formPerm by decide]
      exact Equiv.Perm.isFiveCycle_formPerm (by decide) rfl
    exact centralizer_abelian_of_cyclic_orbit hr5_fc.mem_alternatingGroup
      (hr5_fc.cycleType.trans h5.symm) (x0 := 0) (S := ∅) (by decide) (by decide)
      fun _ _ => by simp
  · let p3 : Perm (Fin 5) := Equiv.swap 0 2 * Equiv.swap 0 1
    have h3c : p3.IsThreeCycle :=
      Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)
    refine centralizer_abelian_of_cyclic_orbit h3c.mem_alternatingGroup
      (h3c.cycleType.trans h3.symm) (x0 := 0) (S := {3, 4}) (by decide) (by decide) fun z hrz => ?_
    have hne (c : Fin 5) (hc : p3 c = c) : z.val 0 ≠ c := fun h =>
      (by decide : (1 : Fin 5) ≠ 0)
        (z.val.injective ((congrArg (fun q : Perm (Fin 5) => q 0) hrz).symm.trans
          (h ▸ hc) |>.trans h.symm))
    simp [hne 3 (by decide), hne 4 (by decide)]
  · refine centralizer_abelian_alternating_of_perm_conj
      (r := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, mem_alt_two (by decide) (by decide)⟩)
      ((Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)).trans h22.symm)
      fun x y hx hy => ?_
    rcases a5_r22_comm_mem x hx with h1 | h1 | h1 | h1 <;>
      rcases a5_r22_comm_mem y hy with h2 | h2 | h2 | h2 <;>
      rw [h1, h2] <;> decide

theorem isTICentralizerGroup_alternating5 : IsTICentralizerGroup (alternatingGroup (Fin 5)) :=
  isCAGroup_alternating5.isTICentralizerGroup

end Cslib.BranchingPrograms.GroupAndDuality
