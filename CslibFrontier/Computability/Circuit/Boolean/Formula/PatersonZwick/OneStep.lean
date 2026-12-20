/-
Copyright (c) 2026 Nissan Hajaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nissan Hajaj, Alexey Cherepanov
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick.ThetaGap
import CslibFrontier.Computability.Circuit.Boolean.Formula.PatersonZwick.SmallCases
import CslibFrontier.Foundations.Data.List.SumIndicator
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# One-step weighted-twig formula shrinkage (`Γ = 25 / 16`)

Proves the binary-gate composition cases where both children have at least two leaves, the strong
structural induction over leaf count, and the global one-step weighted-twig shrinkage inequality
`pz_one_step_all`:
`8 * muSum1 V E + 25 * muExt E ≤ 16 * V.length * muExt E + 63`
for the clean-room rational two-weight twig potential `μ = 7 * L + 2 * tw`, after
[Paterson and Zwick, Section 2][PatersonZwick1993].

## Main results

* `Cslib.Circuits.Boolean.PatersonZwick.pz_one_step_all`: global one-step weighted-twig shrinkage
  inequality for every clean extended formula supported on a duplicate-free variable list `V`.

## Implementation notes

Binary gates are treated uniformly over polarity via `mkGate` and `fixGate`, with pointwise
potential-plus-slack weights `thetaVal` and `theta1`. The strong induction over leaf count
maintains the `Prop`-valued structure `PzInv`, separating:
* unadjusted shrinkage (`mu_le`) for all `2 ≤ L`,
* zero-defect slack-adjusted shrinkage (`omega_ge4`) for `L ≥ 4` outside `isXnor2Bool`,
* exact 3-leaf bounds (`three_leaf_mu`, `three_leaf_omega`), and
* the 2-variable defect classes (`bad2Var`, covering twigs and `isXnor2Bool`).

In the case where two 2-leaf twigs share both variables, `OrderedTwig` packages each twig's
canonical decomposition on `(a, b)` with a `.swap` symmetry, avoiding duplicated case analyses.

## References

* [M. S. Paterson and U. Zwick, *Shrinkage of de Morgan Formulae under
  Restriction*][PatersonZwick1993]
-/

public section

namespace Cslib.Circuits.Boolean.PatersonZwick

variable {n : Nat}

/-! ## Binary gates with two non-leaf children and global one-step induction -/

/-- Binary NNF gate parameterized by polarity (`true` for `.and`, `false` for `.or`). -/
private def mkGate (op : Bool) (l r : NnfFormula n) : NnfFormula n :=
  if op then l.and r else l.or r

/-- Cleaner gate combiner parameterized by polarity (`true` for `fixAnd`, `false` for `fixOr`). -/
private def fixGate (op : Bool) (El Er : ExtFormula n) : ExtFormula n :=
  if op then fixAnd clCore El Er else fixOr clCore El Er

/-- Pointwise potential-plus-slack weight for a single restriction `(i, val)`. -/
private def thetaVal (i : Fin n) (val : Bool) (E : ExtFormula n) : Nat :=
  8 * muExt (cleanRestrict1 i val E) + 16 * isLe1 (cleanRestrict1 i val E)

private def theta1 (i : Fin n) (E : ExtFormula n) : Nat :=
  8 * (muExt (cleanRestrict1 i false E) + muExt (cleanRestrict1 i true E)) +
  16 * (isLe1 (cleanRestrict1 i false E) + isLe1 (cleanRestrict1 i true E))

private def mu8 (i : Fin n) (E : ExtFormula n) : Nat :=
  8 * (muExt (cleanRestrict1 i false E) + muExt (cleanRestrict1 i true E))

private theorem cleanRestrict1_bin (op : Bool) (i : Fin n) (val : Bool) (l r : NnfFormula n) :
    cleanRestrict1 i val (.core (mkGate op l r)) =
      fixGate op (cleanRestrict1 i val (.core l)) (cleanRestrict1 i val (.core r)) := by
  cases op <;> simp [mkGate, fixGate, cleanRestrict1_and, cleanRestrict1_or]

private theorem thetaVal_eq_16_of_const {i : Fin n} {val cb : Bool} {E : ExtFormula n}
    (h : cleanRestrict1 i val E = .const cb) : thetaVal i val E = 16 := by
  simp [thetaVal, h, muExt]

private theorem theta1_eq_add (i : Fin n) (E : ExtFormula n) :
    theta1 i E = thetaVal i false E + thetaVal i true E := by
  simp only [theta1, thetaVal, Nat.mul_add]
  exact Nat.add_add_add_comm ..

private theorem mu_mkGate_of_two_le (op : Bool) {l r : NnfFormula n}
    (hl : 2 ≤ l.leafCount) (hr : 2 ≤ r.leafCount) :
    mu (mkGate op l r) = mu l + mu r := by
  cases op
  · exact (muExt_core_add_of_two_le hl hr).2
  · exact (muExt_core_add_of_two_le hl hr).1

private theorem binTheta_base (op : Bool) (i : Fin n) (val : Bool) (l r : NnfFormula n) :
    thetaVal i val (.core (mkGate op l r)) +
      (if isLe1 (cleanRestrict1 i val (.core l)) = 1 ∨
          isLe1 (cleanRestrict1 i val (.core r)) = 1 then 16 else 0) ≤
      8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) +
        16 * isLe1 (cleanRestrict1 i val (.core l)) +
        16 * isLe1 (cleanRestrict1 i val (.core r)) := by
  rw [thetaVal, cleanRestrict1_bin]
  cases op
  · exact fixOr_theta_base _ _
  · exact fixAnd_theta_base _ _

private theorem binTheta_le_side (op keepRight : Bool) (i : Fin n) (val : Bool)
    (l r : NnfFormula n) :
    thetaVal i val (.core (mkGate op l r)) ≤
      8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) +
        16 * isLe1 (cleanRestrict1 i val (.core (if keepRight then r else l))) := by
  rw [thetaVal, cleanRestrict1_bin]
  cases keepRight <;> cases op
  · exact fixOr_theta_le_L _ _
  · exact fixAnd_theta_le_L _ _
  · exact fixOr_theta_le_R _ _
  · exact fixAnd_theta_le_R _ _

private theorem binTheta_base_both (op : Bool) (i : Fin n) (val : Bool) (l r : NnfFormula n) :
    thetaVal i val (.core (mkGate op l r)) ≤
      8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) +
        (if isLe1 (cleanRestrict1 i val (.core l)) = 1 ∧
            isLe1 (cleanRestrict1 i val (.core r)) = 1 then 16 else 0) := by
  have hb := binTheta_base op i val l r
  have hl := isLe1_le_one (cleanRestrict1 i val (.core l))
  have hr := isLe1_le_one (cleanRestrict1 i val (.core r))
  generalize thetaVal i val (.core (mkGate op l r)) = tv at hb ⊢
  generalize 8 * (muExt (cleanRestrict1 i val (.core l)) +
    muExt (cleanRestrict1 i val (.core r))) = m at hb ⊢
  generalize isLe1 (cleanRestrict1 i val (.core l)) = a at hb hl ⊢
  generalize isLe1 (cleanRestrict1 i val (.core r)) = b at hb hr ⊢
  split_ifs at hb ⊢ <;> omega

private theorem binTheta_zero_of_isLe1_zero (op : Bool) (i : Fin n) (val : Bool)
    (l r : NnfFormula n)
    (h0 : isLe1 (cleanRestrict1 i val (.core l)) = 0 ∨
      isLe1 (cleanRestrict1 i val (.core r)) = 0) :
    thetaVal i val (.core (mkGate op l r)) ≤
      8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) := by
  have hb := binTheta_base_both op i val l r
  rcases h0 with h | h <;>
    simp only [h, Nat.zero_ne_one, false_and, and_false, ↓reduceIte, Nat.add_zero] at hb <;>
    exact hb

private theorem sum_theta_eq (V : List (Fin n)) (E : ExtFormula n) :
    (V.map fun i => theta1 i E).sum = 8 * muSum1 V E + 16 * kLe1 V E := by
  unfold theta1
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]
  rfl

private theorem sum_mu8_eq (V : List (Fin n)) (E : ExtFormula n) :
    (V.map fun i => mu8 i E).sum = 8 * muSum1 V E := by
  simp only [mu8, List.sum_map_mul_left]
  rfl

private theorem occurs_eq_false_of_two {F : NnfFormula n} {a b u : Fin n}
    (hocc : ∀ v, occurs v F = true ↔ v = a ∨ v = b) (ha : u ≠ a) (hb : u ≠ b) :
    occurs u F = false :=
  Bool.eq_false_iff.mpr fun h => (hocc u).mp h |>.elim ha hb

private theorem theta1_le_mu8_of_not_occurs (op : Bool) (i : Fin n)
    (l r : NnfFormula n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hno : (IsClean l ∧ occurs i l = false) ∨ (IsClean r ∧ occurs i r = false)) :
    theta1 i (.core (mkGate op l r)) ≤ mu8 i (.core l) + mu8 i (.core r) := by
  have hstep (val : Bool) := binTheta_zero_of_isLe1_zero op i val l r <| hno.imp
    (fun ⟨hcl, h⟩ => (cleanRestrict1_of_not_occurs i val l hcl h).symm ▸ isLe1_of_two_le hl2)
    (fun ⟨hcr, h⟩ => (cleanRestrict1_of_not_occurs i val r hcr h).symm ▸ isLe1_of_two_le hr2)
  have h0 := hstep false
  have h1 := hstep true
  rw [theta1_eq_add]
  unfold mu8
  omega

private theorem bin_omega_of_pointwise (V : List (Fin n)) (op : Bool)
    (l r : NnfFormula n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hSl : 8 * muSum1 V (.core l) + 25 * mu l ≤ 16 * V.length * mu l)
    (hSr : 8 * muSum1 V (.core r) + 25 * mu r ≤ 16 * V.length * mu r)
    (bonus pen : Fin n → Nat)
    (hpt : ∀ i ∈ V, theta1 i (.core (mkGate op l r)) + bonus i ≤
      mu8 i (.core l) + mu8 i (.core r) + pen i)
    (hbal : (V.map pen).sum ≤ (V.map bonus).sum) :
    8 * muSum1 V (.core (mkGate op l r)) +
      25 * mu (mkGate op l r) +
      16 * kLe1 V (.core (mkGate op l r)) ≤
      16 * V.length * mu (mkGate op l r) := by
  have hsum := List.sum_le_sum hpt
  rw [List.sum_map_add, sum_theta_eq, List.sum_map_add, List.sum_map_add, sum_mu8_eq,
    sum_mu8_eq] at hsum
  rw [mu_mkGate_of_two_le op hl2 hr2, Nat.mul_add (16 * V.length), Nat.mul_add 25]
  omega

private theorem theta1_le_side (op keepRight : Bool) (i : Fin n) (l r : NnfFormula n) :
    theta1 i (.core (mkGate op l r)) ≤
      mu8 i (.core l) + mu8 i (.core r) +
      16 * (isLe1 (cleanRestrict1 i false (.core (if keepRight then r else l))) +
            isLe1 (cleanRestrict1 i true (.core (if keepRight then r else l)))) := by
  have h0 := binTheta_le_side op keepRight i false l r
  have h1 := binTheta_le_side op keepRight i true l r
  rw [theta1_eq_add]
  unfold mu8
  omega

private theorem two_ge2_omega_side (V : List (Fin n)) (op keepRight : Bool)
    (l r : NnfFormula n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount) :
    8 * muSum1 V (.core (mkGate op l r)) +
      16 * kLe1 V (.core (mkGate op l r)) ≤
      8 * muSum1 V (.core l) + 8 * muSum1 V (.core r) +
        16 * kLe1 V (.core (if keepRight then r else l)) ∧
    mu (mkGate op l r) = mu l + mu r := by
  refine ⟨?_, mu_mkGate_of_two_le op hl2 hr2⟩
  have hsum := List.sum_le_sum fun i (_ : i ∈ V) => theta1_le_side op keepRight i l r
  rw [sum_theta_eq, List.sum_map_add, List.sum_map_add, sum_mu8_eq, sum_mu8_eq,
    List.sum_map_mul_left] at hsum
  exact hsum

private theorem exists_third_not_occurs (V : List (Fin n)) (B T : NnfFormula n)
    (hbad : IsBad2Var V B) (h3 : ThreeLeafStats V T) :
    ∃ x ∈ V, ∃ β : Bool, occurs x B = false ∧ isLe1 (cleanRestrict1 x β (.core T)) = 1 := by
  obtain ⟨a, b, hvars⟩ := hbad.exists_vars
  obtain ⟨c1, c2, c3, _, _, _, hc1V, hc2V, hc3V, ⟨β1, hb1⟩, ⟨β2, hb2⟩, ⟨β3, hb3⟩⟩ := h3.three_vars
  by_cases h1 : c1 ≠ a ∧ c1 ≠ b
  · exact ⟨c1, hc1V, β1, occurs_eq_false_of_two hvars.occurs_iff h1.1 h1.2, hb1⟩
  · by_cases h2 : c2 ≠ a ∧ c2 ≠ b
    · exact ⟨c2, hc2V, β2, occurs_eq_false_of_two hvars.occurs_iff h2.1 h2.2, hb2⟩
    · have h3_ne : c3 ≠ a ∧ c3 ≠ b := by
        constructor <;> intro h <;> subst h <;> simp_all [Ne.symm]
      exact ⟨c3, hc3V, β3, occurs_eq_false_of_two hvars.occurs_iff h3_ne.1 h3_ne.2, hb3⟩

private theorem bad2Var_threeLeaf_omega (V : List (Fin n)) (hnd : V.Nodup)
    (op badOnLeft : Bool) (l r : NnfFormula n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hcB : IsClean (if badOnLeft then l else r))
    (hbad : IsBad2Var V (if badOnLeft then l else r))
    (h3 : ThreeLeafStats V (if badOnLeft then r else l)) :
    8 * muSum1 V (.core (mkGate op l r)) +
      25 * mu (mkGate op l r) +
      16 * kLe1 V (.core (mkGate op l r)) ≤
      16 * V.length * mu (mkGate op l r) := by
  set B := if badOnLeft then l else r
  set T := if badOnLeft then r else l
  have hSB := hbad.mu_le
  have hT_om := h3.omega_le
  have hB2 : 2 ≤ B.leafCount := by cases badOnLeft <;> assumption
  obtain ⟨x, hxV, β, hxnot, hTx⟩ := exists_third_not_occurs V B T hbad h3
  have hmu_eq : mu l + mu r = mu B + mu T := by cases badOnLeft <;> simp [B, T, Nat.add_comm]
  have hsum_eq : muSum1 V (.core l) + muSum1 V (.core r) =
      muSum1 V (.core B) + muSum1 V (.core T) := by
    cases badOnLeft <;> simp [B, T, Nat.add_comm]
  have hpt : ∀ i ∈ V,
      theta1 i (.core (mkGate op l r)) + (if i = x then 16 else 0) ≤
      mu8 i (.core l) + mu8 i (.core r) +
      16 * (isLe1 (cleanRestrict1 i false (.core T)) +
            isLe1 (cleanRestrict1 i true (.core T))) := fun i _ => by
    by_cases hix : i = x
    · subst hix
      rw [ite_eq_left rfl, theta1_eq_add]
      have hle0 : isLe1 (cleanRestrict1 i β (.core B)) = 0 :=
        (cleanRestrict1_of_not_occurs i β B hcB hxnot).symm ▸ isLe1_of_two_le hB2
      have h0 : thetaVal i β (.core (mkGate op l r)) + 16 ≤
          8 * (muExt (cleanRestrict1 i β (.core l)) + muExt (cleanRestrict1 i β (.core r))) +
          16 * isLe1 (cleanRestrict1 i β (.core T)) := by
        have hb := binTheta_base op i β l r
        cases badOnLeft <;> simp only [B, T, Bool.false_eq_true, ↓reduceIte] at hle0 hTx ⊢
        · rw [hle0, hTx, ite_eq_left (Or.inl rfl), Nat.mul_zero, Nat.add_zero] at hb
          rwa [hTx]
        · rw [hle0, hTx, ite_eq_left (Or.inr rfl), Nat.mul_zero, Nat.add_zero] at hb
          rwa [hTx]
      have h1 := binTheta_le_side op badOnLeft i (!β) l r
      change thetaVal i (!β) _ ≤ _ + 16 * isLe1 (cleanRestrict1 i (!β) (.core T)) at h1
      unfold mu8
      cases β <;> simp only [Bool.not_false, Bool.not_true] at h1 <;> omega
    · rw [ite_eq_right hix, Nat.add_zero]
      exact theta1_le_side op badOnLeft i l r
  have hsum := List.sum_le_sum hpt
  rw [List.sum_map_add, sum_theta_eq, List.sum_map_ite_eq_of_nodup hnd, ite_eq_left hxV,
    List.sum_map_add, List.sum_map_add, sum_mu8_eq, sum_mu8_eq, List.sum_map_mul_left] at hsum
  change 8 * muSum1 V (.core _) + 16 * kLe1 V (.core _) + 16 ≤
    8 * muSum1 V (.core l) + 8 * muSum1 V (.core r) + 16 * kLe1 V (.core T) at hsum
  rw [mu_mkGate_of_two_le op hl2 hr2, hmu_eq, Nat.mul_add (16 * V.length), Nat.mul_add 25]
  omega

private theorem bad2Var_disjoint_omega (V : List (Fin n)) (op : Bool)
    (l r : NnfFormula n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hcl : IsClean l) (hcr : IsClean r)
    (hSl : 8 * muSum1 V (.core l) + 25 * mu l ≤ 16 * V.length * mu l)
    (hSr : 8 * muSum1 V (.core r) + 25 * mu r ≤ 16 * V.length * mu r)
    (hdisj : ∀ i ∈ V, occurs i l = false ∨ occurs i r = false) :
    8 * muSum1 V (.core (mkGate op l r)) +
      25 * mu (mkGate op l r) +
      16 * kLe1 V (.core (mkGate op l r)) ≤
      16 * V.length * mu (mkGate op l r) :=
  bin_omega_of_pointwise V op l r hl2 hr2 hSl hSr (fun _ => 0) (fun _ => 0)
    (fun i hi => by
      simpa only [Nat.add_zero] using theta1_le_mu8_of_not_occurs op i l r hl2 hr2
        ((hdisj i hi).imp (And.intro hcl) (And.intro hcr)))
    le_rfl

private theorem share1_unique_var_pt (op litOnLeft : Bool) (l r : NnfFormula n)
    (x i : Fin n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hcl : IsClean l) (hcr : IsClean r)
    (hocc_x : occurs x (if litOnLeft then r else l) = true)
    (hnot_i : occurs i (if litOnLeft then r else l) = false)
    (hw : ∃ val lit, cleanRestrict1 i val (.core (if litOnLeft then l else r)) = .core lit ∧
      leafVar? lit = some x) :
    theta1 i (.core (mkGate op l r)) + 56 ≤
      mu8 i (.core l) + mu8 i (.core r) := by
  obtain ⟨val, lit, hlit, hvlit⟩ := hw
  have hleaf : isLeaf lit = true := isLeaf_of_leafVar? hvlit
  set sib := if litOnLeft then r else l
  have hsib_eq (b : Bool) : cleanRestrict1 i b (.core sib) = .core sib :=
    cleanRestrict1_of_not_occurs i b sib (by cases litOnLeft <;> assumption) hnot_i
  have hcore : thetaVal i val (.core (mkGate op l r)) + 56 ≤
      8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) := by
    have h72 : thetaVal i val (.core (mkGate op l r)) + 72 ≤
        8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) +
          16 * isLe1 (cleanRestrict1 i val (.core l)) +
          16 * isLe1 (cleanRestrict1 i val (.core r)) := by
      rw [thetaVal, cleanRestrict1_bin]
      cases litOnLeft <;>
        simp only [sib, Bool.false_eq_true, ↓reduceIte] at hlit hsib_eq hocc_x ⊢ <;>
        rw [hlit, hsib_eq val] <;> cases op
      · exact fixOr_theta_litR_occurs l lit x hl2 hvlit hocc_x
      · exact fixAnd_theta_litR_occurs l lit x hl2 hvlit hocc_x
      · exact fixOr_theta_litL_occurs lit r x hvlit hr2 hocc_x
      · exact fixAnd_theta_litL_occurs lit r x hvlit hr2 hocc_x
    cases litOnLeft <;> simp only [sib, Bool.false_eq_true, ↓reduceIte] at hlit hsib_eq
    · rw [hsib_eq val, hlit, isLe1_of_two_le hl2, isLe1_of_leaf hleaf] at h72
      rw [hsib_eq val, hlit]
      omega
    · rw [hlit, hsib_eq val, isLe1_of_leaf hleaf, isLe1_of_two_le hr2] at h72
      rw [hlit, hsib_eq val]
      omega
  have hoth := binTheta_zero_of_isLe1_zero op i (!val) l r <| by
    cases litOnLeft <;> simp only [sib, Bool.false_eq_true, ↓reduceIte] at hsib_eq
    · exact Or.inl ((hsib_eq (!val)).symm ▸ isLe1_of_two_le hl2)
    · exact Or.inr ((hsib_eq (!val)).symm ▸ isLe1_of_two_le hr2)
  rw [theta1_eq_add]
  unfold mu8
  cases val <;> simp only [Bool.not_false, Bool.not_true] at hoth <;> omega

private theorem bad2Var_share1_omega (V : List (Fin n)) (hnd : V.Nodup) (op : Bool)
    (l r : NnfFormula n) (x y z : Fin n) (hyz : y ≠ z)
    (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount) (hcl : IsClean l) (hcr : IsClean r)
    (hSl : 8 * muSum1 V (.core l) + 25 * mu l ≤ 16 * V.length * mu l)
    (hSr : 8 * muSum1 V (.core r) + 25 * mu r ≤ 16 * V.length * mu r)
    (hlc : TwoVarCollapse V l x y) (hrc : TwoVarCollapse V r x z) :
    8 * muSum1 V (.core (mkGate op l r)) +
      25 * mu (mkGate op l r) +
      16 * kLe1 V (.core (mkGate op l r)) ≤
      16 * V.length * mu (mkGate op l r) := by
  refine bin_omega_of_pointwise V op l r hl2 hr2 hSl hSr
    (fun i => (if i = y then 56 else 0) + (if i = z then 56 else 0))
    (fun i => if i = x then 32 else 0) (fun i _ => ?_) ?_
  · by_cases hiy : i = y
    · subst hiy
      simp only [↓reduceIte, hyz, hlc.ne.symm, Nat.add_zero]
      exact share1_unique_var_pt op true l r x i hl2 hr2 hcl hcr
        ((hrc.occurs_iff x).mpr (Or.inl rfl))
        (occurs_eq_false_of_two hrc.occurs_iff hlc.ne.symm hyz) hlc.exists_lit_right
    · by_cases hiz : i = z
      · subst hiz
        simp only [hiy, ↓reduceIte, hrc.ne.symm, Nat.zero_add, Nat.add_zero]
        exact share1_unique_var_pt op false l r x i hl2 hr2 hcl hcr
          ((hlc.occurs_iff x).mpr (Or.inl rfl))
          (occurs_eq_false_of_two hlc.occurs_iff hrc.ne.symm hyz.symm) hrc.exists_lit_right
      · simp only [hiy, hiz, ↓reduceIte, Nat.add_zero]
        by_cases hix : i = x
        · subst hix
          rw [ite_eq_left rfl, theta1_eq_add]
          have hle (val : Bool) := (binTheta_base_both op i val l r).trans
            (Nat.add_le_add_left (show _ ≤ 16 by split_ifs <;> decide) _)
          have := hle false
          have := hle true
          unfold mu8
          omega
        · rw [ite_eq_right hix, Nat.add_zero]
          exact theta1_le_mu8_of_not_occurs op i l r hl2 hr2
            (Or.inl ⟨hcl, occurs_eq_false_of_two hlc.occurs_iff hix hiy⟩)
  · rw [List.sum_map_add]
    simp only [List.sum_map_ite_eq_of_nodup hnd, hlc.mem_left, hlc.mem_right, hrc.mem_right,
      ↓reduceIte]
    omega

private theorem same2_match_pt (op : Bool) (l r : NnfFormula n) (u w : Fin n)
    (h1l : ∀ val, isLe1 (cleanRestrict1 u val (.core l)) = 1)
    (h1r : ∀ val, isLe1 (cleanRestrict1 u val (.core r)) = 1)
    (hm : ∃ val ll lr, cleanRestrict1 u val (.core l) = .core ll ∧ leafVar? ll = some w ∧
      cleanRestrict1 u val (.core r) = .core lr ∧ leafVar? lr = some w) :
    theta1 u (.core (mkGate op l r)) ≤
      mu8 u (.core l) + mu8 u (.core r) := by
  obtain ⟨val, ll, lr, hll, hvll, hlr, hvlr⟩ := hm
  have hs : thetaVal u val (.core (mkGate op l r)) + 72 ≤
      8 * (muExt (.core ll) + muExt (.core lr)) +
        16 * isLe1 (.core ll) + 16 * isLe1 (.core lr) := by
    rw [thetaVal, cleanRestrict1_bin, hll, hlr]
    cases op
    · exact fixOr_theta_same_litVar ll lr w hvll hvlr
    · exact fixAnd_theta_same_litVar ll lr w hvll hvlr
  rw [isLe1_of_leaf (isLeaf_of_leafVar? hvll), isLe1_of_leaf (isLeaf_of_leafVar? hvlr)] at hs
  have hoth := binTheta_base_both op u (!val) l r
  simp only [h1l (!val), h1r (!val), and_self, ↓reduceIte] at hoth
  rw [theta1_eq_add]
  unfold mu8
  cases val <;> simp only [Bool.not_false, Bool.not_true] at hoth <;> rw [hll, hlr] <;> omega

private theorem same2_match_bad2Var (V : List (Fin n)) (op : Bool)
    (l r : NnfFormula n) (a b : Fin n)
    (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount) (hcl : IsClean l)
    (hSl : 8 * muSum1 V (.core l) + 25 * mu l ≤ 16 * V.length * mu l)
    (hSr : 8 * muSum1 V (.core r) + 25 * mu r ≤ 16 * V.length * mu r)
    (hlc : TwoVarCollapse V l a b) (hrc : TwoVarCollapse V r a b)
    (hma : ∃ val ll lr, cleanRestrict1 a val (.core l) = .core ll ∧ leafVar? ll = some b ∧
      cleanRestrict1 a val (.core r) = .core lr ∧ leafVar? lr = some b)
    (hmb : ∃ val ll lr, cleanRestrict1 b val (.core l) = .core ll ∧ leafVar? ll = some a ∧
      cleanRestrict1 b val (.core r) = .core lr ∧ leafVar? lr = some a) :
    8 * muSum1 V (.core (mkGate op l r)) +
      25 * mu (mkGate op l r) +
      16 * kLe1 V (.core (mkGate op l r)) ≤
      16 * V.length * mu (mkGate op l r) := by
  refine bin_omega_of_pointwise V op l r hl2 hr2 hSl hSr (fun _ => 0) (fun _ => 0)
    (fun i _ => ?_) le_rfl
  rw [Nat.add_zero, Nat.add_zero]
  by_cases hia : i = a
  · exact hia ▸ same2_match_pt op l r a b hlc.isLe1_left hrc.isLe1_left hma
  · by_cases hib : i = b
    · exact hib ▸ same2_match_pt op l r b a hlc.isLe1_right hrc.isLe1_right hmb
    · exact theta1_le_mu8_of_not_occurs op i l r hl2 hr2
        (Or.inl ⟨hcl, occurs_eq_false_of_two hlc.occurs_iff hia hib⟩)

/-! ### Two twigs on the same pair of variables -/

/-- Canonical decomposition of a clean 2-leaf twig `t` on ordered distinct variables `(a, b)`. -/
private structure OrderedTwig (t : NnfFormula n) (a b : Fin n) where
  /-- Gate polarity (`true` for `.and`, `false` for `.or`). -/
  op : Bool
  /-- Satisfying assignment for the `a`-literal. -/
  va : Bool
  /-- Satisfying assignment for the `b`-literal. -/
  vb : Bool
  /-- Literal child on variable `a`. -/
  la : NnfFormula n
  /-- Literal child on variable `b`. -/
  lb : NnfFormula n
  /-- Left syntactic child of `t`. -/
  lx : NnfFormula n
  /-- Right syntactic child of `t`. -/
  ly : NnfFormula n
  /-- `t` is the `op` gate of `lx` and `ly`. -/
  eq_gate : t = mkGate op lx ly
  /-- `{lx, ly}` is a permutation of `{la, lb}`. -/
  children_eq : (lx = la ∧ ly = lb) ∨ (lx = lb ∧ ly = la)
  /-- `la` is a literal satisfied by `x a = va`. -/
  sat_a : leafSat? la = some (a, va)
  /-- `lb` is a literal satisfied by `x b = vb`. -/
  sat_b : leafSat? lb = some (b, vb)
  /-- Clean restriction of `t` on `a`. -/
  restrict_a : ∀ val, cleanRestrict1 a val (.core t) =
    if val = va then (if op then .core lb else .const true)
    else (if op then .const false else .core lb)
  /-- Clean restriction of `t` on `b`. -/
  restrict_b : ∀ val, cleanRestrict1 b val (.core t) =
    if val = vb then (if op then .core la else .const true)
    else (if op then .const false else .core la)

/-- Swap the ordered variables `(a, b)` of an `OrderedTwig`. -/
private def OrderedTwig.swap {t : NnfFormula n} {a b : Fin n} (T : OrderedTwig t a b) :
    OrderedTwig t b a where
  op := T.op
  va := T.vb
  vb := T.va
  la := T.lb
  lb := T.la
  lx := T.lx
  ly := T.ly
  eq_gate := T.eq_gate
  children_eq := T.children_eq.symm
  sat_a := T.sat_b
  sat_b := T.sat_a
  restrict_a := T.restrict_b
  restrict_b := T.restrict_a

private theorem twig_restrict_ordered (t : NnfFormula n) (a b : Fin n)
    (ht : t.leafCount = 2) (hocc : ∀ u, occurs u t = true ↔ u = a ∨ u = b) (hc : IsClean t) :
    Nonempty (OrderedTwig t a b) := by
  obtain ⟨opt, x, y, vx0, vy0, vx, vy, rfl, hsx, hsy, hvxy, hocc_xy, hrx, hry⟩ :=
    exists_clean_twig_decomp hc ht
  have hxab : vx0 = a ∨ vx0 = b := (hocc vx0).mp ((hocc_xy vx0).mpr (Or.inl rfl))
  have hyab : vy0 = a ∨ vy0 = b := (hocc vy0).mp ((hocc_xy vy0).mpr (Or.inr rfl))
  rcases hxab with rfl | rfl <;> rcases hyab with rfl | rfl
  · exact absurd rfl hvxy
  · exact ⟨⟨opt, vx, vy, x, y, x, y, rfl, Or.inl ⟨rfl, rfl⟩, hsx, hsy, hrx, hry⟩⟩
  · exact ⟨⟨opt, vy, vx, y, x, x, y, rfl, Or.inr ⟨rfl, rfl⟩, hsy, hsx, hry, hrx⟩⟩
  · exact absurd rfl hvxy

private theorem twig_branch_le_72 (opF : Bool) (x : Fin n) (El Er : ExtFormula n)
    (hl : (∃ c, El = .const c) ∨ (∃ l, El = .core l ∧ leafVar? l = some x))
    (hr : (∃ c, Er = .const c) ∨ (∃ r, Er = .core r ∧ leafVar? r = some x)) :
    8 * muExt (fixGate opF El Er) + 16 * isLe1 (fixGate opF El Er) ≤ 72 := by
  rcases hl with ⟨cl, rfl⟩ | ⟨l, rfl, hvl⟩ <;> rcases hr with ⟨cr, rfl⟩ | ⟨r, rfl, hvr⟩
  · cases opF <;> cases cl <;> cases cr <;>
      simp [fixGate, fixOr, fixAnd, mkOr, mkAnd, muExt]
  · have hrf := isLeaf_of_leafVar? hvr
    cases opF <;> cases cl <;>
      simp [fixGate, fixOr, fixAnd, mkOr, mkAnd, muExt, mu_leaf hrf, isLe1_of_leaf hrf]
  · have hlf := isLeaf_of_leafVar? hvl
    cases opF <;> cases cr <;>
      simp [fixGate, fixOr, fixAnd, mkOr, mkAnd, muExt, mu_leaf hlf, isLe1_of_leaf hlf]
  · have hlf := isLeaf_of_leafVar? hvl
    have hrf := isLeaf_of_leafVar? hvr
    have h : 8 * muExt (fixGate opF (.core l) (.core r)) +
        16 * isLe1 (fixGate opF (.core l) (.core r)) + 72 ≤
        8 * (mu l + mu r) + 16 * isLe1 (.core l) + 16 * isLe1 (.core r) := by
      cases opF
      · exact fixOr_theta_same_litVar l r x hvl hvr
      · exact fixAnd_theta_same_litVar l r x hvl hvr
    rw [isLe1_of_leaf hlf, isLe1_of_leaf hrf, mu_leaf hlf, mu_leaf hrf] at h
    omega

private theorem fixGate_litOpp_const (opF : Bool) (u v : NnfFormula n)
    (h : litOpp u v = true) :
    fixGate opF (.core u) (.core v) = .const (!opF) := by
  rcases litOpp_some h with ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> cases opF <;>
    simp [fixGate, fixAnd, fixAndCore, fixOr, fixOrCore, leafSat?, occurs, cleanExt, mkAnd, mkOr]

private theorem isComplementaryTwigPair_symm (a b c d : NnfFormula n) :
    (isComplementaryTwigPair a b c d = isComplementaryTwigPair a b d c) ∧
    (isComplementaryTwigPair a b c d = isComplementaryTwigPair b a c d) :=
  ⟨Bool.or_comm _ _, by simp only [isComplementaryTwigPair, Bool.and_comm, Bool.or_comm]⟩

private theorem fixGate_const_absorb (op : Bool) (E : ExtFormula n) :
    fixGate op (.const (!op)) E = .const (!op) ∧
    fixGate op E (.const (!op)) = .const (!op) := by
  cases op <;> cases E with
  | const b => cases b <;> exact ⟨rfl, rfl⟩
  | core _ => exact ⟨rfl, rfl⟩

private theorem twig_same2_sc_le_72 (opF : Bool) {l r : NnfFormula n} {a b : Fin n}
    (tl : OrderedTwig l a b) (tr : OrderedTwig r a b) (val : Bool) :
    thetaVal a val (.core (mkGate opF l r)) ≤ 72 := by
  rw [thetaVal, cleanRestrict1_bin]
  apply twig_branch_le_72 opF b
  · rw [tl.restrict_a val]
    split <;> cases tl.op <;>
      first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨tl.lb, rfl, leafVar?_of_leafSat? tl.sat_b⟩
  · rw [tr.restrict_a val]
    split <;> cases tr.op <;>
      first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨tr.lb, rfl, leafVar?_of_leafSat? tr.sat_b⟩

private theorem twig_same2_same_lit_const (opF : Bool) {l r : NnfFormula n} {a b : Fin n}
    (tl : OrderedTwig l a b) (tr : OrderedTwig r a b)
    (hopL : tl.op = !opF) (hopR : tr.op = !opF) (ho_a : litOpp tl.la tr.la = false) :
    (∃ c, cleanRestrict1 a (if opF then tl.va else !tl.va) (.core (mkGate opF l r)) = .const c) ∧
    (litOpp tl.lb tr.lb = true →
      cleanRestrict1 a (!(if opF then tl.va else !tl.va)) (.core (mkGate opF l r)) =
        .const (!opF)) := by
  have hla_eq : tl.la = tr.la :=
    litOpp_false_eq (leafVar?_of_leafSat? tl.sat_a) (leafVar?_of_leafSat? tr.sat_a) ho_a
  have hva_eq : tr.va = tl.va := by
    have hs := tr.sat_a
    rw [← hla_eq, tl.sat_a] at hs
    exact (Prod.mk.inj (Option.some.inj hs)).2.symm
  have hLa := tl.restrict_a
  have hRa := tr.restrict_a
  refine ⟨?_, fun ho_b => ?_⟩
  · cases opF <;> cases h : tl.va <;>
      simp only [hLa, hRa, hopL, hopR, hva_eq, h, cleanRestrict1_bin, fixGate, fixAnd, fixOr,
        mkAnd, mkOr, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨_, rfl⟩
  · cases opF <;> cases h : tl.va <;>
      simp only [hLa, hRa, hopL, hopR, hva_eq, h, cleanRestrict1_bin, Bool.not_false,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
      exact fixGate_litOpp_const _ tl.lb tr.lb ho_b

private theorem twig_same2_opp_false_le_224 (opF : Bool) {l r : NnfFormula n} {a b : Fin n}
    (tl : OrderedTwig l a b) (tr : OrderedTwig r a b)
    (hopL : tl.op = !opF) (hopR : tr.op = !opF) (ho_a : litOpp tl.la tr.la = false) :
    thetaVal a false (.core (mkGate opF l r)) + thetaVal a true (.core (mkGate opF l r)) +
      (thetaVal b false (.core (mkGate opF l r)) + thetaVal b true (.core (mkGate opF l r))) ≤
      224 := by
  have hsc_a := twig_same2_sc_le_72 opF tl tr
  have hsc_b := twig_same2_sc_le_72 opF tl.swap tr.swap
  obtain ⟨⟨cu, hcu⟩, hnotu⟩ := twig_same2_same_lit_const opF tl tr hopL hopR ho_a
  have hsku : thetaVal a (if opF then tl.va else !tl.va) (.core (mkGate opF l r)) = 16 :=
    thetaVal_eq_16_of_const hcu
  have ha0 := hsc_a false
  have ha1 := hsc_a true
  have hb0 := hsc_b false
  have hb1 := hsc_b true
  cases ho_b : litOpp tl.lb tr.lb with
  | true =>
    have hsku2 : thetaVal a (!(if opF then tl.va else !tl.va)) (.core (mkGate opF l r)) = 16 :=
      thetaVal_eq_16_of_const (hnotu ho_b)
    generalize (if opF then tl.va else !tl.va) = ku at hsku hsku2
    cases ku <;> simp only [Bool.not_false, Bool.not_true] at hsku2 <;> omega
  | false =>
    obtain ⟨⟨cw, hcw⟩, _⟩ := twig_same2_same_lit_const opF tl.swap tr.swap hopL hopR ho_b
    have hskw : thetaVal b (if opF then tl.vb else !tl.vb) (.core (mkGate opF l r)) = 16 :=
      thetaVal_eq_16_of_const hcw
    generalize (if opF then tl.va else !tl.va) = ku at hsku
    generalize (if opF then tl.vb else !tl.vb) = kw at hskw
    cases ku <;> cases kw <;> omega

private theorem isXnor2Bool_mkGate_opp (opF : Bool) {l1 l2 r1 r2 : NnfFormula n} {x y : Fin n}
    (hl1 : leafVar? l1 = some x) (hl2 : leafVar? l2 = some y) (hxy : x ≠ y) :
    isXnor2Bool (mkGate opF (mkGate (!opF) l1 l2) (mkGate (!opF) r1 r2)) =
      isComplementaryTwigPair l1 l2 r1 r2 := by
  cases opF <;> simp only [mkGate, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    isXnor2Bool, hl1, hl2, decide_eq_true hxy, Bool.true_and]

private theorem twig_same2_ab_sum_le_224 (opF : Bool) {l r : NnfFormula n} {a b : Fin n}
    (hab : a ≠ b) (tl : OrderedTwig l a b) (tr : OrderedTwig r a b)
    (hnx : isXnor2Bool (mkGate opF l r) = false) :
    thetaVal a false (.core (mkGate opF l r)) + thetaVal a true (.core (mkGate opF l r)) +
      (thetaVal b false (.core (mkGate opF l r)) + thetaVal b true (.core (mkGate opF l r))) ≤
      224 := by
  have hsc_a := twig_same2_sc_le_72 opF tl tr
  have hsc_b := twig_same2_sc_le_72 opF tl.swap tr.swap
  have hsame_op (isLeft : Bool) {t : NnfFormula n} (ht : t = if isLeft then l else r)
      (T : OrderedTwig t a b) (hop : T.op = opF) :
      thetaVal a false (.core (mkGate opF l r)) + thetaVal a true (.core (mkGate opF l r)) +
        (thetaVal b false (.core (mkGate opF l r)) + thetaVal b true (.core (mkGate opF l r))) ≤
        224 := by
    have h16 (u : Fin n) (vu : Bool) (other : NnfFormula n)
        (hSide : ∀ val, cleanRestrict1 u val (.core t) =
          if val = vu then (if opF then .core other else .const true)
          else (if opF then .const false else .core other)) :
        ∃ v, thetaVal u v (.core (mkGate opF l r)) = 16 := by
      refine ⟨if opF then !vu else vu, thetaVal_eq_16_of_const (cb := !opF) ?_⟩
      have hside : cleanRestrict1 u (if opF then !vu else vu) (.core t) = .const (!opF) := by
        rw [hSide]
        cases opF <;> cases vu <;> rfl
      rw [cleanRestrict1_bin]
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht
      · rw [← ht, hside]
        exact (fixGate_const_absorb opF _).2
      · rw [← ht, hside]
        exact (fixGate_const_absorb opF _).1
    obtain ⟨va, hva⟩ := h16 a T.va T.lb (hop ▸ T.restrict_a)
    obtain ⟨vb, hvb⟩ := h16 b T.vb T.la (hop ▸ T.restrict_b)
    have ha := hsc_a (!va)
    have hb := hsc_b (!vb)
    cases va <;> cases vb <;> simp only [Bool.not_false, Bool.not_true] at ha hb <;> omega
  by_cases hLF : tl.op = opF
  · exact hsame_op true rfl tl hLF
  · by_cases hRF : tr.op = opF
    · exact hsame_op false rfl tr hRF
    · have hopL : tl.op = !opF := by cases h : tl.op <;> cases opF <;> simp_all
      have hopR : tr.op = !opF := by cases h : tr.op <;> cases opF <;> simp_all
      have hxy_f : isComplementaryTwigPair tl.lx tl.ly tr.lx tr.ly = false := by
        rw [tl.eq_gate, tr.eq_gate, hopL, hopR] at hnx
        rcases tl.children_eq with ⟨hlx, hly⟩ | ⟨hlx, hly⟩ <;> rw [hlx, hly] at hnx ⊢
        · rwa [isXnor2Bool_mkGate_opp opF (leafVar?_of_leafSat? tl.sat_a)
            (leafVar?_of_leafSat? tl.sat_b) hab] at hnx
        · rwa [isXnor2Bool_mkGate_opp opF (leafVar?_of_leafSat? tl.sat_b)
            (leafVar?_of_leafSat? tl.sat_a) hab.symm] at hnx
      have hpair_false : isComplementaryTwigPair tl.la tl.lb tr.la tr.lb = false := by
        rcases tl.children_eq with ⟨hlx, hly⟩ | ⟨hlx, hly⟩ <;>
          rcases tr.children_eq with ⟨hrx, hry⟩ | ⟨hrx, hry⟩ <;>
          rw [hlx, hly, hrx, hry] at hxy_f
        · exact hxy_f
        · rwa [(isComplementaryTwigPair_symm tl.la tl.lb tr.la tr.lb).1]
        · rwa [(isComplementaryTwigPair_symm tl.la tl.lb tr.la tr.lb).2]
        · rwa [(isComplementaryTwigPair_symm tl.la tl.lb tr.la tr.lb).1,
            (isComplementaryTwigPair_symm tl.la tl.lb tr.lb tr.la).2]
      simp only [isComplementaryTwigPair, Bool.or_eq_false_iff,
        Bool.and_eq_false_iff] at hpair_false
      rcases hpair_false.1 with ho_a | ho_b
      · exact twig_same2_opp_false_le_224 opF tl tr hopL hopR ho_a
      · have := twig_same2_opp_false_le_224 opF tl.swap tr.swap hopL hopR ho_b
        omega

private theorem mu_of_leafCount_two {G : NnfFormula n} (hG : G.leafCount = 2) :
    mu G = 16 := by
  have := two_mul_tw_le_leafCount G
  have := tw_pos_of_two_le_leafCount G (by omega)
  unfold mu
  omega

private theorem sum_two_var_theta (V : List (Fin n)) (hnd : V.Nodup) (F : NnfFormula n)
    (a b : Fin n) (hab : a ≠ b) (haV : a ∈ V) (hbV : b ∈ V) (c : Nat)
    (hother : ∀ i ∈ V, i ≠ a → i ≠ b →
      thetaVal i false (.core F) + thetaVal i true (.core F) = c) :
    8 * muSum1 V (.core F) + 16 * kLe1 V (.core F) + c + c =
      V.length * c +
        (thetaVal a false (.core F) + thetaVal a true (.core F)) +
        (thetaVal b false (.core F) + thetaVal b true (.core F)) := by
  have hpt : ∀ i ∈ V,
      theta1 i (.core F) + (if i = a then c else 0) + (if i = b then c else 0) =
      c + (if i = a then thetaVal a false (.core F) + thetaVal a true (.core F) else 0) +
        (if i = b then thetaVal b false (.core F) + thetaVal b true (.core F) else 0) := by
    intro i hi
    rw [theta1_eq_add]
    by_cases hia : i = a
    · subst hia
      simp only [↓reduceIte, hab, Nat.add_zero]
      omega
    · by_cases hib : i = b
      · subst hib
        simp only [hia, ↓reduceIte, Nat.add_zero]
        omega
      · simp only [hia, hib, ↓reduceIte, Nat.add_zero]
        exact hother i hi hia hib
  have hsum := congrArg List.sum (List.map_congr_left hpt)
  simp only [List.sum_map_add, sum_theta_eq, List.map_const', List.sum_replicate, smul_eq_mul,
    List.sum_map_ite_eq_of_nodup hnd, haV, hbV, ↓reduceIte] at hsum
  exact hsum

private theorem twig_mul_twig_same2_omega (V : List (Fin n)) (hnd : V.Nodup) (opF : Bool)
    (l r : NnfFormula n) (a b : Fin n) (hab : a ≠ b) (haV : a ∈ V) (hbV : b ∈ V)
    (hl : l.leafCount = 2) (hr : r.leafCount = 2) (hcl : IsClean l) (hcr : IsClean r)
    (hcleanF : IsClean (mkGate opF l r))
    (hoccl : ∀ u, occurs u l = true ↔ u = a ∨ u = b)
    (hoccr : ∀ u, occurs u r = true ↔ u = a ∨ u = b)
    (hnx : isXnor2Bool (mkGate opF l r) = false) :
    8 * muSum1 V (.core (mkGate opF l r)) +
      25 * mu (mkGate opF l r) +
      16 * kLe1 V (.core (mkGate opF l r)) ≤
      16 * V.length * mu (mkGate opF l r) := by
  set F := mkGate opF l r
  have hmuF : mu F = 32 := by
    rw [mu_mkGate_of_two_le opF (by omega) (by omega), mu_of_leafCount_two hl,
      mu_of_leafCount_two hr]
  obtain ⟨tl⟩ := twig_restrict_ordered l a b hl hoccl hcl
  obtain ⟨tr⟩ := twig_restrict_ordered r a b hr hoccr hcr
  have hAL := twig_same2_ab_sum_le_224 opF hab tl tr hnx
  have hother : ∀ i ∈ V, i ≠ a → i ≠ b →
      thetaVal i false (.core F) + thetaVal i true (.core F) = 512 := fun i _ hia hib => by
    have hne : occurs i F = false := by
      have hnl := occurs_eq_false_of_two hoccl hia hib
      have hnr := occurs_eq_false_of_two hoccr hia hib
      cases opF <;> simp [F, mkGate, occurs, hnl, hnr]
    have hL4 : F.leafCount = 4 := by cases opF <;> simp [F, mkGate, NnfFormula.leafCount, hl, hr]
    simp [thetaVal, cleanRestrict1_of_not_occurs i _ F hcleanF hne,
      isLe1_of_two_le (by omega : 2 ≤ F.leafCount), muExt, hmuF]
  have hsum_A := sum_two_var_theta V hnd F a b hab haV hbV 512 hother
  dsimp only [F] at hsum_A hmuF ⊢
  have hdist : 16 * V.length * 32 = V.length * 512 := by ac_rfl
  rw [hmuF, hdist]
  omega

private theorem bad2Var_same2_omega (V : List (Fin n)) (hnd : V.Nodup) (op : Bool)
    (l r : NnfFormula n) (a b : Fin n)
    (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hcl : IsClean l) (hcr : IsClean r) (hcleanF : IsClean (mkGate op l r))
    (hSl : 8 * muSum1 V (.core l) + 25 * mu l ≤ 16 * V.length * mu l)
    (hSr : 8 * muSum1 V (.core r) + 25 * mu r ≤ 16 * V.length * mu r)
    (hl_t : l.leafCount = 2 ∨ isXnor2Bool l = true)
    (hr_t : r.leafCount = 2 ∨ isXnor2Bool r = true)
    (hlc : TwoVarCollapse V l a b) (hrc : TwoVarCollapse V r a b)
    (hsuppL : SupportedOn V (.core l)) (hsuppR : SupportedOn V (.core r))
    (hnx : isXnor2Bool (mkGate op l r) = false) :
    8 * muSum1 V (.core (mkGate op l r)) +
      25 * mu (mkGate op l r) +
      16 * kLe1 V (.core (mkGate op l r)) ≤
      16 * V.length * mu (mkGate op l r) := by
  have hmatch_of_xnor (X : NnfFormula n) (hcX : IsClean X) (hsuppX : SupportedOn V (.core X))
      (hxX : isXnor2Bool X = true) (hoccX0 : ∀ u, occurs u X = true ↔ u = a ∨ u = b) :
      (∀ val, ∃ w, cleanRestrict1 a val (.core X) = .core w ∧ leafVar? w = some b) ∧
      (∀ val, ∃ w, cleanRestrict1 b val (.core X) = .core w ∧ leafVar? w = some a) := by
    obtain ⟨x, y, hxy_ne, -, -, hoccX, hxa, hxb⟩ :=
      (xnor2_stats V hnd X hcX hsuppX hxX).exists_both_vars
    rcases (hoccX0 x).mp ((hoccX x).mpr (Or.inl rfl)) with rfl | rfl <;>
      rcases (hoccX0 y).mp ((hoccX y).mpr (Or.inr rfl)) with rfl | rfl
    · exact absurd rfl hxy_ne
    · exact ⟨hxa, hxb⟩
    · exact ⟨hxb, hxa⟩
    · exact absurd rfl hxy_ne
  by_cases hx_or : isXnor2Bool l = true ∨ isXnor2Bool r = true
  · have hjoin {u w : Fin n} {A B : NnfFormula n}
        (hA : ∀ val, ∃ x, cleanRestrict1 u val (.core A) = .core x ∧ leafVar? x = some w)
        (hB : ∃ val y, cleanRestrict1 u val (.core B) = .core y ∧ leafVar? y = some w) :
        ∃ val x y, cleanRestrict1 u val (.core A) = .core x ∧ leafVar? x = some w ∧
          cleanRestrict1 u val (.core B) = .core y ∧ leafVar? y = some w := by
      obtain ⟨val, y, hy, hvy⟩ := hB
      obtain ⟨x, hx, hvx⟩ := hA val
      exact ⟨val, x, y, hx, hvx, hy, hvy⟩
    rcases hx_or with hxl | hxr
    · obtain ⟨hla, hlb⟩ := hmatch_of_xnor l hcl hsuppL hxl hlc.occurs_iff
      exact same2_match_bad2Var V op l r a b hl2 hr2 hcl hSl hSr hlc hrc
        (hjoin hla hrc.exists_lit_left) (hjoin hlb hrc.exists_lit_right)
    · obtain ⟨hra, hrb⟩ := hmatch_of_xnor r hcr hsuppR hxr hrc.occurs_iff
      exact same2_match_bad2Var V op l r a b hl2 hr2 hcl hSl hSr hlc hrc
        ((hjoin hra hlc.exists_lit_left).imp fun _ ⟨lr, ll, h1, h2, h3, h4⟩ =>
          ⟨ll, lr, h3, h4, h1, h2⟩)
        ((hjoin hrb hlc.exists_lit_right).imp fun _ ⟨lr, ll, h1, h2, h3, h4⟩ =>
          ⟨ll, lr, h3, h4, h1, h2⟩)
  · exact twig_mul_twig_same2_omega V hnd op l r a b hlc.ne hlc.mem_left hlc.mem_right
      (hl_t.resolve_right fun hx => hx_or (Or.inl hx))
      (hr_t.resolve_right fun hx => hx_or (Or.inr hx))
      hcl hcr hcleanF hlc.occurs_iff hrc.occurs_iff hnx

private theorem bad2Var_mul_bad2Var (V : List (Fin n)) (hnd : V.Nodup) (op : Bool)
    (l r : NnfFormula n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hcl : IsClean l) (hcr : IsClean r) (hcleanF : IsClean (mkGate op l r))
    (hsuppL : SupportedOn V (.core l)) (hsuppR : SupportedOn V (.core r))
    (hbl : IsBad2Var V l) (hbr : IsBad2Var V r)
    (hnx : isXnor2Bool (mkGate op l r) = false) :
    8 * muSum1 V (.core (mkGate op l r)) +
      25 * mu (mkGate op l r) +
      16 * kLe1 V (.core (mkGate op l r)) ≤
      16 * V.length * mu (mkGate op l r) := by
  obtain ⟨a, b, hlc⟩ := hbl.exists_vars
  obtain ⟨c, d, hrc⟩ := hbr.exists_vars
  have hsame (hrc' : TwoVarCollapse V r a b) :=
    bad2Var_same2_omega V hnd op l r a b hl2 hr2 hcl hcr hcleanF hbl.mu_le hbr.mu_le
      hbl.shape hbr.shape hlc hrc' hsuppL hsuppR hnx
  have hsh {x y z : Fin n} (hyz : y ≠ z) (hlc' : TwoVarCollapse V l x y)
      (hrc' : TwoVarCollapse V r x z) :=
    bad2Var_share1_omega V hnd op l r x y z hyz hl2 hr2 hcl hcr hbl.mu_le hbr.mu_le hlc' hrc'
  -- Split by the size of `{a, b} ∩ {c, d}`: 2 (same pair), 1 (one shared), or 0 (disjoint)
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd
      exact hsame hrc
    · exact hsh hbd hlc hrc
  · by_cases had : a = d
    · subst had
      by_cases hbc : b = c
      · subst hbc
        exact hsame hrc.symm
      · exact hsh hbc hlc hrc.symm
    · by_cases hbc : b = c
      · subst hbc
        exact hsh had hlc.symm hrc
      · by_cases hbd : b = d
        · subst hbd
          exact hsh hac hlc.symm hrc.symm
        · exact bad2Var_disjoint_omega V op l r hl2 hr2 hcl hcr hbl.mu_le hbr.mu_le fun i _ =>
            if hia : i = a then
              Or.inr (occurs_eq_false_of_two hrc.occurs_iff (hia ▸ hac) (hia ▸ had))
            else if hib : i = b then
              Or.inr (occurs_eq_false_of_two hrc.occurs_iff (hib ▸ hbc) (hib ▸ hbd))
            else Or.inl (occurs_eq_false_of_two hlc.occurs_iff hia hib)

/-! ### Strong induction invariant and global one-step theorem -/

/-- Strong-induction shrinkage and `kLe1`-slack invariant on clean formulas with
`2 ≤ F.leafCount`. -/
private structure PzInv (V : List (Fin n)) (F : NnfFormula n) : Prop where
  /-- Unadjusted one-step shrinkage inequality holds without slack. -/
  mu_le : 8 * muSum1 V (.core F) + 25 * mu F ≤ 16 * V.length * mu F
  /-- Slack-adjusted shrinkage holds with zero defect for `L ≥ 4` outside `isXnor2Bool`. -/
  omega_ge4 : isXnor2Bool F = false → 4 ≤ F.leafCount →
    8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) ≤ 16 * V.length * mu F
  /-- Unadjusted potential surplus `≥ 33` for 3-leaf formulas. -/
  three_leaf_mu : F.leafCount = 3 →
    8 * muSum1 V (.core F) + 25 * mu F + 33 ≤ 16 * V.length * mu F
  /-- Slack-adjusted defect `≤ 15` for 3-leaf formulas. -/
  three_leaf_omega : F.leafCount = 3 →
    8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) ≤ 16 * V.length * mu F + 15
  /-- 2-leaf twigs and 2-variable 4-leaf XOR/XNOR formulas satisfy `IsBad2Var`. -/
  bad2Var : (F.leafCount = 2 ∨ isXnor2Bool F = true) → IsBad2Var V F

private theorem pz_omega_one_leaf (V : List (Fin n)) (hnd : V.Nodup)
    (op litOnLeft : Bool) (l r : NnfFormula n)
    (hcl : IsClean l) (hcr : IsClean r) (hsib : SibOK l r)
    (hsuppl : SupportedOn V (.core l)) (hsuppr : SupportedOn V (.core r))
    (hlit1 : (if litOnLeft then l else r).leafCount = 1)
    (hsib3 : 3 ≤ (if litOnLeft then r else l).leafCount)
    (ihs : PzInv V (if litOnLeft then r else l)) :
    8 * muSum1 V (.core (mkGate op l r)) +
      25 * mu (mkGate op l r) +
      16 * kLe1 V (.core (mkGate op l r)) ≤
      16 * V.length * mu (mkGate op l r) := by
  set lit := if litOnLeft then l else r
  set sib := if litOnLeft then r else l
  obtain ⟨a, ha⟩ : ∃ a, leafVar? lit = some a :=
    Option.isSome_iff_exists.mp
      (isLeaf_iff_leafVar? lit ▸ (leafCount_eq_one_iff_isLeaf lit).mp hlit1)
  have ha_occ : occurs a lit = true := by simp [leafVar?_occurs ha]
  have haV : a ∈ V := by cases litOnLeft <;> [exact hsuppr a ha_occ; exact hsuppl a ha_occ]
  have hstep_fn (neg_s : Nat)
      (hOms : 8 * muSum1 V (.core sib) + 25 * mu sib + 16 * kLe1 V (.core sib) ≤
        16 * V.length * mu sib + neg_s) :
      8 * muSum1 V (.core (mkGate op l r)) +
        25 * mu (mkGate op l r) +
        16 * kLe1 V (.core (mkGate op l r)) + 8 * mu sib ≤
        16 * V.length * mu (mkGate op l r) + neg_s + 79 := by
    cases litOnLeft <;> simp only [lit, sib, Bool.false_eq_true, ↓reduceIte] at ha hsib3 hOms ⊢
    · have hstep := one_leaf_step_R V hnd l r a (by omega) ha hcl
        (hsib.right_not_occurs a ha) haV neg_s hOms
      cases op <;> [exact hstep.2; exact hstep.1]
    · have hstep := one_leaf_step_L V hnd l r a ha (by omega) hcr
        (hsib.left_not_occurs a ha) haV neg_s hOms
      cases op <;> [exact hstep.2; exact hstep.1]
  cases hsx : isXnor2Bool sib with
  | true =>
    have hstep := hstep_fn 64 (ihs.bad2Var (Or.inr hsx)).omega_le
    rw [mu_of_isXnor2Bool hsx] at hstep
    omega
  | false =>
    have := mu_ge_16_of_two_le (by omega : 2 ≤ sib.leafCount)
    by_cases hs3eq : sib.leafCount = 3
    · have := hstep_fn 15 (ihs.three_leaf_omega hs3eq)
      omega
    · have := hstep_fn 0 (ihs.omega_ge4 hsx (by omega))
      omega

private theorem pz_omega_two_ge2 (V : List (Fin n)) (hnd : V.Nodup) (op : Bool)
    (l r : NnfFormula n) (hl2 : 2 ≤ l.leafCount) (hr2 : 2 ≤ r.leafCount)
    (hcl : IsClean l) (hcr : IsClean r) (hc : IsClean (mkGate op l r))
    (hsuppl : SupportedOn V (.core l)) (hsuppr : SupportedOn V (.core r))
    (hxf : isXnor2Bool (mkGate op l r) = false)
    (ihl : PzInv V l) (ihr : PzInv V r) :
    8 * muSum1 V (.core (mkGate op l r)) +
      25 * mu (mkGate op l r) +
      16 * kLe1 V (.core (mkGate op l r)) ≤
      16 * V.length * mu (mkGate op l r) := by
  have hcomb (keepRight : Bool)
      (h : 8 * muSum1 V (.core l) + 8 * muSum1 V (.core r) + 25 * (mu l + mu r) +
        16 * kLe1 V (.core (if keepRight then r else l)) ≤
        16 * V.length * mu l + 16 * V.length * mu r) :
      8 * muSum1 V (.core (mkGate op l r)) + 25 * mu (mkGate op l r) +
        16 * kLe1 V (.core (mkGate op l r)) ≤ 16 * V.length * mu (mkGate op l r) := by
    have ⟨hs, hm⟩ := two_ge2_omega_side V op keepRight l r hl2 hr2
    rw [hm, Nat.mul_add (16 * V.length)]
    omega
  by_cases hr4 : 4 ≤ r.leafCount ∧ isXnor2Bool r = false
  · refine hcomb true ?_
    have := ihr.omega_ge4 hr4.2 hr4.1
    have := ihl.mu_le
    simp only [↓reduceIte]
    omega
  · by_cases hl4 : 4 ≤ l.leafCount ∧ isXnor2Bool l = false
    · refine hcomb false ?_
      have := ihl.omega_ge4 hl4.2 hl4.1
      have := ihr.mu_le
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · have hsmall (G : NnfFormula n) (hG2 : 2 ≤ G.leafCount)
          (hnot : ¬(4 ≤ G.leafCount ∧ isXnor2Bool G = false)) :
          G.leafCount = 3 ∨ (G.leafCount = 2 ∨ isXnor2Bool G = true) := by
        cases h : isXnor2Bool G with
        | true => exact Or.inr (Or.inr rfl)
        | false =>
          simp only [h, and_true] at hnot
          omega
      rcases hsmall l hl2 hl4 with hl3 | hlb <;> rcases hsmall r hr2 hr4 with hr3 | hrb
      · refine hcomb true ?_
        have := ihl.three_leaf_mu hl3
        have := ihr.three_leaf_omega hr3
        simp only [↓reduceIte]
        omega
      · exact bad2Var_threeLeaf_omega V hnd op false l r hl2 hr2 hcr (ihr.bad2Var hrb)
          (three_leaf_stats V hnd l hcl hsuppl hl3)
      · exact bad2Var_threeLeaf_omega V hnd op true l r hl2 hr2 hcl (ihl.bad2Var hlb)
          (three_leaf_stats V hnd r hcr hsuppr hr3)
      · exact bad2Var_mul_bad2Var V hnd op l r hl2 hr2 hcl hcr hc hsuppl hsuppr
          (ihl.bad2Var hlb) (ihr.bad2Var hrb) hxf

/-- Strong-induction shrinkage and `kLe1`-slack invariant across clean formulas with `2 ≤ L`:
nonnegative slack-adjusted shrinkage on formulas of at least `4` leaves outside `isXnor2Bool`,
nonnegative unadjusted shrinkage on all `2 ≤ L`, and exact defect bounds on `2`-leaf twigs,
`3`-leaf formulas, and `2`-variable `4`-leaf XOR/XNOR formulas. -/
private theorem pz_omega_nonneg (V : List (Fin n)) (hnd : V.Nodup) :
    ∀ k : Nat, ∀ F : NnfFormula n,
      F.leafCount ≤ k → IsClean F → SupportedOn V (.core F) → 2 ≤ F.leafCount → PzInv V F
  | 0, _, hFk, _, _, hL2 => absurd hFk (by omega)
  | k + 1, F, hFk, hc, hsupp, hL2 => by
    by_cases hL2eq : F.leafCount = 2
    · have hbad := twig_stats V hnd F hc hsupp hL2eq
      exact ⟨hbad.mu_le, fun _ h4 => by omega, fun h3 => by omega, fun h3 => by omega,
        fun _ => hbad⟩
    · by_cases hL3eq : F.leafCount = 3
      · have h3 := three_leaf_stats V hnd F hc hsupp hL3eq
        exact ⟨by have := h3.mu_surplus; omega, fun _ h4 => by omega, fun _ => h3.mu_surplus,
          fun _ => h3.omega_le, fun hbad => hbad.elim (by omega) fun hx => by
            have := leafCount_of_isXnor2Bool hx
            omega⟩
      · cases hx : isXnor2Bool F with
        | true =>
          have hbad := (xnor2_stats V hnd F hc hsupp hx).bad2Var
          exact ⟨hbad.mu_le, fun hxf _ => Bool.noConfusion (hx.symm.trans hxf),
            fun h3 => by omega, fun h3 => by omega, fun _ => hbad⟩
        | false =>
          have hOm : 8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) ≤
              16 * V.length * mu F := by
            have hdecomp : ∃ op l r, mkGate op l r = F := by
              cases F with
              | var _ | nvar _ => simp [NnfFormula.leafCount] at hL2
              | and l r => exact ⟨true, l, r, rfl⟩
              | or l r => exact ⟨false, l, r, rfl⟩
            obtain ⟨op, l, r, rfl⟩ := hdecomp
            have := nnfFormula_leafCount_pos l
            have := nnfFormula_leafCount_pos r
            have hFleaf : (mkGate op l r).leafCount = l.leafCount + r.leafCount := by
              cases op <;> rfl
            have ⟨hcl, hcr, hsib⟩ : IsClean l ∧ IsClean r ∧ SibOK l r := by
              cases op <;> cases hc <;> exact ⟨‹_›, ‹_›, ‹_›⟩
            have hocc (u : Fin n) : occurs u (mkGate op l r) = (occurs u l || occurs u r) := by
              cases op <;> rfl
            have hsuppl : SupportedOn V (.core l) := fun u hu =>
              hsupp u (by simp only [extOccurs, hocc, show occurs u l = true from hu, Bool.true_or])
            have hsuppr : SupportedOn V (.core r) := fun u hu =>
              hsupp u (by simp only [extOccurs, hocc, show occurs u r = true from hu, Bool.or_true])
            by_cases hl1 : l.leafCount = 1
            · exact pz_omega_one_leaf V hnd op true l r hcl hcr hsib hsuppl hsuppr hl1
                (by simp only [↓reduceIte]; omega)
                (pz_omega_nonneg V hnd k r (by omega) hcr hsuppr (by omega))
            · by_cases hr1 : r.leafCount = 1
              · exact pz_omega_one_leaf V hnd op false l r hcl hcr hsib hsuppl hsuppr hr1
                  (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
                  (pz_omega_nonneg V hnd k l (by omega) hcl hsuppl (by omega))
              · exact pz_omega_two_ge2 V hnd op l r (by omega) (by omega) hcl hcr hc hsuppl hsuppr
                  hx (pz_omega_nonneg V hnd k l (by omega) hcl hsuppl (by omega))
                  (pz_omega_nonneg V hnd k r (by omega) hcr hsuppr (by omega))
          exact ⟨by omega, fun _ _ => hOm, fun h3 => by omega, fun h3 => by omega,
            fun hbad => hbad.elim (by omega) fun hx' => Bool.noConfusion (hx.symm.trans hx')⟩

/-- **One-step weighted-twig shrinkage (`Γ = 25 / 16`)**: for every clean extended formula `E`
supported on a duplicate-free variable list `V`, summing `μ_ext(cleanRestrict1 i b E)` over
`(i, b) ∈ V × Bool` satisfies
`8 * muSum1 V E + 25 * muExt E ≤ 16 * V.length * muExt E + 63` (clean-room rational two-weight
bound, after [Paterson and Zwick, Section 2][PatersonZwick1993]). -/
theorem pz_one_step_all (V : List (Fin n)) (hnd : V.Nodup) (E : ExtFormula n)
    (hc : IsCleanExt E) (hsupp : SupportedOn V E) :
    8 * muSum1 V E + 25 * muExt E ≤ 16 * V.length * muExt E + 63 := by
  cases E with
  | const cb => simp [muSum1, cleanRestrict1, restrictExt, cleanExt, muExt]
  | core F =>
    by_cases h1 : F.leafCount = 1
    · have hlf : isLeaf F = true := (leafCount_eq_one_iff_isLeaf F).mp h1
      obtain ⟨a, ha⟩ : ∃ a, leafVar? F = some a :=
        Option.isSome_iff_exists.mp (isLeaf_iff_leafVar? F ▸ hlf)
      have haV : a ∈ V := hsupp a (by simp [extOccurs, leafVar?_occurs ha])
      have hpt : ∀ i ∈ V,
          (muExt (cleanRestrict1 i false (.core F)) + muExt (cleanRestrict1 i true (.core F))) +
            (if i = a then 14 else 0) = 14 := fun i _ => by
        by_cases hia : i = a
        · subst hia
          rcases leafVar?_some ha with rfl | rfl <;>
            simp [cleanRestrict1, restrictExt, cleanExt, muExt]
        · simp [hia, cleanRestrict1_of_leafVar?_ne _ ha hia, muExt, mu_leaf hlf]
      have hsum := congrArg List.sum (List.map_congr_left hpt)
      rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
        List.sum_map_ite_eq_of_nodup hnd, ite_eq_left haV] at hsum
      change muSum1 V (.core F) + 14 = V.length * 14 at hsum
      have := List.length_pos_of_mem haV
      have hdist : 16 * V.length * 7 = V.length * 14 * 8 := by ac_rfl
      rw [muExt, mu_leaf hlf, hdist]
      omega
    · have := nnfFormula_leafCount_pos F
      have := (pz_omega_nonneg V hnd F.leafCount F (Nat.le_refl _) hc hsupp (by omega)).mu_le
      simp only [muExt]
      omega

end Cslib.Circuits.Boolean.PatersonZwick
