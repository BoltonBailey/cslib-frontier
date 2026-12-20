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
  simp only [theta1, thetaVal]; omega

private theorem mu_mkGate_of_two_le (op : Bool) {l r : NnfFormula n}
    (hl : 2 ≤ l.leafCount) (hr : 2 ≤ r.leafCount) :
    mu (mkGate op l r) = mu l + mu r := by
  cases op <;> [exact (muExt_core_add_of_two_le hl hr).2; exact (muExt_core_add_of_two_le hl hr).1]

private theorem binTheta_base (op : Bool) (i : Fin n) (val : Bool) (l r : NnfFormula n) :
    thetaVal i val (.core (mkGate op l r)) +
      (if isLe1 (cleanRestrict1 i val (.core l)) = 1 ∨
          isLe1 (cleanRestrict1 i val (.core r)) = 1 then 16 else 0) ≤
      8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) +
        16 * isLe1 (cleanRestrict1 i val (.core l)) +
        16 * isLe1 (cleanRestrict1 i val (.core r)) := by
  rw [thetaVal, cleanRestrict1_bin]
  cases op <;> [exact fixOr_theta_base _ _; exact fixAnd_theta_base _ _]

private theorem binTheta_le_side (op keepRight : Bool) (i : Fin n) (val : Bool)
    (l r : NnfFormula n) :
    thetaVal i val (.core (mkGate op l r)) ≤
      8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) +
        16 * isLe1 (cleanRestrict1 i val (.core (if keepRight then r else l))) := by
  rw [thetaVal, cleanRestrict1_bin]
  cases keepRight <;> cases op <;>
    [exact fixOr_theta_le_L _ _; exact fixAnd_theta_le_L _ _;
     exact fixOr_theta_le_R _ _; exact fixAnd_theta_le_R _ _]

private theorem binTheta_base_both (op : Bool) (i : Fin n) (val : Bool) (l r : NnfFormula n) :
    thetaVal i val (.core (mkGate op l r)) ≤
      8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) +
        (if isLe1 (cleanRestrict1 i val (.core l)) = 1 ∧
            isLe1 (cleanRestrict1 i val (.core r)) = 1 then 16 else 0) := by
  have hb := binTheta_base op i val l r
  have := isLe1_le_one (cleanRestrict1 i val (.core l))
  have := isLe1_le_one (cleanRestrict1 i val (.core r))
  split_ifs at hb ⊢ <;> omega

private theorem binTheta_zero_of_isLe1_zero (op : Bool) (i : Fin n) (val : Bool)
    (l r : NnfFormula n)
    (h0 : isLe1 (cleanRestrict1 i val (.core l)) = 0 ∨
      isLe1 (cleanRestrict1 i val (.core r)) = 0) :
    thetaVal i val (.core (mkGate op l r)) ≤
      8 * (muExt (cleanRestrict1 i val (.core l)) + muExt (cleanRestrict1 i val (.core r))) := by
  have hb := binTheta_base_both op i val l r
  rcases h0 with h | h <;>
    simpa only [h, zero_ne_one, false_and, and_false, ↓reduceIte, Nat.add_zero] using hb

private theorem sum_theta_eq (V : List (Fin n)) (E : ExtFormula n) :
    (V.map fun i => theta1 i E).sum = 8 * muSum1 V E + 16 * kLe1 V E := by
  unfold theta1 muSum1 kLe1
  rw [List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left]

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
  have h (val : Bool) := binTheta_zero_of_isLe1_zero op i val l r <| hno.imp
    (fun ⟨hcl, h⟩ => (cleanRestrict1_of_not_occurs i val l hcl h).symm ▸ isLe1_of_two_le hl2)
    (fun ⟨hcr, h⟩ => (cleanRestrict1_of_not_occurs i val r hcr h).symm ▸ isLe1_of_two_le hr2)
  have := h false
  have := h true
  simp only [theta1_eq_add, mu8]; omega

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
  have := binTheta_le_side op keepRight i false l r
  have := binTheta_le_side op keepRight i true l r
  simp only [theta1_eq_add, mu8]; omega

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
  obtain ⟨a, b, hvars⟩ := hbad.exists_vars
  obtain ⟨c1, c2, c3, _, _, _, hc1V, hc2V, hc3V, ⟨β1, hb1⟩, ⟨β2, hb2⟩, ⟨β3, hb3⟩⟩ := h3.three_vars
  obtain ⟨x, hxV, β, hxnot, hTx⟩ :
      ∃ x ∈ V, ∃ β : Bool, occurs x B = false ∧ isLe1 (cleanRestrict1 x β (.core T)) = 1 :=
    if h1 : c1 ≠ a ∧ c1 ≠ b then
      ⟨c1, hc1V, β1, occurs_eq_false_of_two hvars.occurs_iff h1.1 h1.2, hb1⟩
    else if h2 : c2 ≠ a ∧ c2 ≠ b then
      ⟨c2, hc2V, β2, occurs_eq_false_of_two hvars.occurs_iff h2.1 h2.2, hb2⟩
    else ⟨c3, hc3V, β3, occurs_eq_false_of_two hvars.occurs_iff (by grind) (by grind), hb3⟩
  have hsum := List.sum_le_sum (l := V) fun i _ =>
    show theta1 i (.core (mkGate op l r)) + (if i = x then 16 else 0) ≤
        mu8 i (.core l) + mu8 i (.core r) +
        16 * (isLe1 (cleanRestrict1 i false (.core T)) + isLe1 (cleanRestrict1 i true (.core T))) by
      rcases eq_or_ne i x with rfl | hix
      · have hle0 : isLe1 (cleanRestrict1 i β (.core B)) = 0 :=
          (cleanRestrict1_of_not_occurs i β B hcB hxnot).symm ▸
            isLe1_of_two_le (by cases badOnLeft <;> assumption)
        have hb := binTheta_base op i β l r
        have h1 := binTheta_le_side op badOnLeft i (!β) l r
        cases badOnLeft <;> cases β <;>
          simp only [B, T, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            theta1_eq_add, mu8] at hle0 hTx hb h1 ⊢ <;>
          simp only [hle0, hTx, or_true, true_or, ↓reduceIte] at hb <;> omega
      · simpa only [ite_eq_right hix, Nat.add_zero] using theta1_le_side op badOnLeft i l r
  rw [List.sum_map_add, sum_theta_eq, List.sum_map_ite_eq_of_nodup hnd, ite_eq_left hxV,
    List.sum_map_add, List.sum_map_add, sum_mu8_eq, sum_mu8_eq, List.sum_map_mul_left] at hsum
  have hSB := hbad.mu_le
  have hT_om := h3.omega_le
  rw [mu_mkGate_of_two_le op hl2 hr2, Nat.mul_add (16 * V.length), Nat.mul_add 25]
  cases badOnLeft <;>
    simp only [B, T, kLe1, Bool.false_eq_true, ↓reduceIte] at hSB hT_om hsum ⊢ <;> omega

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
  have hleaf := isLe1_of_leaf (isLeaf_of_leafVar? hvlit)
  have hoth := binTheta_zero_of_isLe1_zero op i (!val) l r <| by
    cases litOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnot_i <;>
      [exact Or.inl ((cleanRestrict1_of_not_occurs i (!val) l hcl hnot_i).symm ▸
        isLe1_of_two_le hl2);
       exact Or.inr ((cleanRestrict1_of_not_occurs i (!val) r hcr hnot_i).symm ▸
        isLe1_of_two_le hr2)]
  cases litOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlit hocc_x hnot_i
  · cases op <;> [have := fixOr_theta_litR_occurs l lit x hl2 hvlit hocc_x;
      have := fixAnd_theta_litR_occurs l lit x hl2 hvlit hocc_x] <;> cases val <;>
      simp only [theta1_eq_add, thetaVal, cleanRestrict1_bin, fixGate, mu8, muExt,
        cleanRestrict1_of_not_occurs i _ l hcl hnot_i, hlit, isLe1_of_two_le hl2, hleaf,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at this hoth ⊢ <;> omega
  · cases op <;> [have := fixOr_theta_litL_occurs lit r x hvlit hr2 hocc_x;
      have := fixAnd_theta_litL_occurs lit r x hvlit hr2 hocc_x] <;> cases val <;>
      simp only [theta1_eq_add, thetaVal, cleanRestrict1_bin, fixGate, mu8, muExt,
        cleanRestrict1_of_not_occurs i _ r hcr hnot_i, hlit, isLe1_of_two_le hr2, hleaf,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at this hoth ⊢ <;> omega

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
  · rcases eq_or_ne i y with rfl | hiy
    · simp only [↓reduceIte, hyz, hlc.ne.symm, Nat.add_zero]
      exact share1_unique_var_pt op true l r x i hl2 hr2 hcl hcr
        ((hrc.occurs_iff x).mpr (Or.inl rfl))
        (occurs_eq_false_of_two hrc.occurs_iff hlc.ne.symm hyz) hlc.exists_lit_right
    · rcases eq_or_ne i z with rfl | hiz
      · simp only [hiy, ↓reduceIte, hrc.ne.symm, Nat.zero_add, Nat.add_zero]
        exact share1_unique_var_pt op false l r x i hl2 hr2 hcl hcr
          ((hlc.occurs_iff x).mpr (Or.inl rfl))
          (occurs_eq_false_of_two hlc.occurs_iff hrc.ne.symm hyz.symm) hrc.exists_lit_right
      · simp only [hiy, hiz, ↓reduceIte, Nat.add_zero]
        rcases eq_or_ne i x with rfl | hix
        · have h0 := binTheta_base_both op i false l r
          have h1 := binTheta_base_both op i true l r
          split_ifs at h0 h1 <;> simp only [theta1_eq_add, mu8, ↓reduceIte] <;> omega
        · rw [ite_eq_right hix, Nat.add_zero]
          exact theta1_le_mu8_of_not_occurs op i l r hl2 hr2
            (Or.inl ⟨hcl, occurs_eq_false_of_two hlc.occurs_iff hix hiy⟩)
  · simp only [List.sum_map_add, List.sum_map_ite_eq_of_nodup hnd, hlc.mem_left, hlc.mem_right,
      hrc.mem_right, ↓reduceIte]; omega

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

private theorem twig_same2_sc_le_72 (opF : Bool) {l r : NnfFormula n} {a b : Fin n}
    (tl : OrderedTwig l a b) (tr : OrderedTwig r a b) (val : Bool) :
    thetaVal a val (.core (mkGate opF l r)) ≤ 72 := by
  have hside {t : NnfFormula n} (T : OrderedTwig t a b) :
      (∃ c, cleanRestrict1 a val (.core t) = .const c) ∨
        (∃ s, cleanRestrict1 a val (.core t) = .core s ∧ leafVar? s = some b) := by
    rw [T.restrict_a val]
    split <;> cases T.op <;>
      first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨T.lb, rfl, leafVar?_of_leafSat? T.sat_b⟩
  rw [thetaVal, cleanRestrict1_bin]
  rcases hside tl with ⟨cl, h1⟩ | ⟨sl, h1, hvl⟩ <;>
    rcases hside tr with ⟨cr, h2⟩ | ⟨sr, h2, hvr⟩ <;>
    rw [h1, h2]
  · cases opF <;> cases cl <;> cases cr <;> simp [fixGate, fixOr, fixAnd, mkOr, mkAnd, muExt]
  · cases opF <;> cases cl <;> simp [fixGate, fixOr, fixAnd, mkOr, mkAnd, muExt,
      mu_leaf (isLeaf_of_leafVar? hvr), isLe1_of_leaf (isLeaf_of_leafVar? hvr)]
  · cases opF <;> cases cr <;> simp [fixGate, fixOr, fixAnd, mkOr, mkAnd, muExt,
      mu_leaf (isLeaf_of_leafVar? hvl), isLe1_of_leaf (isLeaf_of_leafVar? hvl)]
  · cases opF <;> [have := fixOr_theta_same_litVar sl sr b hvl hvr;
      have := fixAnd_theta_same_litVar sl sr b hvl hvr] <;>
      simp only [fixGate, Bool.false_eq_true, ↓reduceIte, isLe1_of_leaf (isLeaf_of_leafVar? hvl),
        isLe1_of_leaf (isLeaf_of_leafVar? hvr), mu_leaf (isLeaf_of_leafVar? hvl),
        mu_leaf (isLeaf_of_leafVar? hvr)] at this ⊢ <;> omega

private theorem twig_same2_ab_sum_le_224 (opF : Bool) {l r : NnfFormula n} {a b : Fin n}
    (hab : a ≠ b) (tl : OrderedTwig l a b) (tr : OrderedTwig r a b)
    (hnx : isXnor2Bool (mkGate opF l r) = false) :
    theta1 a (.core (mkGate opF l r)) + theta1 b (.core (mkGate opF l r)) ≤ 224 := by
  have hle88 {u w : Fin n} (tl' : OrderedTwig l u w) (tr' : OrderedTwig r u w)
      {val c : Bool} (hc : cleanRestrict1 u val (.core (mkGate opF l r)) = .const c) :
      theta1 u (.core (mkGate opF l r)) ≤ 88 := by
    have := thetaVal_eq_16_of_const hc
    have := twig_same2_sc_le_72 opF tl' tr' (!val)
    cases val <;> simp only [theta1_eq_add, Bool.not_false, Bool.not_true] at * <;> omega
  have hsame_op (isLeft : Bool) {t} (ht : t = if isLeft then l else r) (T : OrderedTwig t a b)
      (hop : T.op = opF) :
      theta1 a (.core (mkGate opF l r)) + theta1 b (.core (mkGate opF l r)) ≤ 224 := by
    have hc {u w} (T' : OrderedTwig t u w) (hT : T'.op = opF) :
        cleanRestrict1 u (if opF then !T'.va else T'.va) (.core (mkGate opF l r)) =
          .const (!opF) := by
      rw [cleanRestrict1_bin]
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at ht <;>
        rw [← ht, T'.restrict_a, hT] <;> cases opF <;> cases T'.va <;>
        cases cleanRestrict1 u _ _ with | const c => cases c <;> rfl | core _ => rfl
    exact (Nat.add_le_add (hle88 tl tr (hc T hop))
      (hle88 tl.swap tr.swap (hc T.swap hop))).trans (by decide)
  by_cases hLF : tl.op = opF
  · exact hsame_op true rfl tl hLF
  by_cases hRF : tr.op = opF
  · exact hsame_op false rfl tr hRF
  have hopL : tl.op = !opF := by grind
  have hopR : tr.op = !opF := by grind
  have hconst {u w} (tl' : OrderedTwig l u w) (tr' : OrderedTwig r u w)
      (hL : tl'.op = !opF) (hR : tr'.op = !opF) (ho1 : litOpp tl'.la tr'.la = false) :
      tr'.va = tl'.va ∧
        ∃ c, cleanRestrict1 u (if opF then tl'.va else !tl'.va)
          (.core (mkGate opF l r)) = .const c := by
    have hva : tr'.va = tl'.va := by
      grind [litOpp_false_eq (leafVar?_of_leafSat? tl'.sat_a) (leafVar?_of_leafSat? tr'.sat_a) ho1,
        tl'.sat_a, tr'.sat_a]
    exact ⟨hva, by cases opF <;> cases h : tl'.va <;>
      simp [tl'.restrict_a, tr'.restrict_a, hL, hR, hva, h, cleanRestrict1_bin,
        fixGate, fixAnd, fixOr, mkAnd, mkOr]⟩
  have hboth {u w} (tl' : OrderedTwig l u w) (tr' : OrderedTwig r u w)
      (hL : tl'.op = !opF) (hR : tr'.op = !opF)
      (ho1 : litOpp tl'.la tr'.la = false) (ho2 : litOpp tl'.lb tr'.lb = true) :
      theta1 u (.core (mkGate opF l r)) + theta1 w (.core (mkGate opF l r)) ≤ 224 := by
    have ⟨hva, _, hc1⟩ := hconst tl' tr' hL hR ho1
    have hs1 := thetaVal_eq_16_of_const hc1
    have hs2 := thetaVal_eq_16_of_const (i := u) (val := !(if opF then tl'.va else !tl'.va))
      (cb := !opF) (E := .core (mkGate opF l r)) <| by
        cases opF <;> cases h : tl'.va <;>
          simp only [tl'.restrict_a, tr'.restrict_a, hL, hR, hva, h, cleanRestrict1_bin,
            Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
          rcases litOpp_some ho2 with ⟨x, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩ <;>
          simp [hx1, hx2, fixGate, fixAnd, fixAndCore, fixOr, fixOrCore, leafSat?, occurs,
            cleanExt, mkAnd, mkOr]
    have := twig_same2_sc_le_72 opF tl'.swap tr'.swap false
    have := twig_same2_sc_le_72 opF tl'.swap tr'.swap true
    cases h : (if opF then tl'.va else !tl'.va) <;>
      simp only [h, theta1_eq_add, Bool.not_false, Bool.not_true] at hs1 hs2 ⊢ <;> omega
  cases ho_a : litOpp tl.la tr.la <;> cases ho_b : litOpp tl.lb tr.lb
  · exact (Nat.add_le_add (hle88 tl tr (hconst tl tr hopL hopR ho_a).2.choose_spec)
      (hle88 tl.swap tr.swap
        (hconst tl.swap tr.swap hopL hopR ho_b).2.choose_spec)).trans (by decide)
  · exact hboth tl tr hopL hopR ho_a ho_b
  · exact (Nat.add_comm _ _).le.trans (hboth tl.swap tr.swap hopL hopR ho_b ho_a)
  · rw [tl.eq_gate, tr.eq_gate, hopL, hopR] at hnx
    rcases tl.children_eq with ⟨hlx, hly⟩ | ⟨hlx, hly⟩ <;>
      rcases tr.children_eq with ⟨hrx, hry⟩ | ⟨hrx, hry⟩ <;>
      cases opF <;> simp [hlx, hly, hrx, hry, mkGate, isXnor2Bool, isComplementaryTwigPair,
        leafVar?_of_leafSat? tl.sat_a, leafVar?_of_leafSat? tl.sat_b,
        hab, hab.symm, ho_a, ho_b] at hnx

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
  have hmu2 {G : NnfFormula n} (hG : G.leafCount = 2) : mu G = 16 := by
    have := two_mul_tw_le_leafCount G
    have := tw_pos_of_two_le_leafCount G (by omega)
    simp only [mu]; omega
  have hmuF : mu F = 32 := by rw [mu_mkGate_of_two_le opF (by omega) (by omega), hmu2 hl, hmu2 hr]
  obtain ⟨tl⟩ := twig_restrict_ordered l a b hl hoccl hcl
  obtain ⟨tr⟩ := twig_restrict_ordered r a b hr hoccr hcr
  have hAL := twig_same2_ab_sum_le_224 opF hab tl tr hnx
  have hsum := congrArg List.sum <| List.map_congr_left (l := V) fun i _ =>
    show theta1 i (.core F) + (if i = a then 512 else 0) + (if i = b then 512 else 0) =
        512 + (if i = a then theta1 a (.core F) else 0) +
          (if i = b then theta1 b (.core F) else 0) by
      rcases eq_or_ne i a with rfl | hia
      · simp [hab, Nat.add_comm]
      · rcases eq_or_ne i b with rfl | hib
        · simp [hia, Nat.add_comm]
        · simp only [hia, hib, ↓reduceIte, theta1, cleanRestrict1_of_not_occurs i _ F hcleanF (by
            cases opF <;> simp only [F, mkGate, ↓reduceIte, Bool.false_eq_true, occurs,
              occurs_eq_false_of_two hoccl hia hib, occurs_eq_false_of_two hoccr hia hib,
              Bool.or_self]),
            isLe1_of_two_le (by cases opF <;> simp only [F, mkGate, ↓reduceIte, Bool.false_eq_true,
              NnfFormula.leafCount, hl, hr] <;> omega : 2 ≤ F.leafCount),
            muExt, hmuF, Nat.add_zero]
  simp only [List.sum_map_add, sum_theta_eq, List.map_const', List.sum_replicate, smul_eq_mul,
    List.sum_map_ite_eq_of_nodup hnd, haV, hbV, ↓reduceIte, hmuF, F] at hsum ⊢; omega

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
  by_cases hx_or : isXnor2Bool l = true ∨ isXnor2Bool r = true
  · have hmatch {X : NnfFormula n} {u w : Fin n} (hcX : IsClean X)
        (hsuppX : SupportedOn V (.core X))
        (hxX : isXnor2Bool X = true) (hoccX0 : ∀ v, occurs v X = true ↔ v = u ∨ v = w) :
        ∀ val, ∃ s, cleanRestrict1 u val (.core X) = .core s ∧ leafVar? s = some w := by
      obtain ⟨x, y, hxy_ne, -, -, hoccX, hxa, hxb⟩ :=
        (xnor2_stats V hnd X hcX hsuppX hxX).exists_both_vars
      rcases (hoccX0 x).mp ((hoccX x).mpr (Or.inl rfl)) with rfl | rfl <;>
        rcases (hoccX0 y).mp ((hoccX y).mpr (Or.inr rfl)) with rfl | rfl <;>
        first | exact absurd rfl hxy_ne | exact hxa | exact hxb
    have huse {u w : Fin n} (hlc' : TwoVarCollapse V l u w) (hrc' : TwoVarCollapse V r u w) :
        theta1 u (.core (mkGate op l r)) + 0 ≤ mu8 u (.core l) + mu8 u (.core r) + 0 := by
      obtain ⟨val, ll, lr, hll, hvll, hlr, hvlr⟩ : ∃ val ll lr,
          cleanRestrict1 u val (.core l) = .core ll ∧ leafVar? ll = some w ∧
          cleanRestrict1 u val (.core r) = .core lr ∧ leafVar? lr = some w :=
        hx_or.elim
          (fun hxl => hrc'.exists_lit_left.imp fun v ⟨lr, h1, h2⟩ =>
            (hmatch hcl hsuppL hxl hlc'.occurs_iff v).imp fun ll ⟨h3, h4⟩ => ⟨lr, h3, h4, h1, h2⟩)
          (fun hxr => hlc'.exists_lit_left.imp fun v ⟨ll, h1, h2⟩ =>
            ⟨ll, (hmatch hcr hsuppR hxr hrc'.occurs_iff v).imp fun lr ⟨h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩)
      have hoth := binTheta_base_both op u (!val) l r
      cases op <;> [have hs := fixOr_theta_same_litVar ll lr w hvll hvlr;
        have hs := fixAnd_theta_same_litVar ll lr w hvll hvlr] <;> cases val <;>
        simp only [theta1_eq_add, thetaVal, cleanRestrict1_bin, fixGate, mu8, muExt, hll, hlr,
          hlc'.isLe1_left, hrc'.isLe1_left, isLe1_of_leaf (isLeaf_of_leafVar? hvll),
          isLe1_of_leaf (isLeaf_of_leafVar? hvlr), and_self, Bool.not_false, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte] at hs hoth ⊢ <;> omega
    refine bin_omega_of_pointwise V op l r hl2 hr2 hSl hSr
      (fun _ => 0) (fun _ => 0) (fun i _ => ?_) le_rfl
    rcases eq_or_ne i a with rfl | hia
    · exact huse hlc hrc
    · rcases eq_or_ne i b with rfl | hib
      · exact huse hlc.symm hrc.symm
      · simpa only [Nat.add_zero] using theta1_le_mu8_of_not_occurs op i l r hl2 hr2
          (Or.inl ⟨hcl, occurs_eq_false_of_two hlc.occurs_iff hia hib⟩)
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
  rcases eq_or_ne a c with rfl | hac
  · exact (eq_or_ne b d).elim (fun h => hsame (h ▸ hrc)) fun hbd => hsh hbd hlc hrc
  · rcases eq_or_ne a d with rfl | had
    · exact (eq_or_ne b c).elim (fun h => hsame (h ▸ hrc.symm)) fun hbc => hsh hbc hlc hrc.symm
    · rcases eq_or_ne b c with rfl | hbc
      · exact hsh had hlc.symm hrc
      · rcases eq_or_ne b d with rfl | hbd
        · exact hsh hac hlc.symm hrc.symm
        · exact bin_omega_of_pointwise V op l r hl2 hr2 hbl.mu_le hbr.mu_le (fun _ => 0)
            (fun _ => 0) (fun i _ => by
              simpa only [Nat.add_zero] using theta1_le_mu8_of_not_occurs op i l r hl2 hr2
                (if hia : i = a then
                  Or.inr ⟨hcr, occurs_eq_false_of_two hrc.occurs_iff (hia ▸ hac) (hia ▸ had)⟩
                else if hib : i = b then
                  Or.inr ⟨hcr, occurs_eq_false_of_two hrc.occurs_iff (hib ▸ hbc) (hib ▸ hbd)⟩
                else Or.inl ⟨hcl, occurs_eq_false_of_two hlc.occurs_iff hia hib⟩)) le_rfl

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
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
    (isLeaf_iff_leafVar? lit ▸ (leafCount_eq_one_iff_isLeaf lit).mp hlit1)
  have haV : a ∈ V := by
    have hocc : occurs a lit = true := by simp [leafVar?_occurs ha]
    cases litOnLeft <;> [exact hsuppr a hocc; exact hsuppl a hocc]
  have hstep (neg_s : Nat)
      (hOms : 8 * muSum1 V (.core sib) + 25 * mu sib + 16 * kLe1 V (.core sib) ≤
        16 * V.length * mu sib + neg_s) :
      8 * muSum1 V (.core (mkGate op l r)) + 25 * mu (mkGate op l r) +
        16 * kLe1 V (.core (mkGate op l r)) + 8 * mu sib ≤
        16 * V.length * mu (mkGate op l r) + neg_s + 79 := by
    cases litOnLeft <;>
      simp only [lit, sib, Bool.false_eq_true, ↓reduceIte] at ha hsib3 hOms ⊢ <;>
      cases op <;>
      first
      | exact (one_leaf_step_R V hnd l r a (by omega) ha hcl
          (hsib.right_not_occurs a ha) haV neg_s hOms).2
      | exact (one_leaf_step_R V hnd l r a (by omega) ha hcl
          (hsib.right_not_occurs a ha) haV neg_s hOms).1
      | exact (one_leaf_step_L V hnd l r a ha (by omega) hcr
          (hsib.left_not_occurs a ha) haV neg_s hOms).2
      | exact (one_leaf_step_L V hnd l r a ha (by omega) hcr
          (hsib.left_not_occurs a ha) haV neg_s hOms).1
  cases hsx : isXnor2Bool sib with
  | true =>
    have := mu_of_isXnor2Bool hsx ▸ hstep 64 (ihs.bad2Var (Or.inr hsx)).omega_le
    omega
  | false =>
    have := mu_ge_16_of_two_le (by omega : 2 ≤ sib.leafCount)
    have := if hs3 : sib.leafCount = 3 then hstep 15 (ihs.three_leaf_omega hs3)
      else (hstep 0 (ihs.omega_ge4 hsx (by omega))).trans
        (Nat.add_le_add_right (Nat.add_le_add_left (Nat.zero_le 15) _) 79)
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
  have hcomb (keepRight : Bool) (s₁ s₂ : Nat) (hbal : s₂ ≤ s₁)
      (hmu : 8 * muSum1 V (.core (if keepRight then l else r)) +
        25 * mu (if keepRight then l else r) + s₁ ≤ 16 * V.length * mu (if keepRight then l else r))
      (hom : 8 * muSum1 V (.core (if keepRight then r else l)) +
        25 * mu (if keepRight then r else l) + 16 * kLe1 V (.core (if keepRight then r else l)) ≤
        16 * V.length * mu (if keepRight then r else l) + s₂) :
      8 * muSum1 V (.core (mkGate op l r)) + 25 * mu (mkGate op l r) +
        16 * kLe1 V (.core (mkGate op l r)) ≤ 16 * V.length * mu (mkGate op l r) := by
    have hsum := List.sum_le_sum fun i (_ : i ∈ V) => theta1_le_side op keepRight i l r
    rw [sum_theta_eq, List.sum_map_add, List.sum_map_add, sum_mu8_eq, sum_mu8_eq,
      List.sum_map_mul_left] at hsum
    rw [mu_mkGate_of_two_le op hl2 hr2, Nat.mul_add (16 * V.length), Nat.mul_add 25]
    cases keepRight <;> simp only [kLe1, Bool.false_eq_true, ↓reduceIte] at hmu hom hsum ⊢ <;> omega
  by_cases hr4 : 4 ≤ r.leafCount ∧ isXnor2Bool r = false
  · exact hcomb true 0 0 le_rfl ihl.mu_le (ihr.omega_ge4 hr4.2 hr4.1)
  by_cases hl4 : 4 ≤ l.leafCount ∧ isXnor2Bool l = false
  · exact hcomb false 0 0 le_rfl ihr.mu_le (ihl.omega_ge4 hl4.2 hl4.1)
  have hsmall {G : NnfFormula n} (h2 : 2 ≤ G.leafCount)
      (hn : ¬(4 ≤ G.leafCount ∧ isXnor2Bool G = false)) :
      G.leafCount = 3 ∨ (G.leafCount = 2 ∨ isXnor2Bool G = true) := by
    cases h : isXnor2Bool G <;> grind
  rcases hsmall hl2 hl4 with hl3 | hlb <;> rcases hsmall hr2 hr4 with hr3 | hrb
  · exact hcomb true 33 15 (by decide) (ihl.three_leaf_mu hl3) (ihr.three_leaf_omega hr3)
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
      exact ⟨hbad.mu_le, fun _ _ => by omega, fun _ => by omega, fun _ => by omega, fun _ => hbad⟩
    by_cases hL3eq : F.leafCount = 3
    · have h3 := three_leaf_stats V hnd F hc hsupp hL3eq
      exact ⟨Nat.le_of_add_right_le h3.mu_surplus, fun _ _ => by omega, fun _ => h3.mu_surplus,
        fun _ => h3.omega_le, fun hbad => hbad.elim (by omega) fun hx =>
          absurd (leafCount_of_isXnor2Bool hx) (by omega)⟩
    cases hx : isXnor2Bool F with
    | true =>
      have hbad := (xnor2_stats V hnd F hc hsupp hx).bad2Var
      exact ⟨hbad.mu_le, fun hxf _ => by simp_all, fun _ => by omega, fun _ => by omega,
        fun _ => hbad⟩
    | false =>
      have hOm : 8 * muSum1 V (.core F) + 25 * mu F + 16 * kLe1 V (.core F) ≤
          16 * V.length * mu F := by
        obtain ⟨op, l, r, rfl⟩ : ∃ op l r, mkGate op l r = F := match F, hL2 with
          | .var _, h | .nvar _, h => absurd h (by simp [NnfFormula.leafCount])
          | .and l r, _ => ⟨true, l, r, rfl⟩ | .or l r, _ => ⟨false, l, r, rfl⟩
        have := nnfFormula_leafCount_pos l
        have := nnfFormula_leafCount_pos r
        have hFleaf : (mkGate op l r).leafCount = l.leafCount + r.leafCount := by cases op <;> rfl
        have ⟨hcl, hcr, hsib⟩ : IsClean l ∧ IsClean r ∧ SibOK l r := by
          cases op <;> cases hc <;> exact ⟨‹_›, ‹_›, ‹_›⟩
        have hsuppl : SupportedOn V (.core l) := fun u hu =>
          hsupp u (by cases op <;> simp [extOccurs, mkGate, occurs, show occurs u l = true from hu])
        have hsuppr : SupportedOn V (.core r) := fun u hu =>
          hsupp u (by cases op <;> simp [extOccurs, mkGate, occurs, show occurs u r = true from hu])
        by_cases hl1 : l.leafCount = 1
        · exact pz_omega_one_leaf V hnd op true l r hcl hcr hsib hsuppl hsuppr hl1
            (show 3 ≤ r.leafCount by omega)
            (pz_omega_nonneg V hnd k r (by omega) hcr hsuppr (by omega))
        by_cases hr1 : r.leafCount = 1
        · exact pz_omega_one_leaf V hnd op false l r hcl hcr hsib hsuppl hsuppr hr1
            (show 3 ≤ l.leafCount by omega)
            (pz_omega_nonneg V hnd k l (by omega) hcl hsuppl (by omega))
        exact pz_omega_two_ge2 V hnd op l r (by omega) (by omega) hcl hcr hc hsuppl hsuppr hx
          (pz_omega_nonneg V hnd k l (by omega) hcl hsuppl (by omega))
          (pz_omega_nonneg V hnd k r (by omega) hcr hsuppr (by omega))
      exact ⟨by omega, fun _ _ => hOm, fun _ => by omega, fun _ => by omega,
        fun hbad => hbad.elim (by omega) fun hx' => by simp_all⟩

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
    · have hlf := (leafCount_eq_one_iff_isLeaf F).mp h1
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (isLeaf_iff_leafVar? F ▸ hlf)
      have haV : a ∈ V := hsupp a (by simp [extOccurs, leafVar?_occurs ha])
      have hsum := congrArg List.sum <| List.map_congr_left (l := V) fun i _ =>
        show (muExt (cleanRestrict1 i false (.core F)) + muExt (cleanRestrict1 i true (.core F))) +
            (if i = a then 14 else 0) = 14 by
          rcases eq_or_ne i a with rfl | hia
          · rcases leafVar?_some ha with rfl | rfl <;>
              simp [cleanRestrict1, restrictExt, cleanExt, muExt]
          · simp [hia, cleanRestrict1_of_leafVar?_ne _ ha hia, muExt, mu_leaf hlf]
      rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul,
        List.sum_map_ite_eq_of_nodup hnd, ite_eq_left haV] at hsum
      have := List.length_pos_of_mem haV
      simp only [muSum1, muExt, mu_leaf hlf] at hsum ⊢; omega
    · have := nnfFormula_leafCount_pos F
      have := (pz_omega_nonneg V hnd F.leafCount F le_rfl hc hsupp (by omega)).mu_le
      simp only [muExt]; omega

end Cslib.Circuits.Boolean.PatersonZwick
