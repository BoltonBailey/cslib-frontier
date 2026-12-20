/-
Copyright (c) 2026 Johannes Bausch, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Prune
public import CslibFrontier.Computability.DecisionTree.Restrict
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import CslibFrontier.Foundations.Data.BitString.Parity.Weight
import CslibFrontier.Foundations.Data.BitString.Sign.Parity
import CslibFrontier.Foundations.Data.Finset.CardFilter
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Internal Read-Once Restriction, Chebyshev Tail, and Complex-Product Fourier Helpers

Internal infrastructure supporting
`CslibFrontier.Computability.Circuit.Quantum.ParityHalvingAC0.AC0Ceiling` without depending on
`PoorMansCat`, `AC0`, or `Hastad`:

1. **Stage 2 read-once restriction and Chebyshev tail (`stageTwoAssign`, `stageTwoFreeCount`)**:
   unified read-once node-splitting counting bounds showing that a balanced `Fin (2 * B)` random
   restriction collapses pruned decision trees to depth `≤ 1` except on an `s ^ 2 / B ^ 2` fraction
   (`card_filter_depth_restrict_ge_two_le`), and leaves `> m / (2 * B)` free bits except on a
   `4 * B / m` fraction (`card_filter_stageTwoFreeCount_le`).
2. **Stage 3 affine parity and complex-product Fourier bound**: depth-`≤ 1` decision trees compute
   affine Boolean functions (`exists_parityOn_xor_const_of_forall_depth_le_one`), and the
   even-weight complex-product sum is bounded by `(√2) ^ k` (`norm_sum_evenWeight_sign_I_pow_le`).
-/

public section

namespace Cslib.Quantum.ParityHalvingAC0.Internal

open Cslib.BitString Cslib.DecisionTree Finset

/-! ### 1. Pure-`Finset` decision-tree depth-1 collapse and Chebyshev tail -/

/-- Second-stage restriction encoded by `u : Fin m → Fin (2 * B)` (for `B ≥ 2`): `u i < 2` leaves
bit `i` free (probability `1 / B`), `2 ≤ u i ≤ B` fixes it to `false` (probability
`(B - 1) / (2 * B)`), and `B < u i` fixes it to `true` (probability `(B - 1) / (2 * B)`). -/
@[expose] def stageTwoAssign {m : ℕ} (B : ℕ) (u : Fin m → Fin (2 * B)) :
    PartialAssignment (Fin m) :=
  fun i =>
    if (u i).val < 2 then none
    else if (u i).val ≤ B then some false
    else some true

/-- Number of coordinates left free by `stageTwoAssign B u`. -/
@[expose] def stageTwoFreeCount {m : ℕ} (B : ℕ) (u : Fin m → Fin (2 * B)) : ℕ :=
  (Finset.univ.filter fun i : Fin m => (u i).val < 2).card

/-- The number of free coordinates of `stageTwoAssign B u` equals `stageTwoFreeCount B u`. -/
theorem card_free_stageTwoAssign {m : ℕ} (B : ℕ) (u : Fin m → Fin (2 * B)) :
    (stageTwoAssign B u).free.card = stageTwoFreeCount B u := by
  refine congrArg card (ext fun i => ?_)
  simp only [PartialAssignment.mem_free, stageTwoAssign, mem_filter, mem_univ, true_and]
  split_ifs with h1 <;> simp [h1]

private theorem restrict_stageTwoAssign_update_of_queriesDistinctFrom {m B : ℕ}
    {A : Finset (Fin m)} {t : DecisionTree (Fin m) Bool} (ht : t.QueriesDistinctFrom A)
    {i : Fin m} (hi : i ∈ A) (u : Fin m → Fin (2 * B)) (v : Fin (2 * B)) :
    t.restrict (stageTwoAssign B (Function.update u i v)) = t.restrict (stageTwoAssign B u) := by
  induction t generalizing A with
  | leaf _ => rfl
  | node j t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hj, h₀, h₁⟩ := ht
    have hne : j ≠ i := fun h => hj (h ▸ hi)
    simp only [DecisionTree.restrict, stageTwoAssign, Function.update_of_ne hne,
      ih₀ h₀ (mem_insert_of_mem hi), ih₁ h₁ (mem_insert_of_mem hi)]

/-- Factoring out an independent coordinate `i` from a `Finset` count over `Fin m → Fin N`. -/
private theorem mul_card_filter_coord_mem_and_indep {m N : ℕ} (hN : 0 < N) (i : Fin m)
    (A : Finset (Fin N)) (Q : (Fin m → Fin N) → Prop) [DecidablePred Q]
    (hQ : ∀ u v, Q (Function.update u i v) ↔ Q u) :
    N * (univ.filter fun u : Fin m → Fin N => u i ∈ A ∧ Q u).card =
      A.card * (univ.filter Q).card := by
  let v₀ : Fin N := ⟨0, hN⟩
  have hfactor (S : Finset (Fin N)) :
      (univ.filter fun u : Fin m → Fin N => u i ∈ S ∧ Q u).card =
        S.card * (univ.filter fun u : Fin m → Fin N => u i = v₀ ∧ Q u).card := by
    rw [← card_product]
    refine card_nbij' (fun u => (u i, Function.update u i v₀)) (fun p => Function.update p.2 i p.1)
      (fun u hu => by simp_all) (fun p hp => by simp_all)
      (fun u _ => by simp) (fun p hp => by ext : 1 <;> simp_all)
  have hall : univ.filter Q = univ.filter fun u : Fin m → Fin N => u i ∈ univ ∧ Q u := by simp
  rw [hfactor A, hall, hfactor univ, card_univ, Fintype.card_fin]
  ring

/-- Exact cardinalities of the three `stageTwoAssign B` buckets on `Fin (2 * B)` for `B ≥ 2`:
`2` free values, `B - 1` `false` values, and `B - 1` `true` values. -/
theorem card_stageTwo_buckets {B : ℕ} (hB : 2 ≤ B) :
    (Finset.univ.filter fun v : Fin (2 * B) => v.val < 2).card = 2 ∧
    (Finset.univ.filter fun v : Fin (2 * B) => ¬ v.val < 2 ∧ v.val ≤ B).card = B - 1 ∧
    (Finset.univ.filter fun v : Fin (2 * B) => ¬ v.val < 2 ∧ ¬ v.val ≤ B).card = B - 1 := by
  have hinterval (a len : ℕ) (hbound : a + len ≤ 2 * B) (p : Fin (2 * B) → Prop) [DecidablePred p]
      (hp : ∀ v, p v ↔ a ≤ v.val ∧ v.val < a + len) : (univ.filter p).card = len :=
    (card_bij (t := Ico a (a + len)) (fun v _ => v.val)
      (fun v hv => mem_Ico.2 ((hp v).1 (mem_filter.1 hv).2))
      (fun _ _ _ _ h => Fin.ext h)
      (fun k hk => ⟨⟨k, Nat.lt_of_lt_of_le (mem_Ico.1 hk).2 hbound⟩,
        mem_filter.2 ⟨mem_univ _, (hp _).2 (mem_Ico.1 hk)⟩, rfl⟩)).trans (by simp)
  exact ⟨hinterval 0 2 (by omega) _ (by omega),
    hinterval 2 (B - 1) (by omega) _ (by omega),
    hinterval (B + 1) (B - 1) (by omega) _ (by omega)⟩

private def depthRestrictCard {m : ℕ} (B k : ℕ) (t : DecisionTree (Fin m) Bool) : ℕ :=
  (univ.filter fun u : Fin m → Fin (2 * B) => k ≤ (t.restrict (stageTwoAssign B u)).depth).card

/-- Unified read-once node-splitting induction bounding `c * depthRestrictCard B k t` under
`stageTwoAssign B` by `f t.depth * (2 * B) ^ m`. -/
private theorem mul_depthRestrictCard_le {m B k c : ℕ} (hB : 2 ≤ B) (hk : 1 ≤ k)
    (f g : ℕ → ℕ) (hf : Monotone f)
    (P : DecisionTree (Fin m) Bool → DecisionTree (Fin m) Bool → (Fin m → Fin (2 * B)) → Prop)
    [∀ t₀ t₁, DecidablePred (P t₀ t₁)]
    (hP_indep : ∀ {A i t₀ t₁}, t₀.QueriesDistinctFrom (insert i A) →
      t₁.QueriesDistinctFrom (insert i A) →
      ∀ u v, P t₀ t₁ (Function.update u i v) ↔ P t₀ t₁ u)
    (hP_imp : ∀ {i t₀ t₁ u}, (u i).val < 2 →
      k ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth → P t₀ t₁ u)
    (hP_card : ∀ {A i t₀ t₁}, t₀.QueriesDistinctFrom (insert i A) →
      t₁.QueriesDistinctFrom (insert i A) →
      c * (univ.filter (P t₀ t₁)).card ≤ g (max t₀.depth t₁.depth) * (2 * B) ^ m)
    (hcoeff : ∀ d', 2 * g d' + 2 * (B - 1) * f d' ≤ 2 * B * f (d' + 1))
    {A : Finset (Fin m)} (t : DecisionTree (Fin m) Bool) (ht : t.QueriesDistinctFrom A) :
    c * depthRestrictCard B k t ≤ f t.depth * (2 * B) ^ m := by
  induction t generalizing A with
  | leaf b =>
    rw [depthRestrictCard, filter_false_of_mem fun _ _ => by
      simp only [DecisionTree.restrict, DecisionTree.depth_leaf]
      omega]
    simp
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨_, hro₀, hro₁⟩ := ht
    obtain ⟨hAfree, hAfalse, hAtrue⟩ := card_stageTwo_buckets hB
    set Afree : Finset (Fin (2 * B)) := univ.filter fun v => v.val < 2
    set Afalse : Finset (Fin (2 * B)) := univ.filter fun v => ¬ v.val < 2 ∧ v.val ≤ B
    set Atrue : Finset (Fin (2 * B)) := univ.filter fun v => ¬ v.val < 2 ∧ ¬ v.val ≤ B
    have hsub : (univ.filter fun u : Fin m → Fin (2 * B) =>
        k ≤ ((DecisionTree.node i t₀ t₁).restrict (stageTwoAssign B u)).depth) ⊆
        ((univ.filter fun u => u i ∈ Afree ∧ P t₀ t₁ u) ∪
        (univ.filter fun u => u i ∈ Afalse ∧ k ≤ (t₀.restrict (stageTwoAssign B u)).depth)) ∪
        (univ.filter fun u => u i ∈ Atrue ∧ k ≤ (t₁.restrict (stageTwoAssign B u)).depth) := by
      intro u hu
      have hdepth := (mem_filter.1 hu).2
      simp only [Afree, Afalse, Atrue, mem_union, mem_filter, mem_univ, true_and]
      by_cases h1 : (u i).val < 2
      · exact Or.inl (Or.inl ⟨h1, hP_imp h1 hdepth⟩)
      · by_cases h2 : (u i).val ≤ B
        · simp only [DecisionTree.restrict, stageTwoAssign, ite_eq_right h1, ite_eq_left h2,
            Bool.cond_false] at hdepth
          exact Or.inl (Or.inr ⟨⟨h1, h2⟩, hdepth⟩)
        · simp only [DecisionTree.restrict, stageTwoAssign, ite_eq_right h1, ite_eq_right h2,
            Bool.cond_true] at hdepth
          exact Or.inr ⟨⟨h1, h2⟩, hdepth⟩
    have hsplit := (card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    have hcfree := hAfree ▸ mul_card_filter_coord_mem_and_indep (by omega : 0 < 2 * B) i Afree
      (P t₀ t₁) (hP_indep hro₀ hro₁)
    have hcfalse := hAfalse ▸ mul_card_filter_coord_mem_and_indep (by omega : 0 < 2 * B) i Afalse
      (fun u => k ≤ (t₀.restrict (stageTwoAssign B u)).depth) (fun u v => by
        rw [restrict_stageTwoAssign_update_of_queriesDistinctFrom hro₀ (mem_insert_self i A)])
    have hctrue := hAtrue ▸ mul_card_filter_coord_mem_and_indep (by omega : 0 < 2 * B) i Atrue
      (fun u => k ≤ (t₁.restrict (stageTwoAssign B u)).depth) (fun u v => by
        rw [restrict_stageTwoAssign_update_of_queriesDistinctFrom hro₁ (mem_insert_self i A)])
    have hstep : 2 * B * depthRestrictCard B k (.node i t₀ t₁) ≤
        2 * (univ.filter (P t₀ t₁)).card +
          (B - 1) * depthRestrictCard B k t₀ + (B - 1) * depthRestrictCard B k t₁ := by
      have hmul := Nat.mul_le_mul_left (2 * B) hsplit
      unfold depthRestrictCard
      linarith
    set d' := max t₀.depth t₁.depth
    have h0 := (ih₀ hro₀).trans (Nat.mul_le_mul_right _ (hf (le_max_left t₀.depth t₁.depth)))
    have h1 := (ih₁ hro₁).trans (Nat.mul_le_mul_right _ (hf (le_max_right t₀.depth t₁.depth)))
    have hP := hP_card hro₀ hro₁
    refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < 2 * B)
    calc 2 * B * (c * depthRestrictCard B k (.node i t₀ t₁))
        = c * (2 * B * depthRestrictCard B k (.node i t₀ t₁)) := by ring
      _ ≤ 2 * (c * (univ.filter (P t₀ t₁)).card) +
            (B - 1) * (c * depthRestrictCard B k t₀) +
            (B - 1) * (c * depthRestrictCard B k t₁) := by
          have := Nat.mul_le_mul_left c hstep
          linarith
      _ ≤ 2 * (g d' * (2 * B) ^ m) +
            (B - 1) * (f d' * (2 * B) ^ m) +
            (B - 1) * (f d' * (2 * B) ^ m) := by gcongr
      _ = (2 * g d' + 2 * (B - 1) * f d') * (2 * B) ^ m := by ring
      _ ≤ (2 * B * f (d' + 1)) * (2 * B) ^ m := Nat.mul_le_mul_right _ (hcoeff d')
      _ = 2 * B * (f (DecisionTree.node i t₀ t₁).depth * (2 * B) ^ m) := by
          simp only [DecisionTree.depth_node, d']
          ring

/-- Depth-`≥ 1` collapse bound for read-once decision trees under `stageTwoAssign B`:
at most a `t.depth / B` fraction of `u : Fin m → Fin (2 * B)` leave `t.restrict` non-constant. -/
private theorem card_filter_depth_restrict_ge_one_le_of_queriesDistinctFrom {m B : ℕ} (hB : 2 ≤ B)
    {A : Finset (Fin m)} (t : DecisionTree (Fin m) Bool) (ht : t.QueriesDistinctFrom A) :
    B * depthRestrictCard B 1 t ≤ t.depth * (2 * B) ^ m :=
  mul_depthRestrictCard_le hB le_rfl (fun d => d) (fun _ => B) monotone_id (fun _ _ _ => True)
    (fun _ _ _ _ => Iff.rfl) (fun _ _ => trivial)
    (fun _ _ => by simp only [filter_true, card_univ, Fintype.card_fun, Fintype.card_fin, le_refl])
    (fun d' => by nlinarith [Nat.sub_le B 1]) t ht

/-- Decision-tree depth-`≥ 2` collapse bound (for any decision tree, after pruning repeated
queries). -/
theorem card_filter_depth_restrict_ge_two_le {m B : ℕ} (hB : 2 ≤ B)
    (t : DecisionTree (Fin m) Bool) :
    B ^ 2 * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        2 ≤ ((t.prune PartialAssignment.empty).restrict (stageTwoAssign B u)).depth).card ≤
      t.depth * (t.depth - 1) * (2 * B) ^ m := by
  refine (mul_depthRestrictCard_le hB (by omega : 1 ≤ 2) (fun d => d * (d - 1))
    (fun d' => 2 * B * d') (fun _ _ h => Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))
    (fun t₀ t₁ u => 1 ≤ (t₀.restrict (stageTwoAssign B u)).depth ∨
      1 ≤ (t₁.restrict (stageTwoAssign B u)).depth)
    (fun hro₀ hro₁ u v => by
      rw [restrict_stageTwoAssign_update_of_queriesDistinctFrom hro₀ (mem_insert_self _ _),
        restrict_stageTwoAssign_update_of_queriesDistinctFrom hro₁ (mem_insert_self _ _)])
    (fun h1 hdepth => by
      simp only [DecisionTree.restrict, stageTwoAssign, ite_eq_left h1,
        DecisionTree.depth_node] at hdepth
      omega)
    (fun {A i t₀ t₁} hro₀ hro₁ => by
      have hor : (univ.filter fun u : Fin m → Fin (2 * B) =>
          1 ≤ (t₀.restrict (stageTwoAssign B u)).depth ∨
          1 ≤ (t₁.restrict (stageTwoAssign B u)).depth).card ≤
          depthRestrictCard B 1 t₀ + depthRestrictCard B 1 t₁ := by
        rw [filter_or]
        exact card_union_le _ _
      have h0 := Nat.mul_le_mul_left B
        ((card_filter_depth_restrict_ge_one_le_of_queriesDistinctFrom hB t₀ hro₀).trans
          (Nat.mul_le_mul_right _ (le_max_left t₀.depth t₁.depth)))
      have h1 := Nat.mul_le_mul_left B
        ((card_filter_depth_restrict_ge_one_le_of_queriesDistinctFrom hB t₁ hro₁).trans
          (Nat.mul_le_mul_right _ (le_max_right t₀.depth t₁.depth)))
      have hm := Nat.mul_le_mul_left (B ^ 2) hor
      have hsq : B ^ 2 = B * B := sq B
      linarith)
    (fun d' => by
      cases d' with
      | zero => simp
      | succ d'' =>
        simp only [Nat.add_sub_cancel]
        calc 2 * (2 * B * (d'' + 1)) + 2 * (B - 1) * ((d'' + 1) * d'')
            ≤ 2 * (2 * B * (d'' + 1)) + 2 * B * ((d'' + 1) * d'') :=
              Nat.add_le_add_left
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (Nat.sub_le B 1))) _
          _ = 2 * B * ((d'' + 1 + 1) * (d'' + 1)) := by ring)
    (t.prune PartialAssignment.empty)
    (DecisionTree.queriesDistinctFrom_prune (A := ∅) (by simp) t)).trans ?_
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (DecisionTree.depth_prune_le t _)
    (Nat.sub_le_sub_right (DecisionTree.depth_prune_le t _) 1))

/-- Pure-`Finset` Chebyshev tail for `stageTwoFreeCount B u`: at most a `4 * B / m` fraction of
`u : Fin m → Fin (2 * B)` leave at most `m / (2 * B)` free bits. -/
theorem card_filter_stageTwoFreeCount_le {m B : ℕ} (hB : 2 ≤ B) :
    m * (Finset.univ.filter fun u : Fin m → Fin (2 * B) =>
        2 * B * stageTwoFreeCount B u ≤ m).card ≤ 4 * B * (2 * B) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  let X : Fin (2 * B) → ℤ := fun v => if v.val < 2 then (B : ℤ) - 1 else -1
  have hAfree : (univ.filter fun v : Fin (2 * B) => v.val < 2).card = 2 :=
    (card_stageTwo_buckets hB).1
  have hAnot : ((univ.filter fun v : Fin (2 * B) => ¬ v.val < 2).card : ℤ) = 2 * B - 2 := by
    rw [card_filter_not, card_univ, Fintype.card_fin, hAfree]
    omega
  have hXsum : ∑ v : Fin (2 * B), X v = 0 := by
    simp only [X, sum_ite, sum_const, nsmul_eq_mul, hAfree, hAnot]
    ring
  have hXsq : ∑ v : Fin (2 * B), (X v) ^ 2 = 2 * B * (B - 1) := by
    simp only [X, apply_ite (· ^ 2), sum_ite, sum_const, nsmul_eq_mul, hAfree, hAnot]
    ring
  have hsum_u (u : Fin m → Fin (2 * B)) :
      ∑ i : Fin m, X (u i) = B * stageTwoFreeCount B u - m := by
    have hadd : (stageTwoFreeCount B u : ℤ) +
        ((univ.filter fun i : Fin m => ¬ (u i).val < 2).card : ℤ) = m := by
      exact_mod_cast (card_filter_add_card_filter_not (s := (univ : Finset (Fin m)))
        (fun i => (u i).val < 2)).trans (by simp)
    simp only [X, sum_ite, sum_const, nsmul_eq_mul]
    change (stageTwoFreeCount B u : ℤ) * (B - 1) + _ * -1 = _
    linarith
  have hpair (i j : Fin m) :
      ∑ u : Fin m → Fin (2 * B), X (u i) * X (u j) =
        if i = j then ((B : ℤ) - 1) * (2 * B) ^ m else 0 := by
    rw [← Equiv.sum_comp (Equiv.piSplitAt i fun _ : Fin m => Fin (2 * B)).symm,
      Fintype.sum_prod_type]
    split_ifs with hij
    · subst hij
      simp only [Equiv.piSplitAt_symm_apply, dite_true, ← sq, sum_const, card_univ,
        Fintype.card_pi, Fintype.card_fin, prod_const, Fintype.card_subtype_compl,
        Fintype.card_subtype_eq, nsmul_eq_mul, ← mul_sum, hXsq]
      have hpow : (2 * (B : ℤ)) ^ m = 2 * B * (2 * B) ^ (m - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hm]
      push_cast
      rw [hpow]
      ring
    · simp only [Equiv.piSplitAt_symm_apply, dite_true, dite_eq_right (Ne.symm hij),
        ← mul_sum, ← sum_mul, hXsum, zero_mul]
  have hvar : ∑ u : Fin m → Fin (2 * B), ((B : ℤ) * stageTwoFreeCount B u - m) ^ 2 =
      m * (B - 1) * (2 * B) ^ m := by
    calc ∑ u : Fin m → Fin (2 * B), ((B : ℤ) * stageTwoFreeCount B u - m) ^ 2
        = ∑ i : Fin m, ∑ j : Fin m, ∑ u : Fin m → Fin (2 * B), X (u i) * X (u j) := by
          simp_rw [← hsum_u, sq, sum_mul, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_comm
      _ = m * (B - 1) * (2 * B) ^ m := by
          simp only [hpair, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
  set S := univ.filter fun u : Fin m → Fin (2 * B) => 2 * B * stageTwoFreeCount B u ≤ m
  have hcheb : (m : ℤ) ^ 2 * S.card ≤ 4 * m * B * (2 * B) ^ m := by
    calc (m : ℤ) ^ 2 * S.card
        = ∑ _u ∈ S, (m : ℤ) ^ 2 := by simp [mul_comm]
      _ ≤ ∑ u ∈ S, 4 * ((B : ℤ) * stageTwoFreeCount B u - m) ^ 2 :=
          sum_le_sum fun u hu => by
            have : 2 * (B : ℤ) * stageTwoFreeCount B u ≤ m := by
              exact_mod_cast (mem_filter.1 hu).2
            nlinarith
      _ ≤ ∑ u : Fin m → Fin (2 * B), 4 * ((B : ℤ) * stageTwoFreeCount B u - m) ^ 2 :=
          sum_le_univ_sum_of_nonneg fun _ => by positivity
      _ = 4 * (m * (B - 1) * (2 * B) ^ m) := by rw [← mul_sum, hvar]
      _ ≤ 4 * m * B * (2 * B) ^ m := by
          nlinarith [show (0 : ℤ) ≤ (m : ℤ) * (2 * B) ^ m by positivity]
  refine Nat.le_of_mul_le_mul_left (Int.ofNat_le.1 ?_) hm
  push_cast
  linarith

/-! ### 2. Complex-product Fourier bound for depth-`≤ 1` (affine) parity -/

/-- If every output bit `f j` (`j : Fin n`) is computed by a decision tree of depth `≤ 1`, then
the overall output parity `parity n (fun j => f j w)` is an affine Boolean function
`parityOn S w ^^ c`. -/
theorem exists_parityOn_xor_const_of_forall_depth_le_one {k n : ℕ}
    (f : Fin n → BitString k → Bool)
    (hf : ∀ j : Fin n, ∃ t : DecisionTree (Fin k) Bool, t.Computes (f j) ∧ t.depth ≤ 1) :
    ∃ (S : Finset (Fin k)) (c : Bool), ∀ w : BitString k,
      parity n (fun j => f j w) = (parityOn S w ^^ c) := by
  have haff : ∀ j : Fin n, ∃ (S : Finset (Fin k)) (c : Bool),
      ∀ w : BitString k, f j w = (parityOn S w ^^ c) := by
    intro j
    obtain ⟨t, ht, hd⟩ := hf j
    match t with
    | .leaf b => exact ⟨∅, b, fun w => by simp [← ht w]⟩
    | .node i (.leaf b₀) (.leaf b₁) =>
      exact ⟨if b₀ = b₁ then ∅ else {i}, b₀, fun w => by
        rw [← ht w]
        cases b₀ <;> cases b₁ <;> cases w i <;> simp⟩
    | .node _ (.node _ _ _) _ | .node _ _ (.node _ _ _) =>
      simp only [DecisionTree.depth_node] at hd
      omega
  choose Sj cj hSj using haff
  suffices ∀ A : Finset (Fin n), ∃ (S : Finset (Fin k)) (c : Bool),
      ∀ w : BitString k, parityOn A (fun j => f j w) = (parityOn S w ^^ c) by
    simpa only [parity] using this univ
  intro A
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, false, fun _ => by simp⟩
  | insert j A hj ih =>
    obtain ⟨S, c, hSc⟩ := ih
    exact ⟨symmDiff (Sj j) S, cj j ^^ c, fun w => by
      rw [parityOn_insert hj, hSj j w, hSc w, parityOn_symmDiff]
      cases parityOn (Sj j) w <;> cases cj j <;> cases parityOn S w <;> cases c <;> rfl⟩

private theorem norm_sum_full_signVal_mul_pow {k : ℕ} (S : Finset (Fin k)) {ζ : ℂ}
    (hζ : ζ = Complex.I ∨ ζ = -Complex.I) :
    ‖∑ w : BitString k, ((signVal (parityOn S w) : ℝ) : ℂ) * ζ ^ BitString.weight w‖ =
      (Real.sqrt 2) ^ k := by
  have hterm (w : BitString k) :
      ((signVal (parityOn S w) : ℝ) : ℂ) * ζ ^ BitString.weight w =
        ∏ i : Fin k, (if i ∈ S then ((signVal (w i) : ℝ) : ℂ) else 1) * ζ ^ (w i).toNat := by
    rw [signVal_parityOn, Complex.ofReal_prod, BitString.weight_eq_sum_toNat,
      ← prod_pow_eq_pow_sum, prod_mul_distrib, prod_ite, prod_const_one, mul_one,
      filter_mem_eq_inter, univ_inter]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin k) (b : Bool) =>
    (if i ∈ S then ((signVal b : ℝ) : ℂ) else 1) * ζ ^ b.toNat), norm_prod]
  have hfac (i : Fin k) :
      ‖∑ b : Bool, (if i ∈ S then ((signVal b : ℝ) : ℂ) else 1) * ζ ^ b.toNat‖ = Real.sqrt 2 := by
    rw [Fintype.sum_bool, Complex.norm_def, Complex.normSq_apply]
    by_cases hi : i ∈ S <;> rcases hζ with rfl | rfl <;>
      simp only [hi, ↓reduceIte, signVal_true, signVal_false, Complex.ofReal_neg,
        Complex.ofReal_one, Bool.toNat_true, Bool.toNat_false, pow_one, pow_zero, mul_one,
        one_mul, neg_one_mul, Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, neg_neg] <;> norm_num
  simp only [hfac, prod_const, card_univ, Fintype.card_fin]

/-- Exact complex-product Fourier bound for affine functions on `k` free bits with offset weight
`W₀`: `‖∑_{w : (wt w + W₀) even} (-1)^(parityOn S w) * I^(wt w + W₀)‖ ≤ (√2) ^ k`. -/
theorem norm_sum_evenWeight_sign_I_pow_le {k : ℕ} (W₀ : ℕ) (S : Finset (Fin k)) :
    ‖∑ w ∈ Finset.univ.filter (fun w : BitString k => (BitString.weight w + W₀) % 2 = 0),
        ((signVal (parityOn S w) : ℝ) : ℂ) * Complex.I ^ (BitString.weight w + W₀)‖ ≤
      (Real.sqrt 2) ^ k := by
  let F (ζ : ℂ) := ∑ w : BitString k, ((signVal (parityOn S w) : ℝ) : ℂ) * ζ ^ BitString.weight w
  have htwo : (2 : ℂ) *
      ∑ w ∈ univ.filter (fun w : BitString k => (BitString.weight w + W₀) % 2 = 0),
        ((signVal (parityOn S w) : ℝ) : ℂ) * Complex.I ^ (BitString.weight w + W₀) =
      Complex.I ^ W₀ * F Complex.I + (-Complex.I) ^ W₀ * F (-Complex.I) := by
    simp only [F, mul_sum, ← sum_add_distrib, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    have hcombine : Complex.I ^ W₀ *
          (((signVal (parityOn S w) : ℝ) : ℂ) * Complex.I ^ BitString.weight w) +
        (-Complex.I) ^ W₀ *
          (((signVal (parityOn S w) : ℝ) : ℂ) * (-Complex.I) ^ BitString.weight w) =
        (1 + (-1 : ℂ) ^ (BitString.weight w + W₀)) *
          (((signVal (parityOn S w) : ℝ) : ℂ) * Complex.I ^ (BitString.weight w + W₀)) := by
      rw [pow_add, pow_add, neg_eq_neg_one_mul Complex.I, mul_pow, mul_pow]
      ring
    rw [hcombine]
    rcases Nat.mod_two_eq_zero_or_one (BitString.weight w + W₀) with h | h
    · simp only [h, ↓reduceIte, (Nat.even_iff.2 h).neg_one_pow]
      ring
    · simp only [h, one_ne_zero, ↓reduceIte, (Nat.odd_iff.2 h).neg_one_pow]
      ring
  have hnorm := congrArg (‖·‖) htwo
  rw [norm_mul, Complex.norm_ofNat] at hnorm
  have hle : ‖Complex.I ^ W₀ * F Complex.I + (-Complex.I) ^ W₀ * F (-Complex.I)‖ ≤
      2 * (Real.sqrt 2) ^ k :=
    (norm_add_le _ _).trans_eq (by
      simp only [norm_mul, norm_pow, Complex.norm_I, norm_neg, one_pow, one_mul, F,
        norm_sum_full_signVal_mul_pow S (Or.inl rfl),
        norm_sum_full_signVal_mul_pow S (Or.inr rfl)]
      ring)
  linarith

/-- Half of the `2 ^ k` bit strings of length `k ≥ 1` have `(weight w + W₀) % 2 = 0`. -/
theorem card_evenOffset {k : ℕ} (hk : 1 ≤ k) (W₀ : ℕ) :
    (Finset.univ.filter fun w : BitString k => (BitString.weight w + W₀) % 2 = 0).card =
      2 ^ (k - 1) := by
  have heq : (univ.filter fun w : BitString k => (BitString.weight w + W₀) % 2 = 0) =
      univ.filter fun w : BitString k => parity k w = decide (W₀ % 2 = 1) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, parity_eq_decide_weight]
    rcases Nat.mod_two_eq_zero_or_one (BitString.weight w) with hw | hw <;>
      rcases Nat.mod_two_eq_zero_or_one W₀ with hW | hW <;>
      simp [Nat.add_mod, hw, hW]
  rw [heq]
  cases decide (W₀ % 2 = 1)
  · exact card_filter_parity_eq_false hk
  · exact card_filter_parity_eq_true hk

end Cslib.Quantum.ParityHalvingAC0.Internal
