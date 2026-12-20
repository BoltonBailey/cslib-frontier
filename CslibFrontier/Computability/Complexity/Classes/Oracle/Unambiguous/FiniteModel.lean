/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.HiddenValues
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Finite oracle models and term expansion

A finite oracle model organizes tests into layers above a set of directly erasable rows.
Tests in layer `ℓ` query only rows and tests in strictly earlier layers. Expanding positive
test queries recursively produces a fixed family of signed terms (independent of the hidden
assignment) whose width is bounded by `w + w^2 + ... + w^(d + 1)`.

## Main results

* `Cslib.Complexity.HiddenValues.Model`: the layered finite oracle model (Definition 4.1).
* `Cslib.Complexity.HiddenValues.Model.enabled_update_disabled`: changing the hidden value
  at a disabled address preserves all enablements and test outputs.
* `Cslib.Complexity.HiddenValues.Model.evalTest_iff_exists_expanded`: exact characterization
  of acceptance on extensions of a base erasure set `T` by expanded terms.
-/

public section

namespace Cslib.Complexity.HiddenValues

open Finset

/-- The geometric width sum `w + w^2 + ... + w^(ℓ + 1)`. -/
@[expose] def widthSum (w : ℕ) : ℕ → ℕ
  | 0 => w
  | ℓ + 1 => w + w * widthSum w ℓ

/-- Layered finite oracle model with rows `R`, internal address-tests `P` in layers
`0, ..., d - 1`, and top-level tests `Top` in layer `d`. Total layers is `d + 1 ≥ 1`. -/
structure Model (R P Top : Type*) (V : R ⊕ P → Type*) (d w : ℕ) where
  /-- Layer index of each internal address-test. -/
  layer : P → Fin d
  /-- Disjunction of terms defining each test. -/
  terms : P ⊕ Top → Finset (Term V)
  /-- Every term has width at most `w`. -/
  width_le : ∀ g, ∀ τ ∈ terms g, #τ.pos + #τ.neg ≤ w
  /-- Internal tests only query rows and tests in strictly earlier layers. -/
  layered : ∀ p : P, ∀ τ ∈ terms (.inl p), ∀ a ∈ τ.addresses,
    match a with
    | .inl _ => True
    | .inr q => (layer q).val < (layer p).val

namespace Model

variable {R P Top : Type*} {V : R ⊕ P → Type*} {d w : ℕ} (M : Model R P Top V d w)

/-- Layer index of any test: internal tests have layer `< d`, top-level tests have layer `d`. -/
@[expose] def testLayer : P ⊕ Top → ℕ
  | .inl p => (M.layer p).val
  | .inr _ => d

/-- An address lies strictly below layer `ℓ` if it is a row or an internal test of layer `< ℓ`. -/
@[expose] def addrBelow (ℓ : ℕ) : R ⊕ P → Prop
  | .inl _ => True
  | .inr q => (M.layer q).val < ℓ

private theorem layered_test (g : P ⊕ Top) {τ : Term V} (hτ : τ ∈ M.terms g) {a : R ⊕ P}
    (ha : a ∈ τ.addresses) : M.addrBelow (M.testLayer g) a := by
  cases g with
  | inl p => exact M.layered p τ hτ a ha
  | inr _ =>
    cases a with
    | inl _ => trivial
    | inr q => exact (M.layer q).isLt

open Classical in
/-- Auxiliary layered evaluation of address enablement through depth `ℓ`. -/
private noncomputable def enabledAux (X : ∀ a, V a) (D : Finset R) : ℕ → R ⊕ P → Bool
  | 0, .inl r => decide (r ∉ D)
  | 0, .inr _ => false
  | _ + 1, .inl r => decide (r ∉ D)
  | ℓ + 1, .inr p => decide (∃ τ ∈ M.terms (.inl p), τ.Holds X (enabledAux X D ℓ))

private theorem enabledAux_eq_of_lt (X : ∀ a, V a) (D : Finset R) :
    ∀ ℓ₁ ℓ₂, ∀ a, M.addrBelow ℓ₁ a → ℓ₁ ≤ ℓ₂ →
      M.enabledAux X D ℓ₁ a = M.enabledAux X D ℓ₂ a := by
  classical
  intro ℓ₁
  induction ℓ₁ with
  | zero =>
    rintro ℓ₂ (r | q) ha _
    · cases ℓ₂ <;> rfl
    · exact (Nat.not_lt_zero _ ha).elim
  | succ k ih =>
    rintro ℓ₂ (r | p) ha hle
    · cases ℓ₂ <;> rfl
    · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ₂ ≠ 0)
      change decide (∃ τ ∈ M.terms (.inl p), τ.Holds X (M.enabledAux X D k)) =
        decide (∃ τ ∈ M.terms (.inl p), τ.Holds X (M.enabledAux X D k'))
      congr 1
      refine propext (exists_congr fun τ => and_congr_right fun hτ => ?_)
      have hagree : ∀ b ∈ τ.addresses, M.enabledAux X D k b = M.enabledAux X D k' b := fun b hb =>
        ih k' b (by
          have := M.layered p τ hτ b hb
          cases b with
          | inl _ => trivial
          | inr q => exact Nat.lt_of_lt_of_le this (Nat.lt_succ_iff.mp ha))
          (Nat.le_of_succ_le_succ hle)
      exact ⟨fun h => h.of_agree fun b hb => (hagree b hb).symm, fun h => h.of_agree hagree⟩

/-- Address enablement in the finite oracle `A_{X, D}`. -/
noncomputable def enabled (X : ∀ a, V a) (D : Finset R) : R ⊕ P → Bool :=
  M.enabledAux X D d

open Classical in
/-- Test evaluation `φ_g(A_{X, D})`. -/
noncomputable def evalTest (X : ∀ a, V a) (D : Finset R) (g : P ⊕ Top) : Bool :=
  decide (∃ τ ∈ M.terms g, τ.Holds X (M.enabled X D))

open Classical in
@[simp] theorem enabled_inl (X : ∀ a, V a) (D : Finset R) (r : R) :
    M.enabled X D (.inl r) = decide (r ∉ D) := by
  cases d <;> rfl

theorem enabled_inr (X : ∀ a, V a) (D : Finset R) (p : P) :
    M.enabled X D (.inr p) = M.evalTest X D (.inl p) := by
  classical
  have hlt : (M.layer p).val < d := (M.layer p).isLt
  have heq := M.enabledAux_eq_of_lt X D ((M.layer p).val + 1) d (.inr p)
    (Nat.lt_succ_self _) hlt
  rw [enabled, ← heq]
  change decide (∃ τ ∈ M.terms (.inl p), τ.Holds X (M.enabledAux X D (M.layer p).val)) =
    decide (∃ τ ∈ M.terms (.inl p), τ.Holds X (M.enabledAux X D d))
  congr 1
  refine propext (exists_congr fun τ => and_congr_right fun hτ => ?_)
  have hagree : ∀ b ∈ τ.addresses,
      M.enabledAux X D (M.layer p).val b = M.enabledAux X D d b := fun b hb =>
    M.enabledAux_eq_of_lt X D (M.layer p).val d b (M.layered p τ hτ b hb) hlt.le
  exact ⟨fun h => h.of_agree fun b hb => (hagree b hb).symm,
    fun h => h.of_agree hagree⟩

theorem evalTest_eq_true_iff (X : ∀ a, V a) (D : Finset R) (g : P ⊕ Top) :
    M.evalTest X D g = true ↔ ∃ τ ∈ M.terms g, τ.Holds X (M.enabled X D) := by
  classical
  simp [evalTest]

/-- Changing the value at a disabled address preserves whether any term holds. -/
theorem term_holds_update_disabled [DecidableEq (R ⊕ P)] (τ : Term V) (X : ∀ a, V a)
    (e : R ⊕ P → Bool) (a : R ⊕ P) (v : V a) (ha : e a = false) :
    τ.Holds (Function.update X a v) e ↔ τ.Holds X e := by
  have hagree (p : Σ i, V i) :
      (e p.1 = true ∧ Function.update X a v p.1 = p.2) ↔
      (e p.1 = true ∧ X p.1 = p.2) := by
    by_cases h : p.1 = a
    · simp [h, ha]
    · rw [Function.update_of_ne h]
  simp only [Term.Holds, hagree]

/-- Changing the value at a disabled address preserves all enablements. -/
theorem enabled_update_disabled [DecidableEq (R ⊕ P)] (X : ∀ a, V a) (D : Finset R)
    (a : R ⊕ P) (v : V a) (ha : M.enabled X D a = false) :
    M.enabled (Function.update X a v) D = M.enabled X D := by
  classical
  suffices h : ∀ ℓ, ∀ b, M.addrBelow ℓ b →
      M.enabled (Function.update X a v) D b = M.enabled X D b from
    funext fun
      | .inl _ => by simp
      | .inr p => h d (.inr p) (M.layer p).isLt
  intro ℓ
  induction ℓ with
  | zero =>
    rintro (_ | q) hb
    · simp
    · exact (Nat.not_lt_zero _ hb).elim
  | succ k ih =>
    rintro (_ | p) hb
    · simp
    · rw [M.enabled_inr, M.enabled_inr, evalTest, evalTest]
      congr 1
      refine propext (exists_congr fun τ => and_congr_right fun hτ => ?_)
      have hagree : ∀ c ∈ τ.addresses,
          M.enabled (Function.update X a v) D c = M.enabled X D c := fun c hc =>
        ih c (by
          have := M.layered p τ hτ c hc
          cases c with
          | inl _ => trivial
          | inr q => exact Nat.lt_of_lt_of_le this (Nat.lt_succ_iff.mp hb))
      exact ⟨fun h => (term_holds_update_disabled τ X (M.enabled X D) a v ha).mp
          (h.of_agree fun c hc => (hagree c hc).symm),
        fun h => ((term_holds_update_disabled τ X (M.enabled X D) a v ha).mpr h).of_agree hagree⟩

/-- Changing the value at a disabled address preserves every test output. -/
theorem evalTest_update_disabled [DecidableEq (R ⊕ P)] (X : ∀ a, V a) (D : Finset R)
    (a : R ⊕ P) (v : V a) (ha : M.enabled X D a = false) (g : P ⊕ Top) :
    M.evalTest (Function.update X a v) D g = M.evalTest X D g := by
  classical
  simp only [evalTest, M.enabled_update_disabled X D a v ha,
    term_holds_update_disabled _ X _ a v ha]

private theorem exists_expanded_aux (T D : Finset R) (hTD : T ⊆ D) (X : ∀ a, V a) :
    ∀ ℓ, ∀ g : P ⊕ Top, M.testLayer g ≤ ℓ → M.evalTest X D g = true →
      ∃ τ : Term V,
        #τ.pos + #τ.neg ≤ widthSum w ℓ ∧ Disjoint τ.pos τ.neg ∧
        (∀ a ∈ τ.addresses, M.addrBelow (M.testLayer g) a) ∧
        τ.Holds X (M.enabled X D) ∧
        (∀ Z D', T ⊆ D' → τ.Holds Z (M.enabled Z D') → M.evalTest Z D' g = true) ∧
        (∀ Z, τ.Active Z → τ.hits Z = ∅ → M.evalTest Z T g = true) := by
  classical
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro g hg hacc
    obtain ⟨τ₀, hτ₀, hh₀⟩ := (M.evalTest_eq_true_iff X D g).mp hacc
    let prevW : ℕ := match ℓ with | 0 => 0 | k + 1 => widthSum w k
    have hjust : ∀ p ∈ τ₀.pos, ∃ σ : Term V,
        #σ.pos + #σ.neg ≤ prevW ∧
        (∀ a ∈ σ.addresses, M.addrBelow (M.testLayer g) a) ∧
        σ.Holds X (M.enabled X D) ∧
        (∀ Z, σ.Active Z → σ.hits Z = ∅ → M.enabled Z T p.1 = true) := by
      intro p hp
      cases ha : p.1 with
      | inl r =>
        refine ⟨⟨∅, ∅⟩, by simp, by simp [Term.addresses], by simp [Term.Holds], fun Z _ _ => ?_⟩
        have hrD : r ∉ D := by simpa [ha] using (hh₀.1 p hp).1
        exact (M.enabled_inl Z T r).trans (decide_eq_true fun h => hrD (hTD h))
      | inr q =>
        have hqlayer : (M.layer q).val < M.testLayer g := by
          simpa [ha, addrBelow] using M.layered_test g hτ₀ (Term.mem_addresses_of_mem_pos hp)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ ≠ 0)
        have hqacc : M.evalTest X D (.inl q) = true := by
          simpa [ha, M.enabled_inr] using (hh₀.1 p hp).1
        obtain ⟨σ, hwσ, _, hadσ, hhσ, _, hTσ⟩ :=
          ih k (Nat.lt_succ_self k) (.inl q) (Nat.lt_succ_iff.mp (hqlayer.trans_le hg)) hqacc
        refine ⟨σ, hwσ, fun a ha' => ?_, hhσ, fun Z hactZ hhitsZ =>
          (M.enabled_inr Z T q).trans (hTσ Z hactZ hhitsZ)⟩
        cases a with
        | inl _ => trivial
        | inr q' => exact Nat.lt_trans (hadσ (.inr q') ha') hqlayer
    choose σ hσw hσaddr hσholds hσT using fun p : τ₀.pos => hjust p.val p.property
    let τ : Term V := ⟨τ₀.pos ∪ τ₀.pos.attach.biUnion fun p => (σ p).pos,
      τ₀.neg ∪ τ₀.pos.attach.biUnion fun p => (σ p).neg⟩
    have hwidth : #τ.pos + #τ.neg ≤ widthSum w ℓ := by
      have h1 : #τ.pos ≤ #τ₀.pos + ∑ p ∈ τ₀.pos.attach, #(σ p).pos :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
      have h2 : #τ.neg ≤ #τ₀.neg + ∑ p ∈ τ₀.pos.attach, #(σ p).neg :=
        (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
      have hsum : (∑ p ∈ τ₀.pos.attach, #(σ p).pos) + (∑ p ∈ τ₀.pos.attach, #(σ p).neg) ≤
          #τ₀.pos * prevW := by
        rw [← sum_add_distrib]
        simpa only [card_attach, smul_eq_mul] using
          sum_le_card_nsmul τ₀.pos.attach _ prevW fun p _ => hσw p
      have hτ₀w := M.width_le g τ₀ hτ₀
      have hmul : #τ₀.pos * prevW ≤ w * prevW := Nat.mul_le_mul_right _ (by omega)
      cases ℓ <;> simp only [widthSum, prevW, mul_zero] at hsum hmul ⊢ <;> omega
    have hholds : τ.Holds X (M.enabled X D) :=
      ⟨fun p hp => (mem_union.mp hp).elim (hh₀.1 p) fun hpb => by
        obtain ⟨q, _, hqp⟩ := mem_biUnion.mp hpb; exact (hσholds q).1 p hqp,
       fun p hp => (mem_union.mp hp).elim (hh₀.2 p) fun hpb => by
        obtain ⟨q, _, hqp⟩ := mem_biUnion.mp hpb; exact (hσholds q).2 p hqp⟩
    have haddr : ∀ a ∈ τ.addresses, M.addrBelow (M.testLayer g) a := by
      intro a ha
      rcases Term.mem_addresses.mp ha with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact (mem_union.mp hp).elim
          (fun hp₀ => M.layered_test g hτ₀ (Term.mem_addresses_of_mem_pos hp₀)) fun hpb => by
            obtain ⟨q, _, hqp⟩ := mem_biUnion.mp hpb
            exact hσaddr q p.1 (Term.mem_addresses_of_mem_pos hqp)
      · exact (mem_union.mp hp).elim
          (fun hp₀ => M.layered_test g hτ₀ (Term.mem_addresses_of_mem_neg hp₀)) fun hpb => by
            obtain ⟨q, _, hqp⟩ := mem_biUnion.mp hpb
            exact hσaddr q p.1 (Term.mem_addresses_of_mem_neg hqp)
    refine ⟨τ, hwidth, disjoint_left.mpr fun p hp hn => hholds.2 p hn (hholds.1 p hp),
      haddr, hholds, fun Z D' _ hZ => (M.evalTest_eq_true_iff Z D' g).mpr
        ⟨τ₀, hτ₀, fun p hp => hZ.1 p (mem_union_left _ hp),
          fun p hp => hZ.2 p (mem_union_left _ hp)⟩, fun Z hactZ hhitsZ => ?_⟩
    refine (M.evalTest_eq_true_iff Z T g).mpr ⟨τ₀, hτ₀, fun p hp => ?_, ?_⟩
    · let q : τ₀.pos := ⟨p, hp⟩
      refine ⟨hσT q Z (fun r hr => hactZ r (mem_union_right _ (mem_biUnion.mpr
        ⟨q, mem_attach _ q, hr⟩))) (eq_empty_iff_forall_notMem.mpr fun a ha => ?_),
        hactZ p (mem_union_left _ hp)⟩
      exact notMem_empty a (hhitsZ ▸ Term.mem_hits.mpr
        (mem_union_right _ (mem_biUnion.mpr ⟨q, mem_attach _ q, Term.mem_hits.mp ha⟩)))
    · rintro ⟨a, y⟩ hp ⟨_, hZ⟩
      change Z a = y at hZ
      subst y
      exact notMem_empty a (hhitsZ ▸ Term.mem_hits.mpr (mem_union_left _ hp))

section Expansion

variable [Fintype R] [Fintype P] [∀ a, Fintype (V a)]

private noncomputable instance instFintypeTerm : Fintype (Term V) :=
  Fintype.ofInjective (fun t : Term V => (t.pos, t.neg))
    (by rintro ⟨_, _⟩ ⟨_, _⟩ h; simpa using h)

open Classical in
/-- The fixed family of expanded terms of width at most `m` for test `g` at base `T`.
It depends only on `M`, `m`, `g`, `T` (not on `X`), and every term uses only addresses
strictly below the layer of `g`. -/
noncomputable def expanded (m : ℕ) (g : P ⊕ Top) (T : Finset R) : Finset (Term V) :=
  univ.filter fun τ : Term V =>
    #τ.pos + #τ.neg ≤ m ∧ Disjoint τ.pos τ.neg ∧
    (∀ a ∈ τ.addresses, M.addrBelow (M.testLayer g) a) ∧
    (∀ X D, T ⊆ D → τ.Holds X (M.enabled X D) → M.evalTest X D g = true) ∧
    (∀ X, τ.Active X → τ.hits X = ∅ → M.evalTest X T g = true)

theorem width_le_of_mem_expanded {m : ℕ} {g : P ⊕ Top} {T : Finset R} {τ : Term V}
    (hτ : τ ∈ M.expanded m g T) : #τ.pos + #τ.neg ≤ m := by
  classical
  exact (mem_filter.mp hτ).2.1

theorem disjoint_of_mem_expanded {m : ℕ} {g : P ⊕ Top} {T : Finset R} {τ : Term V}
    (hτ : τ ∈ M.expanded m g T) : Disjoint τ.pos τ.neg := by
  classical
  exact (mem_filter.mp hτ).2.2.1

theorem addrBelow_of_mem_expanded {m : ℕ} {g : P ⊕ Top} {T : Finset R} {τ : Term V}
    (hτ : τ ∈ M.expanded m g T) {a : R ⊕ P} (ha : a ∈ τ.addresses) :
    M.addrBelow (M.testLayer g) a := by
  classical
  exact (mem_filter.mp hτ).2.2.2.1 a ha

theorem evalTest_of_mem_expanded {m : ℕ} {g : P ⊕ Top} {T D : Finset R} {X : ∀ a, V a}
    {τ : Term V} (hτ : τ ∈ M.expanded m g T) (hTD : T ⊆ D) (hh : τ.Holds X (M.enabled X D)) :
    M.evalTest X D g = true := by
  classical
  exact (mem_filter.mp hτ).2.2.2.2.1 X D hTD hh

theorem hits_nonempty_of_evalTest_false {m : ℕ} {g : P ⊕ Top} {T : Finset R} {X : ∀ a, V a}
    (hrej : M.evalTest X T g = false) {τ : Term V} (hτ : τ ∈ M.expanded m g T)
    (hact : τ.Active X) : (τ.hits X).Nonempty := by
  classical
  by_contra hemp
  exact Bool.false_ne_true (hrej.symm.trans
    ((mem_filter.mp hτ).2.2.2.2.2 X hact (not_nonempty_iff_eq_empty.mp hemp)))

/-- Acceptance on any extension `D ⊇ T` is equivalent to some expanded term holding. -/
theorem evalTest_iff_exists_expanded {m : ℕ} (hm : widthSum w d ≤ m)
    {g : P ⊕ Top} {T D : Finset R} (hTD : T ⊆ D) (X : ∀ a, V a) :
    M.evalTest X D g = true ↔ ∃ τ ∈ M.expanded m g T, τ.Holds X (M.enabled X D) := by
  classical
  refine ⟨fun hacc => ?_, fun ⟨_, hτ, hholds⟩ => M.evalTest_of_mem_expanded hτ hTD hholds⟩
  obtain ⟨τ, hw, hdisj, haddr, hholds, hD, hT⟩ := M.exists_expanded_aux T D hTD X d g
    (match g with | .inl p => (M.layer p).isLt.le | .inr _ => le_rfl) hacc
  exact ⟨τ, mem_filter.mpr ⟨mem_univ _, hw.trans hm, hdisj, haddr, hD, hT⟩, hholds⟩

end Expansion

end Model

end Cslib.Complexity.HiddenValues
