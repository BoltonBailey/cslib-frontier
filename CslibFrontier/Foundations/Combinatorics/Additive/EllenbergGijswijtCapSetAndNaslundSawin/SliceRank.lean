/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Tao's all-field, all-arity diagonal slice-rank theorem

Pure-algebraic, zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of coordinate slices, order-`k` slice rank, structural closure laws, Tao's
support-maximizing orthogonal vector lemma, Tao's all-field, all-arity diagonal slice-rank
characterization ([Tao2016SliceRank]), and the shared covered-sum slice-grouping theorem used by
polynomial-method applications.

## Main definitions

* `Cslib.Combinatorics.SliceRankMethod.IsCoordSlice`,
  `Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe`: single coordinate slices and order-`k`
  slice-rank upper bounds over a commutative semiring.

## Main results

* `Cslib.Combinatorics.SliceRankMethod.hasOrderSliceRankLe_zero`,
  `Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.mono`,
  `Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.add`,
  `Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.pullback`: structural closure laws for
  `HasOrderSliceRankLe`.
* `Cslib.Combinatorics.SliceRankMethod.exists_ortho_card_support_ge`,
  `Cslib.Combinatorics.SliceRankMethod.hasOrderSliceRankLe_diagonal_iff`: all-field large-support
  kernel vector lemma and Tao's all-field, all-arity (`2 ≤ k`) diagonal slice-rank `iff`.
* `Cslib.Combinatorics.SliceRankMethod.hasOrderSliceRankLe_of_covered_sum`: shared polynomial-method
  slice-grouping bound for covered sums of pure product tensors.

## References

* T. Tao, *A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt capset bound*, blog note
  (2016) [Tao2016SliceRank].
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SliceRankMethod

open Finset
open scoped BigOperators

universe u v

/-- A function `S : (Fin k → A) → F` is a single coordinate slice along `c : Fin k` if it factors
as `u (x c) * v (x|_{≠ c})`. -/
@[expose] def IsCoordSlice (F : Type*) [CommSemiring F] {A : Type u} {k : ℕ} (c : Fin k)
    (S : (Fin k → A) → F) : Prop :=
  ∃ (u : A → F) (v : ({i : Fin k // i ≠ c} → A) → F),
    ∀ x : Fin k → A, S x = u (x c) * v (fun i => x i.val)

/-- Order-`k` slice-rank upper bound: `T` is a sum of `r` single-coordinate slices. -/
@[expose] def HasOrderSliceRankLe (F : Type*) [CommSemiring F] {A : Type u} (k : ℕ)
    (T : (Fin k → A) → F) (r : ℕ) : Prop :=
  ∃ (c : Fin r → Fin k) (S : Fin r → (Fin k → A) → F),
    (∀ t : Fin r, IsCoordSlice F (c t) (S t)) ∧ ∀ x : Fin k → A, T x = ∑ t : Fin r, S t x

/-- The zero `k`-tensor has slice rank `0`. -/
theorem hasOrderSliceRankLe_zero (F : Type*) [CommSemiring F] {A : Type u} (k : ℕ) :
    HasOrderSliceRankLe F k (0 : (Fin k → A) → F) 0 :=
  ⟨Fin.elim0, Fin.elim0, fun t => Fin.elim0 t, fun _ => by
    simp only [univ_eq_empty, sum_empty, Pi.zero_apply]⟩

/-- Monotonicity of `HasOrderSliceRankLe` in the rank bound `r ≤ r'` when `1 ≤ k`. -/
theorem HasOrderSliceRankLe.mono {F : Type*} [CommSemiring F] {A : Type u} {k r r' : ℕ}
    (hk : 1 ≤ k) {T : (Fin k → A) → F} (h : HasOrderSliceRankLe F k T r) (hrr : r ≤ r') :
    HasOrderSliceRankLe F k T r' := by
  rcases h with ⟨c, S, hS, hT⟩
  refine ⟨fun t => if ht : t.val < r then c ⟨t.val, ht⟩ else ⟨0, hk⟩,
    fun t x => if ht : t.val < r then S ⟨t.val, ht⟩ x else 0, fun t => ?_, fun x => ?_⟩
  · dsimp only
    split_ifs with ht
    · exact hS ⟨t.val, ht⟩
    · exact ⟨0, 0, fun _ => by simp only [Pi.zero_apply, zero_mul]⟩
  · rw [hT x, ← sum_filter_add_sum_filter_not (univ : Finset (Fin r')) (fun t => t.val < r),
      sum_eq_zero (fun t ht => dite_eq_right (mem_filter.mp ht).2), add_zero]
    refine sum_bij (fun (t : Fin r) _ => Fin.castLE hrr t)
      (fun t _ => mem_filter.mpr ⟨mem_univ _, t.isLt⟩)
      (fun _ _ _ _ hEq => Fin.castLE_injective hrr hEq)
      (fun t ht => ⟨⟨t.val, (mem_filter.mp ht).2⟩, mem_univ _, Fin.ext rfl⟩)
      (fun t _ => by simp only [Fin.val_castLE, dite_eq_left t.isLt, Fin.eta])

/-- Subadditivity of `HasOrderSliceRankLe` under pointwise addition of tensors. -/
theorem HasOrderSliceRankLe.add {F : Type*} [CommSemiring F] {A : Type u} {k r₁ r₂ : ℕ}
    {T₁ T₂ : (Fin k → A) → F} (h₁ : HasOrderSliceRankLe F k T₁ r₁)
    (h₂ : HasOrderSliceRankLe F k T₂ r₂) :
    HasOrderSliceRankLe F k (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨c₁, S₁, hS₁, hT₁⟩
  rcases h₂ with ⟨c₂, S₂, hS₂, hT₂⟩
  let e := finSumFinEquiv (m := r₁) (n := r₂)
  refine ⟨fun t => Sum.elim c₁ c₂ (e.symm t),
    fun t x => Sum.elim (fun i => S₁ i x) (fun j => S₂ j x) (e.symm t),
    fun t => ?_, fun x => ?_⟩
  · dsimp only
    rcases h : e.symm t with i | j
    · exact hS₁ i
    · exact hS₂ j
  · simp only [Pi.add_apply, hT₁ x, hT₂ x]
    let g : Fin r₁ ⊕ Fin r₂ → F := Sum.elim (fun i => S₁ i x) (fun j => S₂ j x)
    change (∑ i : Fin r₁, g (Sum.inl i)) + ∑ j : Fin r₂, g (Sum.inr j) =
      ∑ t : Fin (r₁ + r₂), g (e.symm t)
    rw [← Fintype.sum_sum_type g]
    exact (Fintype.sum_equiv e.symm _ g fun _ => rfl).symm

/-- Coordinatewise pullback preserves `HasOrderSliceRankLe`. -/
theorem HasOrderSliceRankLe.pullback {F : Type*} [CommSemiring F] {A : Type u} {B : Type v}
    {k r : ℕ} {T : (Fin k → A) → F} (h : HasOrderSliceRankLe F k T r) (φ : Fin k → B → A) :
    HasOrderSliceRankLe F k (fun y => T (fun i => φ i (y i))) r := by
  rcases h with ⟨c, S, hS, hT⟩
  refine ⟨c, fun t y => S t (fun i => φ i (y i)), fun t => ?_, fun y => hT (fun i => φ i (y i))⟩
  rcases hS t with ⟨u, v, huv⟩
  exact ⟨fun b => u (φ (c t) b), fun z => v (fun i => φ i.val (z i)), fun y => huv _⟩

/-- Bilinear pairing map `h ↦ (t ↦ ∑ a, u t a * h a)` shared by the kernel-support and
rank-2 diagonal bounds. -/
private def pairingMap (F : Type*) [Field F] {A : Type u} [Fintype A] {r : ℕ}
    (u : Fin r → A → F) : (A → F) →ₗ[F] (Fin r → F) where
  toFun h t := ∑ a : A, u t a * h a
  map_add' h₁ h₂ := funext fun t => by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c h := funext fun t => by sum_ring [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

private theorem pairingMap_apply (F : Type*) [Field F] {A : Type u} [Fintype A] {r : ℕ}
    (u : Fin r → A → F) (h : A → F) (t : Fin r) :
    pairingMap F u h t = ∑ a : A, u t a * h a :=
  rfl

/-- **All-field large-support orthogonal vector lemma** (valid over every `[Field F]`, including
`ZMod 2` and infinite fields): for any `r₀` functions `u : Fin r₀ → A → F` on a finite type `A`,
there exists `h : A → F` orthogonal to every `u t` whose support has cardinality at least
`Fintype.card A - r₀`. -/
theorem exists_ortho_card_support_ge (F : Type*) [Field F] [DecidableEq F] {A : Type u}
    [Fintype A] {r₀ : ℕ} (u : Fin r₀ → A → F) :
    ∃ h : A → F, (∀ t : Fin r₀, ∑ a : A, u t a * h a = 0) ∧
      Fintype.card A - r₀ ≤ #(univ.filter fun a : A => h a ≠ 0) := by
  classical
  let φ := pairingMap F u
  let W := LinearMap.ker φ
  have hW_dim : Fintype.card A - r₀ ≤ Module.finrank F W := by
    dsimp only [W]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_pi F] at hrn
    have hran : Module.finrank F (LinearMap.range φ) ≤ r₀ :=
      (Submodule.finrank_le _).trans (by simp only [Module.finrank_pi, Fintype.card_fin, le_rfl])
    omega
  have hgrow : ∀ m ≤ Module.finrank F W,
      ∃ h ∈ W, m ≤ #(univ.filter fun a : A => h a ≠ 0) := by
    intro m hm
    induction m with
    | zero => exact ⟨0, W.zero_mem, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨h, hhW, hhm⟩ := ih (Nat.le_of_succ_le hm)
      set supp := univ.filter fun a : A => h a ≠ 0
      by_cases hlt : m + 1 ≤ #supp
      · exact ⟨h, hhW, hlt⟩
      · let ψ : W →ₗ[F] ({a : A // a ∈ supp} → F) :=
          { toFun := fun w i => w.val i.val
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hnot_inj : ¬ Function.Injective ψ := fun hinj => by
          have hle := LinearMap.finrank_le_finrank_of_injective hinj
          rw [Module.finrank_pi F, Fintype.card_coe] at hle
          omega
        rw [injective_iff_map_eq_zero] at hnot_inj
        push Not at hnot_inj
        obtain ⟨g, hg0, hg_ne⟩ := hnot_inj
        obtain ⟨a₀, ha₀_ne⟩ : ∃ a₀ : A, g.val a₀ ≠ 0 :=
          Function.ne_iff.mp fun hv => hg_ne (Subtype.ext hv)
        have ha₀_not : a₀ ∉ supp := fun ha₀_in => ha₀_ne (congr_fun hg0 ⟨a₀, ha₀_in⟩)
        have hha₀ : h a₀ = 0 := by_contra fun hh_ne => ha₀_not (mem_filter.mpr ⟨mem_univ _, hh_ne⟩)
        refine ⟨h + g.val, W.add_mem hhW g.property, ?_⟩
        have hsub : insert a₀ supp ⊆ univ.filter (fun a : A => (h + g.val) a ≠ 0) := by
          intro a ha
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rcases mem_insert.mp ha with rfl | ha_in
          · simpa only [Pi.add_apply, hha₀, zero_add] using ha₀_ne
          · have hg_a : g.val a = 0 := congr_fun hg0 ⟨a, ha_in⟩
            simpa only [Pi.add_apply, hg_a, add_zero] using (mem_filter.mp ha_in).2
        finset_card [hsub, ha₀_not]
  obtain ⟨h, hhW, hh_card⟩ := hgrow (Module.finrank F W) le_rfl
  exact ⟨h, fun t => congr_fun (LinearMap.mem_ker.mp hhW) t, hW_dim.trans hh_card⟩

private theorem card_le_of_hasOrderSliceRankLe_diagonal_two (F : Type*) [Field F]
    {A : Type u} [Fintype A] {T : (Fin 2 → A) → F}
    (hdiag : ∀ x : Fin 2 → A, T x ≠ 0 ↔ ∀ i j : Fin 2, x i = x j) {r : ℕ}
    (hr : HasOrderSliceRankLe F 2 T r) : Fintype.card A ≤ r := by
  classical
  rcases hr with ⟨c, S, hS, hT⟩
  choose u₀ v₀ huv₀ using hS
  have hfact : ∀ t : Fin r, ∃ p q : A → F, ∀ a b : A, S t ![a, b] = p a * q b := by
    intro t
    by_cases hc : c t = 0
    · refine ⟨u₀ t, fun b => v₀ t (fun _ => b), fun a b => ?_⟩
      have hhead : (![a, b] : Fin 2 → A) (c t) = a := by
        rw [hc]
        rfl
      rw [huv₀ t ![a, b], hhead]
      congr 2
      ext ⟨i, hi⟩
      fin_cases i
      · exact absurd hc.symm hi
      · rfl
    · have hc1 : c t = 1 := Fin.eq_one_of_ne_zero (c t) hc
      refine ⟨fun a => v₀ t (fun _ => a), u₀ t, fun a b => ?_⟩
      have hhead : (![a, b] : Fin 2 → A) (c t) = b := by
        rw [hc1]
        rfl
      rw [huv₀ t ![a, b], hhead, mul_comm]
      congr 2
      ext ⟨i, hi⟩
      fin_cases i
      · rfl
      · exact absurd hc1.symm hi
  choose p q hpq using hfact
  have hinj : Function.Injective (pairingMap F q) := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    funext a
    have hsum1 : ∑ b : A, T ![a, b] * h b = T ![a, a] * h a := by
      refine Fintype.sum_eq_single a fun b hba => ?_
      have hzero : T ![a, b] = 0 := by_contra fun hne => hba ((hdiag ![a, b]).mp hne 0 1).symm
      rw [hzero, zero_mul]
    have hsum2 : ∑ b : A, T ![a, b] * h b = 0 := by
      calc ∑ b : A, T ![a, b] * h b
          = ∑ b : A, (∑ t : Fin r, p t a * q t b) * h b :=
              sum_congr rfl fun b _ => by simp only [hT ![a, b], hpq]
        _ = ∑ t : Fin r, p t a * pairingMap F q h t := by sum_ring [pairingMap_apply]
        _ = 0 := sum_eq_zero fun t _ => by rw [congr_fun hh t, Pi.zero_apply, mul_zero]
    have haa_ne : T ![a, a] ≠ 0 :=
      (hdiag ![a, a]).mpr fun i j => by fin_cases i <;> fin_cases j <;> rfl
    exact (mul_eq_zero.mp (hsum1.symm.trans hsum2)).resolve_left haa_ne
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hinj

private theorem contract_sliceRank_succ (F : Type*) [Field F] {m r : ℕ}
    {A : Type u} [Fintype A] {T : (Fin (m + 3) → A) → F}
    {c : Fin r → Fin (m + 3)} {S : Fin r → (Fin (m + 3) → A) → F}
    {u₀ : Fin r → A → F} {v₀ : ∀ t : Fin r, ({i : Fin (m + 3) // i ≠ c t} → A) → F}
    (huv₀ : ∀ t x, S t x = u₀ t (x (c t)) * v₀ t fun i => x i.val)
    (hT : ∀ x, T x = ∑ t : Fin r, S t x)
    {h : A → F} (hortho : ∀ t : Fin r, c t = 0 → ∑ a : A, u₀ t a * h a = 0)
    (B : Finset A) :
    HasOrderSliceRankLe F (m + 2)
      (fun y : Fin (m + 2) → B => ∑ a : A, h a * T (Fin.cons a (fun j => (y j).val)))
      #(univ.filter fun t : Fin r => c t ≠ 0) := by
  let I₁ : Finset (Fin r) := univ.filter fun t => c t ≠ 0
  let e₁ : Fin #I₁ ≃ I₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₁)).symm
  let c' : Fin #I₁ → Fin (m + 2) := fun s =>
    (c (e₁ s).val).pred (mem_filter.mp (e₁ s).property).2
  have hc'_succ : ∀ s, (c' s).succ = c (e₁ s).val := fun s =>
    Fin.succ_pred _ (mem_filter.mp (e₁ s).property).2
  let liftTail (s : Fin #I₁) (a : A) (z : {j : Fin (m + 2) // j ≠ c' s} → B)
      (i : {i : Fin (m + 3) // i ≠ c (e₁ s).val}) : A :=
    if hi0 : i.val = 0 then a
    else (z ⟨i.val.pred hi0, fun hj => i.property
      ((Fin.succ_pred _ hi0).symm.trans ((congr_arg Fin.succ hj).trans (hc'_succ s)))⟩).val
  refine ⟨c', fun s y =>
      u₀ (e₁ s).val (y (c' s)).val * ∑ a : A, h a * v₀ (e₁ s).val (liftTail s a (fun j => y j.val)),
    fun s => ⟨fun b => u₀ (e₁ s).val b.val,
      fun z => ∑ a : A, h a * v₀ (e₁ s).val (liftTail s a z), fun _ => rfl⟩, fun y => ?_⟩
  have hexp : ∑ a : A, h a * T (Fin.cons a (fun j => (y j).val)) =
      ∑ t : Fin r, ∑ a : A, h a * S t (Fin.cons a (fun j => (y j).val)) := by sum_ring [hT]
  dsimp only
  rw [hexp, ← sum_filter_add_sum_filter_not (univ : Finset (Fin r)) (fun t => c t = 0)]
  have hI₀_zero : ∑ t ∈ univ.filter (fun t : Fin r => c t = 0),
      ∑ a : A, h a * S t (Fin.cons a (fun j => (y j).val)) = 0 := by
    refine sum_eq_zero fun t ht => ?_
    have hct0 : c t = 0 := (mem_filter.mp ht).2
    let w : {i : Fin (m + 3) // i ≠ c t} → A := fun i => (y (i.val.pred (hct0 ▸ i.property))).val
    have hSt (a : A) : S t (Fin.cons a (fun j => (y j).val)) = u₀ t a * v₀ t w := by
      have hhead : (Fin.cons a (fun j => (y j).val) : Fin (m + 3) → A) (c t) = a := by
        rw [hct0, Fin.cons_zero]
      rw [huv₀ t, hhead]
      congr 2
      ext ⟨p, hp⟩
      dsimp only [w]
      have hp0 : p ≠ 0 := hct0 ▸ hp
      conv_lhs => rw [← Fin.succ_pred p hp0, Fin.cons_succ]
    calc ∑ a : A, h a * S t (Fin.cons a (fun j => (y j).val))
        = (∑ a : A, u₀ t a * h a) * v₀ t w := by sum_ring [hSt]
      _ = 0 := by rw [hortho t hct0, zero_mul]
  rw [hI₀_zero, zero_add]
  symm
  rw [← sum_attach I₁]
  refine Fintype.sum_equiv e₁ _ _ fun s => ?_
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hhead : (Fin.cons a (fun j => (y j).val) : Fin (m + 3) → A) (c (e₁ s).val) =
      (y (c' s)).val := by rw [← hc'_succ s, Fin.cons_succ]
  rw [huv₀ (e₁ s).val, hhead]
  have hv_eq : (fun i : {i : Fin (m + 3) // i ≠ c (e₁ s).val} =>
        (Fin.cons a (fun j => (y j).val) : Fin (m + 3) → A) i.val) =
      liftTail s a (fun j => y j.val) := by
    ext ⟨p, hp⟩
    dsimp only [liftTail]
    split_ifs with hi0
    · rw [hi0, Fin.cons_zero]
    · conv_lhs => rw [← Fin.succ_pred p hi0, Fin.cons_succ]
  rw [hv_eq]
  ring

private theorem card_le_of_hasOrderSliceRankLe_diagonal (F : Type*) [Field F] :
    ∀ (m : ℕ) {A : Type u} [Fintype A] {T : (Fin (m + 2) → A) → F}
      (_hdiag : ∀ x : Fin (m + 2) → A, T x ≠ 0 ↔ ∀ i j : Fin (m + 2), x i = x j) {r : ℕ},
      HasOrderSliceRankLe F (m + 2) T r → Fintype.card A ≤ r
  | 0, _, _, _, hdiag, _, hr => card_le_of_hasOrderSliceRankLe_diagonal_two F hdiag hr
  | m + 1, A, _, T, hdiag, r, ⟨c, S, hS, hT⟩ => by
    classical
    choose u₀ v₀ huv₀ using hS
    let I₀ : Finset (Fin r) := univ.filter fun t => c t = 0
    let I₁ : Finset (Fin r) := univ.filter fun t => c t ≠ 0
    have hI_card : #I₀ + #I₁ = r := by
      simpa only [I₀, I₁, card_univ, Fintype.card_fin] using
        card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) (fun t => c t = 0)
    let e₀ : Fin #I₀ ≃ I₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₀)).symm
    obtain ⟨h, hortho, hsupp_ge⟩ :=
      exists_ortho_card_support_ge F (fun s : Fin #I₀ => u₀ (e₀ s).val)
    have hortho_I₀ : ∀ t : Fin r, c t = 0 → ∑ a : A, u₀ t a * h a = 0 := fun t ht => by
      simpa only [Equiv.apply_symm_apply] using
        hortho (e₀.symm ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩)
    let supp : Finset A := univ.filter fun a => h a ≠ 0
    let T' : (Fin (m + 2) → supp) → F := fun y =>
      ∑ a : A, h a * T (Fin.cons a (fun j => (y j).val))
    have hdiag' : ∀ y : Fin (m + 2) → supp, T' y ≠ 0 ↔ ∀ i j : Fin (m + 2), y i = y j := by
      intro y
      constructor
      · intro hne i j
        refine by_contra fun hij => hne (sum_eq_zero fun a _ => ?_)
        have hTa : T (Fin.cons a (fun l => (y l).val)) = 0 :=
          by_contra fun hTne => hij (Subtype.ext ((hdiag _).mp hTne i.succ j.succ))
        rw [hTa, mul_zero]
      · intro hall
        have hsingle : T' y = h (y 0).val * T (Fin.cons (y 0).val (fun j => (y j).val)) := by
          refine Fintype.sum_eq_single (y 0).val fun a ha => ?_
          have hTa : T (Fin.cons a (fun j => (y j).val)) = 0 :=
            by_contra fun hTne => ha ((hdiag _).mp hTne 0 (Fin.succ 0))
          rw [hTa, mul_zero]
        rw [hsingle]
        refine mul_ne_zero (mem_filter.mp (y 0).property).2 ((hdiag _).mpr fun i j => ?_)
        refine Fin.cases ?_ (fun i' => ?_) i
        · exact Fin.cases rfl
            (fun j' => by simp only [Fin.cons_zero, Fin.cons_succ, hall 0 j']) j
        · exact Fin.cases (by simp only [Fin.cons_succ, Fin.cons_zero, hall i' 0])
            (fun j' => by simp only [Fin.cons_succ, hall i' j']) j
    have hcard_B : Fintype.card supp ≤ #I₁ :=
      card_le_of_hasOrderSliceRankLe_diagonal F m hdiag'
        (contract_sliceRank_succ F huv₀ hT hortho_I₀ supp)
    rw [Fintype.card_coe] at hcard_B
    change Fintype.card A - #I₀ ≤ #supp at hsupp_ge
    omega

/-- **Tao's (2016) All-Field, All-Arity Diagonal Slice-Rank Theorem:** for every `[Field F]`,
finite type `A` (including `Empty` and `PUnit`), `k ≥ 2`, and hyperdiagonal `T : (Fin k → A) → F`,
`HasOrderSliceRankLe F k T r ↔ Fintype.card A ≤ r`. -/
theorem hasOrderSliceRankLe_diagonal_iff (F : Type*) [Field F] {A : Type u} [Fintype A]
    {k : ℕ} (hk : 2 ≤ k) {T : (Fin k → A) → F}
    (hdiag : ∀ x : Fin k → A, T x ≠ 0 ↔ ∀ i j : Fin k, x i = x j) (r : ℕ) :
    HasOrderSliceRankLe F k T r ↔ Fintype.card A ≤ r := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  refine ⟨card_le_of_hasOrderSliceRankLe_diagonal F m hdiag, fun hcard => ?_⟩
  refine HasOrderSliceRankLe.mono (by omega : 1 ≤ m + 2) ?_ hcard
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  refine ⟨fun _ => 0,
    fun t x => (if x 0 = e t then T (fun _ => e t) else 0) *
      (if ∀ i : {i : Fin (m + 2) // i ≠ 0}, x i.val = e t then 1 else 0),
    fun t => ⟨fun a => if a = e t then T (fun _ => e t) else 0,
      fun z => if ∀ i, z i = e t then 1 else 0, fun _ => rfl⟩, fun x => ?_⟩
  rw [Fintype.sum_eq_single (e.symm (x 0))]
  · dsimp only
    rw [Equiv.apply_symm_apply, ite_eq_left rfl]
    split_ifs with hall
    · rw [mul_one]
      congr 1
      exact funext fun j => if hj0 : j = 0 then hj0 ▸ rfl else hall ⟨j, hj0⟩
    · rw [mul_zero]
      exact by_contra fun hTne => hall fun i => (hdiag x).mp hTne i.val 0
  · intro t ht
    dsimp only
    rw [ite_eq_right (fun hEq => ht (e.symm_apply_eq.mpr hEq).symm), zero_mul]

/-- Shared polynomial-method slice-grouping engine: any `k`-tensor `T` expressed as a linear
combination over `S` of pure products `∏ j : Fin k, basis j (lbl ω j) (x j)` whose label tuple
`lbl ω` always hits `M : Finset μ` in at least one coordinate has slice rank at most `k * #M`. -/
theorem hasOrderSliceRankLe_of_covered_sum {F : Type*} [CommSemiring F] {A : Type u}
    {ι μ : Type*} {k : ℕ} (S : Finset ι) (M : Finset μ)
    (coef : ι → F) (lbl : ι → Fin k → μ) (basis : Fin k → μ → A → F)
    (hcov : ∀ ω ∈ S, ∃ j : Fin k, lbl ω j ∈ M)
    {T : (Fin k → A) → F}
    (hT : ∀ x : Fin k → A, T x = ∑ ω ∈ S, coef ω * ∏ j : Fin k, basis j (lbl ω j) (x j)) :
    HasOrderSliceRankLe F k T (k * #M) := by
  classical
  have hne : ∀ ω : S, (univ.filter fun j : Fin k => lbl ω.val j ∈ M).Nonempty := fun ω =>
    let ⟨j, hj⟩ := hcov ω.val ω.property
    ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  let pick (ω : S) : Fin k := (univ.filter fun j : Fin k => lbl ω.val j ∈ M).min' (hne ω)
  let tag (ω : S) : Fin k × M :=
    (pick ω, ⟨lbl ω.val (pick ω), (mem_filter.mp (min'_mem _ (hne ω))).2⟩)
  have hcard : Fintype.card (Fin k × M) = k * #M := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  let e : Fin (k * #M) ≃ Fin k × M := (Fintype.equivFinOfCardEq hcard).symm
  let sliceOf (p : Fin k × M) (x : Fin k → A) : F :=
    basis p.1 p.2.val (x p.1) * ∑ ω ∈ S.attach with tag ω = p,
      coef ω.val * ∏ i : {i : Fin k // i ≠ p.1}, basis i.val (lbl ω.val i.val) (x i.val)
  refine ⟨fun t => (e t).1, fun t => sliceOf (e t),
    fun t => ⟨basis (e t).1 (e t).2.val, fun z => ∑ ω ∈ S.attach with tag ω = e t,
      coef ω.val * ∏ i : {i : Fin k // i ≠ (e t).1}, basis i.val (lbl ω.val i.val) (z i),
      fun _ => rfl⟩, fun x => ?_⟩
  rw [hT x, ← sum_attach S, Fintype.sum_equiv e _ (fun p => sliceOf p x) (fun _ => rfl),
    ← sum_fiberwise S.attach tag]
  refine sum_congr rfl fun p _ => ?_
  dsimp only [sliceOf]
  rw [mul_sum]
  refine sum_congr rfl fun ω hω => ?_
  have htag : tag ω = p := (mem_filter.mp hω).2
  have hp₁ : pick ω = p.1 := congr_arg Prod.fst htag
  have hp₂ : lbl ω.val (pick ω) = p.2.val := congr_arg (fun q => q.2.val) htag
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => basis j (lbl ω.val j) (x j)) p.1,
    ← hp₁, hp₂]
  ring

end Cslib.Combinatorics.SliceRankMethod
