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
  ⟨Fin.elim0, Fin.elim0, fun t => Fin.elim0 t, fun _ => by simp⟩

/-- Monotonicity of `HasOrderSliceRankLe` in the rank bound `r ≤ r'` when `1 ≤ k`. -/
theorem HasOrderSliceRankLe.mono {F : Type*} [CommSemiring F] {A : Type u} {k r r' : ℕ}
    (hk : 1 ≤ k) {T : (Fin k → A) → F} (h : HasOrderSliceRankLe F k T r) (hrr : r ≤ r') :
    HasOrderSliceRankLe F k T r' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrr
  rcases h with ⟨c, S, hS, hT⟩
  have hzero : IsCoordSlice F ⟨0, hk⟩ (0 : (Fin k → A) → F) := ⟨0, 0, fun _ => by simp⟩
  exact ⟨Fin.addCases c fun _ => ⟨0, hk⟩, Fin.addCases S fun _ => 0,
    Fin.addCases (fun i => by simpa only [Fin.addCases_left] using hS i)
      (fun _ => by simpa only [Fin.addCases_right] using hzero),
    fun x => by simp [hT, Fin.sum_univ_add]⟩

/-- Subadditivity of `HasOrderSliceRankLe` under pointwise addition of tensors. -/
theorem HasOrderSliceRankLe.add {F : Type*} [CommSemiring F] {A : Type u} {k r₁ r₂ : ℕ}
    {T₁ T₂ : (Fin k → A) → F} (h₁ : HasOrderSliceRankLe F k T₁ r₁)
    (h₂ : HasOrderSliceRankLe F k T₂ r₂) :
    HasOrderSliceRankLe F k (T₁ + T₂) (r₁ + r₂) := by
  rcases h₁ with ⟨c₁, S₁, hS₁, hT₁⟩
  rcases h₂ with ⟨c₂, S₂, hS₂, hT₂⟩
  exact ⟨Fin.addCases c₁ c₂, Fin.addCases S₁ S₂,
    Fin.addCases (fun i => by simpa using hS₁ i) (fun j => by simpa using hS₂ j),
    fun x => by simp [hT₁, hT₂, Fin.sum_univ_add]⟩

/-- Coordinatewise pullback preserves `HasOrderSliceRankLe`. -/
theorem HasOrderSliceRankLe.pullback {F : Type*} [CommSemiring F] {A : Type u} {B : Type v}
    {k r : ℕ} {T : (Fin k → A) → F} (h : HasOrderSliceRankLe F k T r) (φ : Fin k → B → A) :
    HasOrderSliceRankLe F k (fun y => T (fun i => φ i (y i))) r := by
  rcases h with ⟨c, S, hS, hT⟩
  exact ⟨c, fun t y => S t fun i => φ i (y i), fun t => (hS t).elim fun u ⟨v, huv⟩ =>
    ⟨u ∘ φ (c t), fun z => v fun i => φ i.val (z i), fun _ => huv _⟩, fun _ => hT _⟩

/-- Bilinear pairing map `h ↦ (t ↦ ∑ a, u t a * h a)` shared by the kernel-support and
rank-2 diagonal bounds. -/
private def pairingMap (F : Type*) [Field F] {A : Type u} [Fintype A] {r : ℕ}
    (u : Fin r → A → F) : (A → F) →ₗ[F] (Fin r → F) where
  toFun h t := ∑ a : A, u t a * h a
  map_add' h₁ h₂ := funext fun t => by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c h := funext fun t => by sum_ring [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- **All-field large-support orthogonal vector lemma** (valid over every `[Field F]`, including
`ZMod 2` and infinite fields): for any `r₀` functions `u : Fin r₀ → A → F` on a finite type `A`,
there exists `h : A → F` orthogonal to every `u t` whose support has cardinality at least
`Fintype.card A - r₀`. -/
theorem exists_ortho_card_support_ge (F : Type*) [Field F] [DecidableEq F] {A : Type u}
    [Fintype A] {r₀ : ℕ} (u : Fin r₀ → A → F) :
    ∃ h : A → F, (∀ t : Fin r₀, ∑ a : A, u t a * h a = 0) ∧
      Fintype.card A - r₀ ≤ #(univ.filter fun a : A => h a ≠ 0) := by
  classical
  let W := LinearMap.ker (pairingMap F u)
  have hW : Fintype.card A - r₀ ≤ Module.finrank F W := by
    have ⟨_, _⟩ := And.intro (LinearMap.finrank_range_add_finrank_ker (pairingMap F u))
      (Submodule.finrank_le (LinearMap.range (pairingMap F u)))
    simp only [W, Module.finrank_pi, Fintype.card_fin] at *
    omega
  have hgrow : ∀ m ≤ Module.finrank F W, ∃ h ∈ W, m ≤ #(univ.filter fun a : A => h a ≠ 0) :=
    Nat.rec (fun _ => ⟨0, W.zero_mem, Nat.zero_le _⟩) fun m ih hm => by
      obtain ⟨h, hhW, hhm⟩ := ih (Nat.le_of_succ_le hm)
      set supp := univ.filter fun a : A => h a ≠ 0
      if hlt : m + 1 ≤ #supp then exact ⟨h, hhW, hlt⟩
      else
      let ψ : W →ₗ[F] (supp → F) :=
        { toFun := fun w i => w.val i.val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      have hker : LinearMap.ker ψ ≠ ⊥ := fun hk => (not_lt.mpr (by
        simpa only [Module.finrank_pi, Fintype.card_coe] using
          LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hk))) (by omega)
      obtain ⟨g, hg0, hg_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp (mt Subtype.ext hg_ne)
      have ha₀_not : a₀ ∉ supp := fun h' => ha₀ (congr_fun (LinearMap.mem_ker.mp hg0) ⟨a₀, h'⟩)
      have hsub : insert a₀ supp ⊆ univ.filter fun a => (h + g.val) a ≠ 0 := fun a ha => by
        rcases mem_insert.mp ha with rfl | h'
        · simpa [show h a = 0 by simpa [supp] using ha₀_not] using ha₀
        · simpa [show g.val a = 0 from congr_fun (LinearMap.mem_ker.mp hg0) ⟨a, h'⟩, supp] using h'
      exact ⟨h + g.val, W.add_mem hhW g.prop, by finset_card [hsub, ha₀_not]⟩
  obtain ⟨h, hhW, hh_card⟩ := hgrow (Module.finrank F W) le_rfl
  exact ⟨h, fun t => congr_fun (LinearMap.mem_ker.mp hhW) t, hW.trans hh_card⟩

private theorem card_le_of_hasOrderSliceRankLe_diagonal_two (F : Type*) [Field F]
    {A : Type u} [Fintype A] {T : (Fin 2 → A) → F}
    (hdiag : ∀ x : Fin 2 → A, T x ≠ 0 ↔ ∀ i j : Fin 2, x i = x j) {r : ℕ}
    (hr : HasOrderSliceRankLe F 2 T r) : Fintype.card A ≤ r := by
  classical
  rcases hr with ⟨c, S, hS, hT⟩
  have hfact (t : Fin r) : ∃ p q : A → F, ∀ a b : A, S t ![a, b] = p a * q b := by
    obtain ⟨u, v, huv⟩ := hS t
    generalize c t = i₀ at v huv
    fin_cases i₀
    · exact ⟨u, fun b => v fun _ => b, fun a b => by
        simpa [show (fun i : {i : Fin 2 // i ≠ 0} => (![a, b] : Fin 2 → A) i.val) = fun _ => b from
          funext fun ⟨i, hi⟩ => by fin_cases i <;> first | contradiction | rfl] using huv ![a, b]⟩
    · exact ⟨fun a => v fun _ => a, u, fun a b => by
        simpa [mul_comm, show (fun i : {i : Fin 2 // i ≠ 1} => (![a, b] : Fin 2 → A) i.val) =
          fun _ => a from funext fun ⟨i, hi⟩ => by fin_cases i <;> first | contradiction | rfl]
          using huv ![a, b]⟩
  choose p q hpq using hfact
  have hinj : Function.Injective (pairingMap F q) :=
    (injective_iff_map_eq_zero _).mpr fun h hh => funext fun a => by
      have h1 : ∑ b : A, T ![a, b] * h b = T ![a, a] * h a := Fintype.sum_eq_single a fun b hba =>
        mul_eq_zero_of_left (by_contra fun hne => hba ((hdiag ![a, b]).mp hne 0 1).symm) _
      have hq t : ∑ b, q t b * h b = 0 := congr_fun hh t
      rw [show ∑ b, T ![a, b] * h b = ∑ t : Fin r, p t a * ∑ b, q t b * h b by sum_ring [hT, hpq],
        sum_eq_zero fun t _ => mul_eq_zero_of_right _ (hq t)] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left
        ((hdiag ![a, a]).mpr fun i j => by fin_cases i <;> fin_cases j <;> rfl)
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hinj

private theorem card_le_of_hasOrderSliceRankLe_diagonal (F : Type*) [Field F] :
    ∀ (m : ℕ) {A : Type u} [Fintype A] {T : (Fin (m + 2) → A) → F}
      (_hdiag : ∀ x : Fin (m + 2) → A, T x ≠ 0 ↔ ∀ i j : Fin (m + 2), x i = x j) {r : ℕ},
      HasOrderSliceRankLe F (m + 2) T r → Fintype.card A ≤ r
  | 0, _, _, _, hdiag, _, hr => card_le_of_hasOrderSliceRankLe_diagonal_two F hdiag hr
  | m + 1, A, _, T, hdiag, r, ⟨c, S, hS, hT⟩ => by
    classical
    let I₀ := univ.filter fun t : Fin r => c t = 0
    let I₁ := univ.filter fun t : Fin r => c t ≠ 0
    let e₀ : Fin #I₀ ≃ I₀ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₀)).symm
    let e₁ : Fin #I₁ ≃ I₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₁)).symm
    have h1 (s : Fin #I₁) : c (e₁ s).val ≠ 0 := (mem_filter.mp (e₁ s).prop).right
    let c' (s : Fin #I₁) : Fin (m + 2) := (c (e₁ s).val).pred (h1 s)
    choose u₀ v₀ huv₀ using fun s : I₀ => (mem_filter.mp s.prop).right ▸ hS s.val
    choose u₁ v₁ huv₁ using fun s => (Fin.succ_pred _ (h1 s)).symm ▸ hS (e₁ s).val
    obtain ⟨h, hortho, hsupp_ge⟩ := exists_ortho_card_support_ge F (fun s => u₀ (e₀ s))
    let supp := univ.filter fun a : A => h a ≠ 0
    let fc (y : Fin (m + 2) → supp) (a : A) : Fin (m + 3) → A := Fin.cons a fun j => (y j).val
    let T' (y : Fin (m + 2) → supp) : F := ∑ a : A, h a * T (fc y a)
    have hdiag' (y : Fin (m + 2) → supp) : T' y ≠ 0 ↔ ∀ i j, y i = y j :=
      ⟨fun hne i j => by_contra fun e => hne (sum_eq_zero fun a _ =>
        mul_eq_zero_of_right _ (by_contra fun t => e (Subtype.ext ((hdiag _).mp t i.succ j.succ)))),
       fun hall => (show T' y = _ from Fintype.sum_eq_single (y 0).val fun a ha =>
          mul_eq_zero_of_right _ (by_contra fun ht => ha ((hdiag _).mp ht 0 (Fin.succ 0)))).symm ▸
        mul_ne_zero (mem_filter.mp (y 0).prop).right ((hdiag _).mpr fun i j => by
          cases i using Fin.cases <;> cases j using Fin.cases <;>
            simp only [fc, Fin.cons_zero, Fin.cons_succ] <;> exact congrArg Subtype.val (hall _ _))⟩
    let L s a (z : {j // j ≠ c' s} → supp) (i : {i : Fin (m + 3) // i ≠ (c' s).succ}) : A :=
      if hi : i.val = 0 then a else (z ⟨i.val.pred hi, fun hj => i.prop (by simp [← hj])⟩).val
    have hB : #supp ≤ #I₁ := Fintype.card_coe _ ▸ card_le_of_hasOrderSliceRankLe_diagonal F m hdiag'
      ⟨c', fun s y => u₁ s (y (c' s)).val * ∑ a, h a * v₁ s (L s a fun j => y j.val),
        fun s => ⟨(u₁ s ·.val), fun z => ∑ a, h a * v₁ s (L s a z), fun _ => rfl⟩, fun y => by
          rw [show T' y = ∑ t : Fin r, ∑ a, h a * S t (fc y a) by sum_ring [T', hT],
            ← sum_filter_add_sum_filter_not (univ : Finset (Fin r)) (fun t => c t = 0),
            (sum_attach I₀ _).symm.trans (sum_eq_zero fun t _ => by
              let vy (i : {i : Fin (m + 3) // i ≠ 0}) := (y (i.val.pred i.prop)).val
              have hs a : S t.val (fc y a) = u₀ t a * v₀ t vy := (huv₀ t _).trans <|
                congrArg (u₀ t a * v₀ t ·) (funext fun ⟨p, hp⟩ => by
                  cases p using Fin.cases <;> first | contradiction | rfl)
              rw [show ∑ a, h a * S t.val (fc y a) = (∑ a, u₀ t a * h a) * v₀ t vy by sum_ring [hs],
                show ∑ a, u₀ t a * h a = 0 by simpa using hortho (e₀.symm t), zero_mul]),
            zero_add, ← sum_attach I₁]
          exact (Fintype.sum_equiv e₁ _ (fun s => ∑ a, h a * S s.val (fc y a)) fun s =>
            (mul_sum ..).trans (sum_congr rfl fun a _ => by
              rw [huv₁ s, show (fc y a ·.val) = L s a (y ·.val) from
                funext fun ⟨p, hp⟩ => by cases p using Fin.cases <;> simp [fc, L]]
              exact mul_left_comm ..)).symm⟩
    finset_card [I₀, I₁, hsupp_ge, hB]

/-- **Tao's (2016) All-Field, All-Arity Diagonal Slice-Rank Theorem:** for every `[Field F]`,
finite type `A` (including `Empty` and `PUnit`), `k ≥ 2`, and hyperdiagonal `T : (Fin k → A) → F`,
`HasOrderSliceRankLe F k T r ↔ Fintype.card A ≤ r`. -/
theorem hasOrderSliceRankLe_diagonal_iff (F : Type*) [Field F] {A : Type u} [Fintype A]
    {k : ℕ} (hk : 2 ≤ k) {T : (Fin k → A) → F}
    (hdiag : ∀ x : Fin k → A, T x ≠ 0 ↔ ∀ i j : Fin k, x i = x j) (r : ℕ) :
    HasOrderSliceRankLe F k T r ↔ Fintype.card A ≤ r := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  refine ⟨card_le_of_hasOrderSliceRankLe_diagonal F m hdiag, fun hcard =>
    HasOrderSliceRankLe.mono (by omega : 1 ≤ m + 2) ?_ hcard⟩
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  refine ⟨fun _ => 0, fun t x => (if x 0 = e t then T fun _ => e t else 0) *
      (if ∀ i : {i : Fin (m + 2) // i ≠ 0}, x i.val = e t then 1 else 0),
    fun t => ⟨fun a => if a = e t then T fun _ => e t else 0,
      fun z => if ∀ i, z i = e t then 1 else 0, fun _ => rfl⟩, fun x => ?_⟩
  rw [Fintype.sum_eq_single (e.symm (x 0)) fun t ht => by
    simp [show x 0 ≠ e t from fun h => ht (e.symm_apply_eq.mpr h).symm]]
  simp only [Equiv.apply_symm_apply, ↓reduceIte]
  split_ifs with hall
  · rw [mul_one, show (fun _ => x 0) = x from funext fun j =>
      if hj : j = 0 then hj ▸ rfl else (hall ⟨j, hj⟩).symm]
  · exact (mul_zero (T fun _ => x 0)).symm ▸ by_contra fun h => hall fun i => (hdiag x).mp h i.val 0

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
  choose pick hpick using fun ω : S => hcov ω.val ω.prop
  let tag (ω : S) : Fin k × M := (pick ω, ⟨lbl ω.val (pick ω), hpick ω⟩)
  let e : Fin (k * #M) ≃ Fin k × M := (Fintype.equivFinOfCardEq (by simp)).symm
  let rest (p : Fin k × M) (z : {i : Fin k // i ≠ p.fst} → A) : F :=
    ∑ ω ∈ S.attach with tag ω = p, coef ω.val * ∏ i, basis i.val (lbl ω.val i.val) (z i)
  refine ⟨fun t => (e t).fst, fun t x => basis (e t).fst (e t).snd.val (x (e t).fst) *
      rest (e t) fun i => x i.val,
    fun t => ⟨basis (e t).fst (e t).snd.val, rest (e t), fun _ => rfl⟩, fun x => ?_⟩
  rw [hT, ← sum_attach S, Fintype.sum_equiv e _ (fun p => basis p.fst p.snd.val (x p.fst) *
    rest p fun i => x i.val) (fun _ => rfl), ← sum_fiberwise S.attach tag]
  refine sum_congr rfl fun p _ => ((mul_sum ..).trans (sum_congr rfl fun ω hω => ?_)).symm
  obtain ⟨hp1, hp2⟩ : pick ω = p.fst ∧ lbl ω.val (pick ω) = p.snd.val := by
    simpa [tag, Prod.ext_iff, Subtype.ext_iff] using (mem_filter.mp hω).right
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ p.fst, ← hp1, hp2]
  ring

end Cslib.Combinatorics.SliceRankMethod
