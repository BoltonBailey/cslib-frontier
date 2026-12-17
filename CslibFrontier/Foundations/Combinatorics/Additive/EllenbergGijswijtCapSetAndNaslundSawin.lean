/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Combinatorics.Additive.AP.Three.Defs

import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.TypeStar

/-!
# Tao's slice-rank method, Ellenberg–Gijswijt & Croot–Lev–Pach cap sets, and Naslund–Sawin bounds

Pure-algebraic, zero-`Real`, zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
formalization of Tao's polynomial slice-rank method and its flagship exponential upper and lower
bounds in additive and extremal combinatorics:

1. **Tao's all-field, all-arity diagonal slice-rank theorem** (`hasOrderSliceRankLe_diagonal_iff`,
   after T. Tao, 2016): over every field `F` (including `ZMod 2` and infinite fields) and every
   arity `k ≥ 2`, a hyperdiagonal `k`-tensor on a finite type `A` has slice rank at most `r` if and
   only if `Fintype.card A ≤ r`, proved via a support-maximizing kernel vector lemma
   (`exists_ortho_card_support_ge`).
2. **Tri-colored sum-free and Ellenberg–Gijswijt cap-set bounds**
   (`card_tricoloredSumFree_le_lowDeg`, `tricoloredSumFree_pow_mul_le_all_prime`,
   `card_threeAPFree_le_lowDeg`, `card_threeAPFree_zmod3_cube_le`,
   `card_threeAPFree_all_odd_prime_le`, after Blasiak et al., 2017, and Ellenberg and Gijswijt,
   2017): stated directly on Mathlib's `ThreeAPFree`, giving `m ≤ 3 * lowDegMonomialCount p n` and
   `20 ^ n * m ≤ 3 * (19 * p) ^ n` for every prime `p ≥ 2`; `#A ≤ 3 * lowDegMonomialCount p n` and
   `25 ^ n * #A ≤ 3 * (23 * p) ^ n` for every odd prime `p`; division-free
   `5625 ^ n * #A ^ 3 ≤ 27 * 117649 ^ n` on `(ZMod 3)^n` (`(117649 / 5625)^(1/3) ≈ 2.7552 < 3`);
   and an explicit `20`-element cap set `pellegrinoCap4` in `(ZMod 3)^4` (realizing the maximum cap
   size `20` proved for `PG(4, 3)` by Pellegrino, 1970, as the punctured isotropic cone of an
   elliptic quadric in `AG(4, 3)`) whose elementary coordinate-product powers
   (`exists_threeAPFree_prodConcat`) yield cap sets of size `20 ^ m > 2 ^ (4 * m)` in
   `(ZMod 3)^(4 * m)` (base `20^(1/4) ≈ 2.1147`, whereas generalized product-cap extensions of Edel,
   2004 reach `≈ 2.2174`).
3. **Croot–Lev–Pach exponential `3`-AP-free bound on `(ZMod 4)^n`**
   (`card_zmodFour_threeAPFree_le`, `card_zmodFour_threeAPFree_cube_le`,
   `exists_zmodFour_threeAPFree_six_pow`, after Croot, Lev, and Pach, 2017):
   `#A ≤ 3 * 2 ^ n * ∑ j ∈ range (n / 3 + 1), n.choose j` and
   `#A ^ 3 ≤ 27 * 54 ^ n` (`54 < 64`, achieving base `54^(1/3) ≈ 3.7798 < 4` via the rational-free
   degree split `k = ⌊2 * n / 3⌋`, compared with Croot–Lev–Pach's real-optimized `4^0.926`), paired
   with explicit `3`-AP-free sets of size `6 ^ m > 2 ^ (2 * m)` in `(ZMod 4)^(2 * m)`.
4. **Naslund–Sawin exponential `3`-sunflower-free set-family bounds**
   (`card_uniform_threeSunflowerFree_le`, `card_uniform_threeSunflowerFree_cube_le`,
   `card_threeSunflowerFree_cube_le`, `exists_uniform_threeSunflowerFree_pow`,
   `exists_threeSunflowerFree_three_pow`, after Naslund and Sawin, 2017): stated directly on
   `¬ Cslib.ContainsSunflower 3 ℱ`, giving `4 ^ n * #ℱ ^ 3 ≤ 27 * 27 ^ n` on uniform families and
   `4 ^ n * #ℱ ^ 3 ≤ 27 * (n + 1) ^ 3 * 27 ^ n` on arbitrary `3`-sunflower-free subfamilies of
   `Finset (Fin n)` (base `3 / 2^(2/3) ≈ 1.8899 < 2`), paired with general product powers and an
   explicit `3 ^ m` `(2 * m)`-uniform `3`-sunflower-free family on `Fin (3 * m)`.

## Scope

Cap-set bounds here are specialized to prime fields `ZMod p` (for odd primes `p`) and `ZMod 4`,
rather than general prime-power fields `𝔽_q`.

## Relationship to existing modules

* `CslibFrontier.Foundations.Combinatorics.Sunflower` and `Sunflower/LowerBound` define
  `Cslib.ContainsSunflower` and prove universe-independent bounds for `w`-uniform `r`-sunflower-free
  families (`O(r)^w`), whereas Naslund–Sawin bounds `¬ Cslib.ContainsSunflower 3 ℱ` subfamilies of
  `2^(Fin n)` exponentially below `2 ^ n` as `n → ∞`, and `exists_threeSunflowerFree_three_pow`
  achieves base `3^(1/3)`, improving on the `2^(1/2)` base of `Cslib.Sunflower.graphFamily (Fin m)
  (Fin 2)`.
* Cap-set results use Mathlib's `ThreeAPFree` directly on `Fin n → ZMod p` (for odd `p`,
  `ThreeAPFree` agrees with distinct-triple `3`-AP-freeness `x + y = 2 • z → x = y`, whereas on
  `(ZMod 4)^n`, `2`-torsion makes `ThreeAPFree` strictly stronger than distinct-triple
  `3`-AP-freeness `IsZModFourThreeAPFree`).

## Main definitions

* `Cslib.Combinatorics.SliceRankMethod.IsCoordSlice`,
  `Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe`: single coordinate slices and order-`k`
  slice-rank upper bounds over a commutative semiring.
* `Cslib.Combinatorics.SliceRankMethod.lowDegMonomialCount`: degree-bounded monomial count
  `#{α : Fin n → Fin p | 3 * ∑ i, (α i).val ≤ (p - 1) * n}`.
* `Cslib.Combinatorics.SliceRankMethod.pellegrinoCap4`: the `20`-element punctured quadric cap set
  in `Fin 4 → ZMod 3`.
* `Cslib.Combinatorics.SliceRankMethod.IsZModFourThreeAPFree`,
  `Cslib.Combinatorics.SliceRankMethod.instDecidableIsZModFourThreeAPFree`: distinct-triple
  `3`-AP-free predicate on `Fin n → ZMod 4` (`x + y = 2 • z → x = y`, avoiding the `2`-torsion
  degeneracy of Mathlib's `ThreeAPFree` on `ZMod 4`) and its computable decidability instance.

## Main results

* `Cslib.Combinatorics.SliceRankMethod.exists_ortho_card_support_ge`,
  `Cslib.Combinatorics.SliceRankMethod.hasOrderSliceRankLe_diagonal_iff`: all-field large-support
  kernel vector lemma and Tao's all-field, all-arity (`2 ≤ k`) diagonal slice-rank `iff`.
* `Cslib.Combinatorics.SliceRankMethod.hasOrderSliceRankLe_zero`,
  `Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.mono`,
  `Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.add`,
  `Cslib.Combinatorics.SliceRankMethod.HasOrderSliceRankLe.pullback`: structural closure laws for
  `HasOrderSliceRankLe`.
* `Cslib.Combinatorics.SliceRankMethod.card_tricoloredSumFree_shift_le_lowDeg`:
  a tricolored bound with arbitrary label-dependent shifts and admissibility tests.
* `Cslib.Combinatorics.SliceRankMethod.lowDegMonomialCount_pow_le_of_weight`:
  integer certificates for rational exponents via the generating function.
* `Cslib.Combinatorics.SliceRankMethod.card_tricoloredSumFree_le_lowDeg`,
  `Cslib.Combinatorics.SliceRankMethod.tricoloredSumFree_pow_mul_le_all_prime`: all-prime (`p ≥ 2`)
  tri-colored sum-free upper bound and uniform saving `20 ^ n * m ≤ 3 * (19 * p) ^ n`.
* `Cslib.Combinatorics.SliceRankMethod.threeAPFree_zmod3_iff`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_le_lowDeg`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_zmod3_cube_le`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeAPFree_all_odd_prime_le`: Ellenberg–Gijswijt
  odd-prime cap-set upper bounds on Mathlib's `ThreeAPFree`, `5625 ^ n * #A ^ 3 ≤ 27 * 117649 ^ n`
  on `(ZMod 3)^n`, and universal `25 ^ n * #A ≤ 3 * (23 * p) ^ n`.
* `Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_prodConcat`,
  `Cslib.Combinatorics.SliceRankMethod.threeAPFree_and_card_pellegrinoCap4`,
  `Cslib.Combinatorics.SliceRankMethod.exists_threeAPFree_zmod3_twenty_pow`: product cap sets,
  verification of `#pellegrinoCap4 = 20`, and `20 ^ m > 2 ^ (4 * m)` cap sets in `(ZMod 3)^(4 * m)`.
* `Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_le`,
  `Cslib.Combinatorics.SliceRankMethod.card_zmodFour_threeAPFree_cube_le`,
  `Cslib.Combinatorics.SliceRankMethod.exists_zmodFour_threeAPFree_six_pow`: Croot–Lev–Pach upper
  bound `#A ^ 3 ≤ 27 * 54 ^ n` and `6 ^ m > 2 ^ (2 * m)` lower bound on `(ZMod 4)^n`.
* `Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_le`,
  `Cslib.Combinatorics.SliceRankMethod.card_uniform_threeSunflowerFree_cube_le`,
  `Cslib.Combinatorics.SliceRankMethod.card_threeSunflowerFree_cube_le`,
  `Cslib.Combinatorics.SliceRankMethod.exists_uniform_threeSunflowerFree_pow`,
  `Cslib.Combinatorics.SliceRankMethod.exists_threeSunflowerFree_three_pow`: Naslund–Sawin
  uniform and general `3`-sunflower-free upper bounds on `¬ Cslib.ContainsSunflower 3`, general
  uniform product powers, and explicit `3 ^ m` lower-bound families.

## References

* T. Tao, *A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt capset bound*, blog note
  (2016) [Tao2016SliceRank].
* J. Blasiak, T. Church, H. Cohn, J. A. Grochow, E. Naslund, W. F. Sawin, and C. Umans, *On cap
  sets and the group-theoretic approach to matrix multiplication*, Discrete Analysis (2017)
  [BlasiakChurchCohnGrochowNaslundSawinUmans2017].
* J. S. Ellenberg and D. Gijswijt, *On large subsets of `𝔽_q^n` with no three-term arithmetic
  progression*, Annals of Mathematics (2017) [EllenbergGijswijt2017].
* G. Pellegrino, *Sul massimo ordine delle calotte in `S_{4, 3}`*, Matematiche (1970)
  [Pellegrino1970]; Y. Edel, *Extensions of generalized product caps*, Designs, Codes and
  Cryptography (2004) [Edel2004].
* E. Croot, V. F. Lev, and P. P. Pach, *Progression-free sets in `ℤ_4^n` are exponentially small*,
  Annals of Mathematics (2017) [CrootLevPach2017].
* E. Naslund and W. F. Sawin, *Upper bounds for sunflower-free sets*, Forum of Mathematics, Sigma
  (2017) [NaslundSawin2017].
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.SliceRankMethod

open Finset
open scoped BigOperators

universe u v

/-! ### 1. Tao's (2016) all-field, all-arity diagonal slice-rank theorem -/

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
  · by_cases ht : t.val < r
    · simp only [dite_eq_left ht]
      exact hS ⟨t.val, ht⟩
    · simp only [dite_eq_right ht]
      exact ⟨0, 0, fun _ => by simp only [Pi.zero_apply, zero_mul]⟩
  · rw [hT x, ← sum_filter_add_sum_filter_not (univ : Finset (Fin r')) (fun t => t.val < r)]
    have hzero : ∑ t ∈ univ.filter (fun t : Fin r' => ¬ t.val < r),
        (if ht : t.val < r then S ⟨t.val, ht⟩ x else 0) = 0 :=
      sum_eq_zero fun t ht => dite_eq_right (mem_filter.mp ht).right
    rw [hzero, add_zero]
    refine sum_bij (fun (t : Fin r) _ => Fin.castLE hrr t) ?_ ?_ ?_ ?_
    · intro t _
      exact mem_filter.mpr ⟨mem_univ _, t.isLt⟩
    · intro t₁ _ t₂ _ hEq
      exact Fin.castLE_injective hrr hEq
    · intro t ht
      exact ⟨⟨t.val, (mem_filter.mp ht).right⟩, mem_univ _, by ext; rfl⟩
    · intro t _
      simp only [Fin.val_castLE, dite_eq_left t.isLt, Fin.eta]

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

/-- **All-field large-support orthogonal vector lemma** (valid over every `[Field F]`, including
`ZMod 2` and infinite fields): for any `r₀` functions `u : Fin r₀ → A → F` on a finite type `A`,
there exists `h : A → F` orthogonal to every `u t` whose support has cardinality at least
`Fintype.card A - r₀`. -/
theorem exists_ortho_card_support_ge (F : Type*) [Field F] [DecidableEq F] {A : Type u}
    [Fintype A] {r₀ : ℕ} (u : Fin r₀ → A → F) :
    ∃ h : A → F, (∀ t : Fin r₀, ∑ a : A, u t a * h a = 0) ∧
      Fintype.card A - r₀ ≤ #(univ.filter fun a : A => h a ≠ 0) := by
  let _ : DecidableEq A := Classical.decEq A
  let φ : (A → F) →ₗ[F] (Fin r₀ → F) :=
    { toFun := fun h t => ∑ a : A, u t a * h a
      map_add' := fun h₁ h₂ => by
        ext t
        simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun c h => by
        ext t
        sum_ring [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  let W := LinearMap.ker φ
  have hW_dim : Fintype.card A - r₀ ≤ Module.finrank F W := by
    dsimp only [W]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [Module.finrank_pi F] at hrn
    have hran : Module.finrank F (LinearMap.range φ) ≤ r₀ :=
      (Submodule.finrank_le (LinearMap.range φ)).trans
        (by simp only [Module.finrank_pi, Fintype.card_fin, le_rfl])
    omega
  have hgrow : ∀ m ≤ Module.finrank F W,
      ∃ h ∈ W, m ≤ #(univ.filter fun a : A => h a ≠ 0) := by
    intro m hm
    induction m with
    | zero => exact ⟨0, W.zero_mem, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨h, hhW, hhm⟩ := ih (Nat.le_of_succ_le hm)
      let supp := univ.filter fun a : A => h a ≠ 0
      change m ≤ #supp at hhm
      by_cases hlt : m + 1 ≤ #supp
      · exact ⟨h, hhW, hlt⟩
      · have hsupp_lt : #supp < Module.finrank F W := by omega
        let ψ : W →ₗ[F] ({a : A // a ∈ supp} → F) :=
          { toFun := fun w i => w.val i.val
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hnot_inj : ¬ Function.Injective ψ := by
          intro hinj
          have hle := LinearMap.finrank_le_finrank_of_injective hinj
          rw [Module.finrank_pi F, Fintype.card_coe] at hle
          omega
        rw [injective_iff_map_eq_zero] at hnot_inj
        push Not at hnot_inj
        obtain ⟨g, hg0, hg_ne⟩ := hnot_inj
        have hg_val_ne : g.val ≠ 0 := fun hv => hg_ne (Subtype.ext hv)
        obtain ⟨a₀, ha₀_ne⟩ : ∃ a₀ : A, g.val a₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hg_val_ne (funext hall)
        have ha₀_not : a₀ ∉ supp := by
          intro ha₀_in
          exact ha₀_ne (congr_fun hg0 ⟨a₀, ha₀_in⟩)
        have hha₀ : h a₀ = 0 := by
          by_contra hh_ne
          exact ha₀_not (mem_filter.mpr ⟨mem_univ _, hh_ne⟩)
        refine ⟨h + g.val, W.add_mem hhW g.property, ?_⟩
        have hsub : insert a₀ supp ⊆ univ.filter (fun a : A => (h + g.val) a ≠ 0) := by
          intro a ha
          rw [mem_filter]
          refine ⟨mem_univ _, ?_⟩
          rcases mem_insert.mp ha with rfl | ha_in
          · simp only [Pi.add_apply, hha₀, zero_add]
            exact ha₀_ne
          · have hg_a : g.val a = 0 := congr_fun hg0 ⟨a, ha_in⟩
            simp only [Pi.add_apply, hg_a, add_zero]
            exact (mem_filter.mp ha_in).right
        have hcard := card_le_card hsub
        rw [card_insert_of_notMem ha₀_not] at hcard
        omega
  obtain ⟨h, hhW, hh_card⟩ := hgrow (Module.finrank F W) le_rfl
  exact ⟨h, fun t => congr_fun (LinearMap.mem_ker.mp hhW) t, hW_dim.trans hh_card⟩

private theorem fin2_eq_zero_of_ne_one : ∀ x : Fin 2, x ≠ 1 → x = 0 := by
  decide

private theorem card_le_of_hasOrderSliceRankLe_diagonal_two (F : Type*) [Field F]
    {A : Type u} [Fintype A] {T : (Fin 2 → A) → F}
    (hdiag : ∀ x : Fin 2 → A, T x ≠ 0 ↔ ∀ i j : Fin 2, x i = x j) {r : ℕ}
    (hr : HasOrderSliceRankLe F 2 T r) : Fintype.card A ≤ r := by
  let _ : DecidableEq F := Classical.decEq F
  let _ : DecidableEq A := Classical.decEq A
  rcases hr with ⟨c, S, hS, hT⟩
  choose u₀ v₀ huv₀ using hS
  have hfact : ∀ t : Fin r, ∃ p q : A → F, ∀ a b : A, S t ![a, b] = p a * q b := by
    intro t
    by_cases hc : c t = 0
    · refine ⟨u₀ t, fun b => v₀ t (fun _ => b), fun a b => ?_⟩
      have hval : (![a, b] : Fin 2 → A) (c t) = a := by
        rw [hc]
        rfl
      rw [huv₀ t ![a, b], hval]
      congr 2
      ext p
      have hi1 : p.val = 1 := Fin.eq_one_of_ne_zero p.val (hc ▸ p.property)
      rw [hi1, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · have hc1 : c t = 1 := Fin.eq_one_of_ne_zero (c t) hc
      refine ⟨fun a => v₀ t (fun _ => a), u₀ t, fun a b => ?_⟩
      have hval : (![a, b] : Fin 2 → A) (c t) = b := by
        rw [hc1]
        rfl
      rw [huv₀ t ![a, b], hval, mul_comm]
      congr 2
      ext p
      have hi0 : p.val = 0 := fin2_eq_zero_of_ne_one p.val (hc1 ▸ p.property)
      rw [hi0, Matrix.cons_val_zero]
  choose p q hpq using hfact
  let Ψ : (A → F) →ₗ[F] (Fin r → F) :=
    { toFun := fun h t => ∑ b : A, q t b * h b
      map_add' := fun h₁ h₂ => by
        ext t
        simp only [Pi.add_apply, mul_add, sum_add_distrib]
      map_smul' := fun s h => by
        ext t
        sum_ring [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    intro h hh
    funext a
    have hsum1 : ∑ b : A, T ![a, b] * h b = T ![a, a] * h a := by
      rw [Fintype.sum_eq_single a]
      intro b hba
      have hzero : T ![a, b] = 0 := by
        by_contra hne
        have hall := (hdiag ![a, b]).mp hne 0 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hall
        exact hba hall.symm
      rw [hzero, zero_mul]
    have hsum2 : ∑ b : A, T ![a, b] * h b = 0 :=
      calc ∑ b : A, T ![a, b] * h b
          = ∑ b : A, (∑ t : Fin r, p t a * q t b) * h b :=
              sum_congr rfl fun b _ => by
                rw [hT ![a, b]]
                exact congr_arg (· * h b) (sum_congr rfl fun t _ => hpq t a b)
        _ = ∑ t : Fin r, p t a * (∑ b : A, q t b * h b) := by sum_ring
        _ = 0 := sum_eq_zero fun t _ => by
              change p t a * Ψ h t = 0
              rw [congr_fun hh t, Pi.zero_apply, mul_zero]
    have haa_ne : T ![a, a] ≠ 0 := by
      rw [hdiag]
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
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
  let I₀ : Finset (Fin r) := univ.filter fun t => c t = 0
  let I₁ : Finset (Fin r) := univ.filter fun t => c t ≠ 0
  let e₁ : Fin #I₁ ≃ I₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe I₁)).symm
  let c' : Fin #I₁ → Fin (m + 2) := fun s =>
    (c (e₁ s).val).pred (mem_filter.mp (e₁ s).property).right
  have hc'_succ : ∀ s : Fin #I₁, (c' s).succ = c (e₁ s).val := fun s =>
    Fin.succ_pred (c (e₁ s).val) (mem_filter.mp (e₁ s).property).right
  let liftTail : ∀ (s : Fin #I₁) (a : A),
      ({j : Fin (m + 2) // j ≠ c' s} → B) → ({i : Fin (m + 3) // i ≠ c (e₁ s).val} → A) :=
    fun s a z i =>
      if hi0 : i.val = 0 then a
      else (z ⟨i.val.pred hi0, fun hj => i.property
        ((Fin.succ_pred i.val hi0).symm.trans ((congr_arg Fin.succ hj).trans (hc'_succ s)))⟩).val
  let S' : Fin #I₁ → (Fin (m + 2) → B) → F := fun s y =>
    u₀ (e₁ s).val (y (c' s)).val * ∑ a : A, h a * v₀ (e₁ s).val (liftTail s a (fun j => y j.val))
  refine ⟨c', S', fun s => ⟨fun b => u₀ (e₁ s).val b.val,
    fun z => ∑ a : A, h a * v₀ (e₁ s).val (liftTail s a z), fun _ => rfl⟩, fun y => ?_⟩
  have hexp : ∑ a : A, h a * T (Fin.cons a (fun j => (y j).val)) =
      ∑ t : Fin r, ∑ a : A, h a * S t (Fin.cons a (fun j => (y j).val)) := by
    sum_ring [hT]
  dsimp only
  rw [hexp, ← sum_filter_add_sum_filter_not (univ : Finset (Fin r)) (fun t => c t = 0)]
  have hI₀_zero : ∑ t ∈ I₀, ∑ a : A, h a * S t (Fin.cons a (fun j => (y j).val)) = 0 := by
    refine sum_eq_zero fun t ht => ?_
    have hct0 : c t = 0 := (mem_filter.mp ht).right
    let w : {i : Fin (m + 3) // i ≠ c t} → A := fun i => (y (i.val.pred (hct0 ▸ i.property))).val
    have hSt : ∀ a : A, S t (Fin.cons a (fun j => (y j).val)) = u₀ t a * v₀ t w := fun a => by
      have hhead : (Fin.cons a (fun j => (y j).val) : Fin (m + 3) → A) (c t) = a := by
        rw [hct0, Fin.cons_zero]
      rw [huv₀ t, hhead]
      congr 2
      ext p
      have hi_ne0 : p.val ≠ 0 := hct0 ▸ p.property
      change (Fin.cons a (fun j => (y j).val) : Fin (m + 3) → A) p.val = w p
      dsimp only [w]
      conv_lhs => rw [← Fin.succ_pred p.val hi_ne0, Fin.cons_succ]
    calc ∑ a : A, h a * S t (Fin.cons a (fun j => (y j).val))
        = (∑ a : A, u₀ t a * h a) * v₀ t w := by sum_ring [hSt]
      _ = 0 := by rw [hortho t hct0, zero_mul]
  change ∑ t ∈ I₀, _ + ∑ t ∈ I₁, _ = _
  rw [hI₀_zero, zero_add]
  symm
  rw [← sum_attach I₁]
  refine Fintype.sum_equiv e₁ _ _ fun s => ?_
  dsimp only [S']
  rw [mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have hhead : (Fin.cons a (fun j => (y j).val) : Fin (m + 3) → A) (c (e₁ s).val) =
      (y (c' s)).val := by
    rw [← hc'_succ s, Fin.cons_succ]
  rw [huv₀ (e₁ s).val, hhead]
  have hv_eq : v₀ (e₁ s).val (fun i =>
        (Fin.cons a (fun j => (y j).val) : Fin (m + 3) → A) i.val) =
      v₀ (e₁ s).val (liftTail s a (fun j => y j.val)) := by
    congr 1
    ext p
    dsimp only [liftTail]
    split_ifs with hi0
    · rw [hi0, Fin.cons_zero]
    · conv_lhs => rw [← Fin.succ_pred p.val hi0, Fin.cons_succ]
  rw [hv_eq]
  ring

private theorem card_le_of_hasOrderSliceRankLe_diagonal (F : Type*) [Field F] :
    ∀ (m : ℕ) {A : Type u} [Fintype A] {T : (Fin (m + 2) → A) → F}
      (_hdiag : ∀ x : Fin (m + 2) → A, T x ≠ 0 ↔ ∀ i j : Fin (m + 2), x i = x j) {r : ℕ},
      HasOrderSliceRankLe F (m + 2) T r → Fintype.card A ≤ r
  | 0, _, _, _, hdiag, _, hr => card_le_of_hasOrderSliceRankLe_diagonal_two F hdiag hr
  | m + 1, A, _, T, hdiag, r, ⟨c, S, hS, hT⟩ => by
    let _ : DecidableEq F := Classical.decEq F
    let _ : DecidableEq A := Classical.decEq A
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
    change Fintype.card A - #I₀ ≤ #supp at hsupp_ge
    let T' : (Fin (m + 2) → supp) → F := fun y =>
      ∑ a : A, h a * T (Fin.cons a (fun j => (y j).val))
    have hdiag' : ∀ y : Fin (m + 2) → supp, T' y ≠ 0 ↔ ∀ i j : Fin (m + 2), y i = y j := by
      intro y
      constructor
      · intro hne i j
        by_contra hij
        refine hne (sum_eq_zero fun a _ => ?_)
        have hTa : T (Fin.cons a (fun l => (y l).val)) = 0 := by
          by_contra hTne
          have heq := (hdiag _).mp hTne i.succ j.succ
          simp only [Fin.cons_succ] at heq
          exact hij (Subtype.ext heq)
        rw [hTa, mul_zero]
      · intro hall
        let b₀ := y 0
        have hsingle : T' y = h b₀.val * T (Fin.cons b₀.val (fun j => (y j).val)) := by
          dsimp only [T']
          rw [Fintype.sum_eq_single b₀.val]
          intro a ha
          have hTa : T (Fin.cons a (fun j => (y j).val)) = 0 := by
            by_contra hTne
            have heq := (hdiag _).mp hTne 0 (Fin.succ 0)
            simp only [Fin.cons_zero, Fin.cons_succ] at heq
            exact ha heq
          rw [hTa, mul_zero]
        rw [hsingle]
        refine mul_ne_zero (mem_filter.mp b₀.property).right ((hdiag _).mpr fun i j => ?_)
        refine Fin.cases ?_ (fun i' => ?_) i
        · exact Fin.cases rfl
            (fun j' => by simp only [Fin.cons_zero, Fin.cons_succ, b₀, hall 0 j']) j
        · exact Fin.cases (by simp only [Fin.cons_succ, Fin.cons_zero, b₀, hall i' 0])
            (fun j' => by simp only [Fin.cons_succ, hall i' j']) j
    have hcard_B : Fintype.card supp ≤ #I₁ :=
      card_le_of_hasOrderSliceRankLe_diagonal F m hdiag'
        (contract_sliceRank_succ F huv₀ hT hortho_I₀ supp)
    rw [Fintype.card_coe] at hcard_B
    omega

/-- **Tao's (2016) All-Field, All-Arity Diagonal Slice-Rank Theorem:** for every `[Field F]`,
finite type `A` (including `Empty` and `PUnit`), `k ≥ 2`, and hyperdiagonal `T : (Fin k → A) → F`,
`HasOrderSliceRankLe F k T r ↔ Fintype.card A ≤ r`. -/
theorem hasOrderSliceRankLe_diagonal_iff (F : Type*) [Field F] {A : Type u} [Fintype A]
    {k : ℕ} (hk : 2 ≤ k) {T : (Fin k → A) → F}
    (hdiag : ∀ x : Fin k → A, T x ≠ 0 ↔ ∀ i j : Fin k, x i = x j) (r : ℕ) :
    HasOrderSliceRankLe F k T r ↔ Fintype.card A ≤ r := by
  let _ : DecidableEq F := Classical.decEq F
  let _ : DecidableEq A := Classical.decEq A
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  constructor
  · exact card_le_of_hasOrderSliceRankLe_diagonal F m hdiag
  · intro hcard
    refine HasOrderSliceRankLe.mono (by omega : 1 ≤ m + 2) ?_ hcard
    let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
    let u : Fin (Fintype.card A) → A → F := fun t a =>
      if a = e t then T (fun _ => e t) else 0
    let v : Fin (Fintype.card A) → ({i : Fin (m + 2) // i ≠ 0} → A) → F := fun t z =>
      if ∀ i, z i = e t then 1 else 0
    refine ⟨fun _ => 0, fun t x => u t (x 0) * v t (fun i => x i.val),
      fun t => ⟨u t, v t, fun _ => rfl⟩, fun x => ?_⟩
    rw [Fintype.sum_eq_single (e.symm (x 0))]
    · dsimp only [u, v]
      rw [Equiv.apply_symm_apply, ite_eq_left rfl]
      split_ifs with hall
      · rw [mul_one]
        congr 1
        ext j
        by_cases hj0 : j = 0
        · rw [hj0]
        · exact hall ⟨j, hj0⟩
      · rw [mul_zero]
        by_contra hTne
        have heq := (hdiag x).mp hTne
        exact hall fun i => heq i.val 0
    · intro t ht
      dsimp only [u]
      have hne : x 0 ≠ e t := fun hEq => ht (e.symm_apply_eq.mpr hEq).symm
      rw [ite_eq_right hne, zero_mul]

/-- Shared polynomial-method slice-grouping engine: any `k`-tensor `T` expressed as a linear
combination over `S` of pure products `∏ j : Fin k, basis j (lbl ω j) (x j)` whose label tuple
`lbl ω` always hits `M : Finset μ` in at least one coordinate has slice rank at most `k * #M`. -/
private theorem hasOrderSliceRankLe_of_covered_sum {F : Type*} [CommSemiring F] {A : Type u}
    {ι μ : Type*} {k : ℕ} (S : Finset ι) (M : Finset μ)
    (coef : ι → F) (lbl : ι → Fin k → μ) (basis : Fin k → μ → A → F)
    (hcov : ∀ ω ∈ S, ∃ j : Fin k, lbl ω j ∈ M)
    {T : (Fin k → A) → F}
    (hT : ∀ x : Fin k → A, T x = ∑ ω ∈ S, coef ω * ∏ j : Fin k, basis j (lbl ω j) (x j)) :
    HasOrderSliceRankLe F k T (k * #M) := by
  let _ : DecidableEq μ := Classical.decEq μ
  have hne : ∀ ω : S, (univ.filter fun j : Fin k => lbl ω.val j ∈ M).Nonempty := fun ω => by
    obtain ⟨j, hj⟩ := hcov ω.val ω.property
    exact ⟨j, mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  let pick : S → Fin k := fun ω => (univ.filter fun j : Fin k => lbl ω.val j ∈ M).min' (hne ω)
  have hpick_mem : ∀ ω : S, lbl ω.val (pick ω) ∈ M := fun ω =>
    (mem_filter.mp (min'_mem _ (hne ω))).right
  let tag : S → Fin k × M := fun ω => (pick ω, ⟨lbl ω.val (pick ω), hpick_mem ω⟩)
  have hcard : Fintype.card (Fin k × M) = k * #M := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  let e : Fin (k * #M) ≃ Fin k × M := (Fintype.equivFinOfCardEq hcard).symm
  let sliceOf : Fin k × M → (Fin k → A) → F := fun p x =>
    basis p.fst p.snd.val (x p.fst) *
      ∑ ω ∈ S.attach with tag ω = p,
        coef ω.val * ∏ i : {i : Fin k // i ≠ p.fst}, basis i.val (lbl ω.val i.val) (x i.val)
  refine ⟨fun t => (e t).fst, fun t => sliceOf (e t), fun t => ?_, fun x => ?_⟩
  · exact ⟨fun a => basis (e t).fst (e t).snd.val a,
      fun z => ∑ ω ∈ S.attach with tag ω = e t,
        coef ω.val * ∏ i : {i : Fin k // i ≠ (e t).fst}, basis i.val (lbl ω.val i.val) (z i),
      fun _ => rfl⟩
  · rw [hT x, ← sum_attach S]
    have hrew : ∑ t : Fin (k * #M), sliceOf (e t) x = ∑ p : Fin k × M, sliceOf p x :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hrew, ← sum_fiberwise S.attach tag]
    refine sum_congr rfl fun p _ => ?_
    dsimp only [sliceOf]
    rw [mul_sum]
    refine sum_congr rfl fun ω hω => ?_
    have htag : tag ω = p := (mem_filter.mp hω).right
    have hp_fst : pick ω = p.fst := congr_arg Prod.fst htag
    have hp_snd : lbl ω.val (pick ω) = p.snd.val := congr_arg (fun q => q.snd.val) htag
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun j => basis j (lbl ω.val j) (x j)) p.fst,
      ← hp_fst, hp_snd]
    ring

/-! ### 2. BCCGNU tri-colored sum-free & Ellenberg–Gijswijt (2017) cap-set theorems -/

/-- Degree-bounded monomial count `#{α : Fin n → Fin p | 3 * ∑ i, (α i).val ≤ (p - 1) * n}`. -/
@[expose] def lowDegMonomialCount (p n : ℕ) : ℕ :=
  #(univ.filter fun α : Fin n → Fin p => 3 * (∑ i : Fin n, (α i).val) ≤ (p - 1) * n)

private theorem card_powerset_le_eq_sum_choose (n d : ℕ) :
    #(univ.filter fun J : Finset (Fin n) => #J ≤ d) = ∑ j ∈ range (d + 1), n.choose j := by
  have hmaps : ∀ J ∈ univ.filter (fun J : Finset (Fin n) => #J ≤ d), #J ∈ range (d + 1) := by
    intro J hJ
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hJ).right)
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun j hj => ?_
  have hfilter : (univ.filter fun J : Finset (Fin n) => #J ≤ d).filter (fun J => #J = j) =
      powersetCard j (univ : Finset (Fin n)) := by
    ext J
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
    have hjd : j ≤ d := Nat.le_of_lt_succ (mem_range.mp hj)
    exact ⟨fun h => h.right, fun h => ⟨h ▸ hjd, h⟩⟩
  rw [hfilter, card_powersetCard, card_univ, Fintype.card_fin]

/-- Pure-`ℕ` homogenized Cramer bound for `lowDegMonomialCount` cubed. -/
private theorem homog_cramer_cube_le {p n a b : ℕ} (hab : a ≤ b) :
    (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n * lowDegMonomialCount p n ^ 3 ≤
      (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ (3 * n) := by
  let M : Finset (Fin n → Fin p) :=
    univ.filter fun α => 3 * (∑ i : Fin n, (α i).val) ≤ (p - 1) * n
  let wt : (Fin n → Fin p) → ℕ := fun α => ∏ i : Fin n, (a ^ (α i).val * b ^ (p - 1 - (α i).val))
  have hwt_sum : ∑ α : Fin n → Fin p, wt α = (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ n := by
    dsimp only [wt]
    have hps :=
      (Fintype.prod_sum (fun (_ : Fin n) (j : Fin p) => a ^ j.val * b ^ (p - 1 - j.val))).symm
    rw [hps, prod_const, card_univ, Fintype.card_fin]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j => a ^ j * b ^ (p - 1 - j)) p
  have hwt_eq : ∀ α : Fin n → Fin p,
      wt α = a ^ (∑ i : Fin n, (α i).val) * b ^ ((p - 1) * n - ∑ i : Fin n, (α i).val) := by
    intro α
    dsimp only [wt]
    rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
    congr 2
    have hsum_add : (∑ i : Fin n, (p - 1 - (α i).val)) + ∑ i : Fin n, (α i).val = (p - 1) * n := by
      rw [← sum_add_distrib]
      have each_eq : ∀ i : Fin n, p - 1 - (α i).val + (α i).val = p - 1 := fun i => by
        have hi := (α i).isLt
        omega
      simp_rw [each_eq]
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    omega
  have hterm_le : ∀ α ∈ M, ∀ β ∈ M, ∀ γ ∈ M,
      (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n ≤ wt α * wt β * wt γ := by
    intro α hα β hβ γ hγ
    have hαd := (mem_filter.mp hα).right
    have hβd := (mem_filter.mp hβ).right
    have hγd := (mem_filter.mp hγ).right
    set dα := ∑ i : Fin n, (α i).val
    set dβ := ∑ i : Fin n, (β i).val
    set dγ := ∑ i : Fin n, (γ i).val
    have hsK : dα + dβ + dγ ≤ (p - 1) * n := by omega
    rw [hwt_eq α, hwt_eq β, hwt_eq γ]
    have hrhs :
        a ^ dα * b ^ ((p - 1) * n - dα) * (a ^ dβ * b ^ ((p - 1) * n - dβ)) *
          (a ^ dγ * b ^ ((p - 1) * n - dγ)) =
        a ^ (dα + dβ + dγ) * b ^ (3 * ((p - 1) * n) - (dα + dβ + dγ)) := by
      have hexp_b : ((p - 1) * n - dα) + ((p - 1) * n - dβ) + ((p - 1) * n - dγ) =
          3 * ((p - 1) * n) - (dα + dβ + dγ) := by omega
      calc
        a ^ dα * b ^ ((p - 1) * n - dα) * (a ^ dβ * b ^ ((p - 1) * n - dβ)) *
            (a ^ dγ * b ^ ((p - 1) * n - dγ))
            = (a ^ dα * a ^ dβ * a ^ dγ) *
                (b ^ ((p - 1) * n - dα) * b ^ ((p - 1) * n - dβ) *
                  b ^ ((p - 1) * n - dγ)) := by ring
        _ = a ^ (dα + dβ + dγ) * b ^ (3 * ((p - 1) * n) - (dα + dβ + dγ)) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, hexp_b]
    rw [hrhs, mul_pow, ← pow_mul, ← pow_mul, mul_assoc 2 (p - 1) n]
    have ha_pow : a ^ ((p - 1) * n) =
        a ^ (dα + dβ + dγ) * a ^ ((p - 1) * n - (dα + dβ + dγ)) := by
      rw [← pow_add, show dα + dβ + dγ + ((p - 1) * n - (dα + dβ + dγ)) = (p - 1) * n by omega]
    have h2K_eq : 3 * ((p - 1) * n) - (dα + dβ + dγ) =
        ((p - 1) * n - (dα + dβ + dγ)) + 2 * ((p - 1) * n) := by omega
    rw [ha_pow, h2K_eq, pow_add b, mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hab _))
  let tripleWt : (Fin n → Fin p) × (Fin n → Fin p) × (Fin n → Fin p) → ℕ
    | (α, β, γ) => wt α * wt β * wt γ
  calc
    (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n * lowDegMonomialCount p n ^ 3
        = ∑ _p₃ ∈ M ×ˢ (M ×ˢ M), (a ^ (p - 1) * b ^ (2 * (p - 1))) ^ n := by
            rw [sum_const, card_product, card_product, smul_eq_mul]
            dsimp only [lowDegMonomialCount, M]
            ring
    _ ≤ ∑ p₃ ∈ M ×ˢ (M ×ˢ M), tripleWt p₃ := by
          refine sum_le_sum fun p₃ hp₃ => ?_
          rcases p₃ with ⟨α, β, γ⟩
          rcases mem_product.mp hp₃ with ⟨h₁, hp₂⟩
          rcases mem_product.mp hp₂ with ⟨h₂, h₃⟩
          exact hterm_le α h₁ β h₂ γ h₃
    _ ≤ ∑ p₃ ∈ (univ : Finset (Fin n → Fin p)) ×ˢ
          ((univ : Finset (Fin n → Fin p)) ×ˢ (univ : Finset (Fin n → Fin p))),
          tripleWt p₃ :=
          sum_le_sum_of_subset (product_subset_product (filter_subset _ _)
            (product_subset_product (filter_subset _ _) (filter_subset _ _)))
    _ = (∑ α : Fin n → Fin p, wt α) ^ 3 := by
          sum_ring [sum_product, tripleWt, pow_three]
    _ = (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ (3 * n) := by
          rw [hwt_sum, ← pow_mul, mul_comm n 3]

private theorem fin2_val_eq_ite : ∀ x : Fin 2, x.val = if x = 1 then 1 else 0 := by
  decide

private theorem fin2_eq_of_eq_one_iff : ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b := by
  decide

private theorem lowDegMonomialCount_two_eq (n : ℕ) :
    lowDegMonomialCount 2 n = ∑ j ∈ range (n / 3 + 1), n.choose j := by
  rw [← card_powerset_le_eq_sum_choose n (n / 3)]
  dsimp only [lowDegMonomialCount]
  refine card_bij (fun (α : Fin n → Fin 2) _ => univ.filter fun i : Fin n => α i = 1) ?_ ?_ ?_
  · intro α hα
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hdeg := (mem_filter.mp hα).right
    have hsum_eq : ∑ i : Fin n, (α i).val = #(univ.filter fun i : Fin n => α i = 1) := by
      rw [card_filter]
      exact sum_congr rfl fun i _ => fin2_val_eq_ite (α i)
    omega
  · intro α₁ _ α₂ _ hEq
    funext i
    have hmem := Finset.ext_iff.mp hEq i
    simp only [mem_filter, mem_univ, true_and] at hmem
    exact fin2_eq_of_eq_one_iff (α₁ i) (α₂ i) hmem
  · intro J hJ
    refine ⟨fun i => if i ∈ J then 1 else 0, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have hJle := (mem_filter.mp hJ).right
      have hsum_J : ∑ i : Fin n, (if i ∈ J then (1 : Fin 2) else 0).val = #J := by
        calc
          ∑ i : Fin n, (if i ∈ J then (1 : Fin 2) else 0).val
              = ∑ i : Fin n, if i ∈ J then 1 else 0 := by
                  refine sum_congr rfl fun i _ => ?_
                  split_ifs <;> rfl
          _ = #J := by simp only [← card_filter, filter_mem_eq_inter, univ_inter]
      dsimp only
      rw [hsum_J]
      omega
    · ext i
      simp only [mem_filter, mem_univ, true_and, ite_eq_left_iff, zero_ne_one, imp_false, not_not]

private theorem homog_cramer_cube_le_of_eq {p n a b A B : ℕ} (hab : a ≤ b)
    (hA : a ^ (p - 1) * b ^ (2 * (p - 1)) = A)
    (hB : (∑ j ∈ range p, a ^ j * b ^ (p - 1 - j)) ^ 3 = B) :
    A ^ n * lowDegMonomialCount p n ^ 3 ≤ B ^ n := by
  have h := homog_cramer_cube_le (p := p) (n := n) hab
  rwa [hA, pow_mul, hB] at h

private theorem four_pow_mul_sum_choose_cube_le (n : ℕ) :
    4 ^ n * (∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 ≤ 27 ^ n := by
  rw [← lowDegMonomialCount_two_eq]
  exact homog_cramer_cube_le_of_eq (p := 2) (a := 1) (b := 2) (by decide)
    (by decide) (by decide)

private theorem finAppend_inj {α : Type*} {n₁ n₂ : ℕ} {u₁ u₂ : Fin n₁ → α} {v₁ v₂ : Fin n₂ → α}
    (h : Fin.append u₁ v₁ = Fin.append u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  constructor
  · funext j
    simpa only [Fin.append_left] using congr_fun h (Fin.castAdd n₂ j)
  · funext j
    simpa only [Fin.append_right] using congr_fun h (Fin.natAdd n₁ j)

private theorem finAppend_add {R : Type*} [Add R] {n₁ n₂ : ℕ}
    (u₁ u₂ : Fin n₁ → R) (v₁ v₂ : Fin n₂ → R) :
    Fin.append (u₁ + u₂) (v₁ + v₂) = Fin.append u₁ v₁ + Fin.append u₂ v₂ :=
  funext (Fin.addCases (fun _ => by simp only [Fin.append_left, Pi.add_apply])
    (fun _ => by simp only [Fin.append_right, Pi.add_apply]))

private theorem finAppend_nsmul {R : Type*} [AddMonoid R] {n₁ n₂ : ℕ} (c : ℕ)
    (u : Fin n₁ → R) (v : Fin n₂ → R) :
    Fin.append (c • u) (c • v) = c • Fin.append u v :=
  funext (Fin.addCases (fun _ => by simp only [Fin.append_left, Pi.smul_apply])
    (fun _ => by simp only [Fin.append_right, Pi.smul_apply]))

private def prodConcatFinset {R : Type*} [DecidableEq R] {n₁ n₂ : ℕ}
    (A : Finset (Fin n₁ → R)) (B : Finset (Fin n₂ → R)) : Finset (Fin (n₁ + n₂) → R) :=
  (A ×ˢ B).image fun q => Fin.append q.fst q.snd

private theorem card_prodConcatFinset {R : Type*} [DecidableEq R] {n₁ n₂ : ℕ}
    (A : Finset (Fin n₁ → R)) (B : Finset (Fin n₂ → R)) :
    #(prodConcatFinset A B) = #A * #B := by
  dsimp only [prodConcatFinset]
  have hf_inj : Function.Injective
      (fun q : (Fin n₁ → R) × (Fin n₂ → R) => Fin.append q.fst q.snd) := by
    intro q₁ q₂ hEq
    obtain ⟨h₁, h₂⟩ := finAppend_inj hEq
    exact Prod.ext h₁ h₂
  rw [card_image_of_injective _ hf_inj, card_product]

private theorem prodConcatFinset_threeAP_decomp {R : Type*} [DecidableEq R] [AddMonoid R]
    {n₁ n₂ : ℕ} {A : Finset (Fin n₁ → R)} {B : Finset (Fin n₂ → R)}
    {x y z : Fin (n₁ + n₂) → R} (hx : x ∈ prodConcatFinset A B)
    (hy : y ∈ prodConcatFinset A B) (hz : z ∈ prodConcatFinset A B) (hsum : x + y = 2 • z) :
    ∃ qx qy qz : (Fin n₁ → R) × (Fin n₂ → R),
      qx.fst ∈ A ∧ qx.snd ∈ B ∧ qy.fst ∈ A ∧ qy.snd ∈ B ∧ qz.fst ∈ A ∧ qz.snd ∈ B ∧
        x = Fin.append qx.fst qx.snd ∧ y = Fin.append qy.fst qy.snd ∧
        z = Fin.append qz.fst qz.snd ∧
        qx.fst + qy.fst = 2 • qz.fst ∧ qx.snd + qy.snd = 2 • qz.snd := by
  rcases mem_image.mp hx with ⟨qx, hqx, rfl⟩
  rcases mem_image.mp hy with ⟨qy, hqy, rfl⟩
  rcases mem_image.mp hz with ⟨qz, hqz, rfl⟩
  rcases mem_product.mp hqx with ⟨hxA, hxB⟩
  rcases mem_product.mp hqy with ⟨hyA, hyB⟩
  rcases mem_product.mp hqz with ⟨hzA, hzB⟩
  rw [← finAppend_add, ← finAppend_nsmul] at hsum
  obtain ⟨hsum₁, hsum₂⟩ := finAppend_inj hsum
  exact ⟨qx, qy, qz, hxA, hxB, hyA, hyB, hzA, hzB, rfl, rfl, rfl, hsum₁, hsum₂⟩

private theorem zmod_one_sub_pow_eq_ite (p : ℕ) [Fact p.Prime] (x : ZMod p) :
    1 - x ^ (p - 1) = if x = 0 then 1 else 0 := by
  have hp : p.Prime := Fact.out
  have hp1 : p - 1 ≠ 0 := by
    have := hp.two_le
    omega
  split_ifs with hx
  · rw [hx, zero_pow hp1, sub_zero]
  · rw [ZMod.pow_card_sub_one_eq_one hx, sub_self]

private def localFermatCoef (p : ℕ) : Fin p × Fin p × Fin p → ZMod p
  | (u, v, w) =>
    if u.val = 0 ∧ v.val = 0 ∧ w.val = 0 then 1
    else if u.val + v.val + w.val = p - 1 then
      -((((p - 1).choose (u.val + v.val) * (u.val + v.val).choose u.val : ℕ) : ZMod p))
    else 0

private theorem zmod_add3_pow_eq_sum (p : ℕ) [Fact p.Prime] (a b c : ZMod p) :
    (a + b + c) ^ (p - 1) =
      ∑ τ ∈ univ.filter
          (fun τ : Fin p × Fin p × Fin p =>
            match τ with | (u, v, w) => u.val + v.val + w.val = p - 1),
        (match τ with
          | (u, v, w) =>
            ((((p - 1).choose (u.val + v.val) * (u.val + v.val).choose u.val : ℕ) : ZMod p)) *
              (a ^ u.val * b ^ v.val * c ^ w.val)) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [add_pow (a + b) c (p - 1), show p - 1 + 1 = p by omega]
  have hexp_ab : ∑ d ∈ range p,
      (a + b) ^ d * c ^ (p - 1 - d) * (((p - 1).choose d : ℕ) : ZMod p) =
      ∑ d ∈ range p, ∑ e ∈ range (d + 1),
        (((p - 1).choose d : ℕ) : ZMod p) * ((d.choose e : ℕ) : ZMod p) *
          (a ^ e * b ^ (d - e) * c ^ (p - 1 - d)) :=
    sum_congr rfl fun d _ => by
      rw [add_pow a b d, sum_mul, sum_mul]
      exact sum_congr rfl fun _ _ => by ring
  rw [hexp_ab, ← sum_sigma (range p) (fun d => range (d + 1)) (fun p₂ =>
    (((p - 1).choose p₂.fst : ℕ) : ZMod p) * ((p₂.fst.choose p₂.snd : ℕ) : ZMod p) *
      (a ^ p₂.snd * b ^ (p₂.fst - p₂.snd) * c ^ (p - 1 - p₂.fst)))]
  refine sum_bij (fun (p₂ : Σ _d : ℕ, ℕ) hp₂ =>
    (⟨p₂.snd, by
      rcases mem_sigma.mp hp₂ with ⟨hd, he⟩
      have := mem_range.mp hd
      have := mem_range.mp he
      omega⟩,
     ⟨p₂.fst - p₂.snd, by rcases mem_sigma.mp hp₂ with ⟨hd, _⟩; have := mem_range.mp hd; omega⟩,
     ⟨p - 1 - p₂.fst, by omega⟩)) ?_ ?_ ?_ ?_
  · intro p₂ hp₂
    rcases mem_sigma.mp hp₂ with ⟨hd, he⟩
    have _ := mem_range.mp hd
    have _ := mem_range.mp he
    exact mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩
  · intro ⟨d₁, e₁⟩ hp₁ ⟨d₂, e₂⟩ hp₂ hEq
    rcases mem_sigma.mp hp₁ with ⟨hd₁, _⟩
    rcases mem_sigma.mp hp₂ with ⟨hd₂, _⟩
    have hd₁' : d₁ < p := mem_range.mp hd₁
    have hd₂' : d₂ < p := mem_range.mp hd₂
    have h_e : e₁ = e₂ := congr_arg (fun q => match q with | (x, _, _) => x.val) hEq
    have h_d' : p - 1 - d₁ = p - 1 - d₂ :=
      congr_arg (fun q => match q with | (_, _, z) => z.val) hEq
    have h_d : d₁ = d₂ := by omega
    subst h_d h_e
    rfl
  · intro ⟨u, v, w⟩ hτ
    have heq : u.val + v.val + w.val = p - 1 := (mem_filter.mp hτ).right
    refine ⟨⟨u.val + v.val, u.val⟩,
      mem_sigma.mpr ⟨mem_range.mpr (by dsimp only; omega),
        mem_range.mpr (by dsimp only; omega)⟩, ?_⟩
    ext <;> dsimp only <;> omega
  · intro p₂ hp₂
    rcases mem_sigma.mp hp₂ with ⟨_, he⟩
    have _ := mem_range.mp he
    dsimp only
    rw [show p₂.snd + (p₂.fst - p₂.snd) = p₂.fst by omega, Nat.cast_mul]

private theorem zmod_one_sub_add3_pow_eq_sum (p : ℕ) [Fact p.Prime] (a b c : ZMod p) :
    (1 : ZMod p) - (a + b + c) ^ (p - 1) =
      ∑ τ ∈ univ.filter
          (fun τ : Fin p × Fin p × Fin p =>
            match τ with | (u, v, w) => u.val + v.val + w.val ≤ p - 1),
        localFermatCoef p τ *
          (match τ with | (u, v, w) => a ^ u.val * b ^ v.val * c ^ w.val) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let S := univ.filter fun τ : Fin p × Fin p × Fin p =>
    match τ with | (u, v, w) => u.val + v.val + w.val ≤ p - 1
  let τ0 : Fin p × Fin p × Fin p := (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  have h0_val : localFermatCoef p τ0 *
      (match τ0 with | (u, v, w) => a ^ u.val * b ^ v.val * c ^ w.val) = 1 := by
    simp only [localFermatCoef, τ0, and_self, ite_true, pow_zero, mul_one]
  have hτ0_mem : τ0 ∈ S := mem_filter.mpr ⟨mem_univ _, by dsimp only [τ0]; omega⟩
  rw [← add_sum_erase S _ hτ0_mem, h0_val, sub_eq_add_neg, add_left_cancel_iff]
  have hsub : univ.filter
      (fun τ : Fin p × Fin p × Fin p => match τ with | (u, v, w) => u.val + v.val + w.val = p - 1) ⊆
      S.erase τ0 := by
    intro ⟨u, v, w⟩ hτ
    have heq : u.val + v.val + w.val = p - 1 := (mem_filter.mp hτ).right
    refine mem_erase.mpr ⟨fun hEq => ?_, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
    have hu : u.val = 0 := congr_arg (fun q => match q with | (x, _, _) => x.val) hEq
    have hv : v.val = 0 := congr_arg (fun q => match q with | (_, y, _) => y.val) hEq
    have hw : w.val = 0 := congr_arg (fun q => match q with | (_, _, z) => z.val) hEq
    omega
  rw [← sum_subset hsub]
  · rw [zmod_add3_pow_eq_sum p a b c, ← sum_neg_distrib]
    refine sum_congr rfl fun ⟨u, v, w⟩ hτ => ?_
    have heq : u.val + v.val + w.val = p - 1 := (mem_filter.mp hτ).right
    have hnot0 : ¬ (u.val = 0 ∧ v.val = 0 ∧ w.val = 0) := by omega
    simp only [localFermatCoef, hnot0, ite_false, heq, ite_true, neg_mul]
  · intro ⟨u, v, w⟩ hτ hnot
    have hne_eq : u.val + v.val + w.val ≠ p - 1 := fun heq =>
      hnot (mem_filter.mpr ⟨mem_univ _, heq⟩)
    have hne0 : ¬ (u.val = 0 ∧ v.val = 0 ∧ w.val = 0) := by
      rintro ⟨h1, h2, h3⟩
      apply (mem_erase.mp hτ).left
      ext <;> assumption
    simp only [localFermatCoef, hne0, ite_false, hne_eq, zero_mul]

-- Each coefficient may depend on every input label. Group products by
-- a low-degree index together with the corresponding input label.
private theorem tagged_sum_rank {F A H ι μ : Type*} [CommSemiring F] [Fintype H] {k : ℕ}
    (S : Finset ι) (M : Finset μ) (tag : Fin k → A → H)
    (coef : ι → (Fin k → H) → F) (lbl : ι → Fin k → μ) (basis : Fin k → μ → A → F)
    (hcov : ∀ ω ∈ S, ∃ j : Fin k, lbl ω j ∈ M)
    {T : (Fin k → A) → F}
    (hT : ∀ x, T x = ∑ ω ∈ S, coef ω (fun j => tag j (x j)) *
      ∏ j, basis j (lbl ω j) (x j)) :
    HasOrderSliceRankLe F k T (k * #M * Fintype.card H) := by
  classical
  rw [mul_assoc, ← card_univ, ← card_product]
  refine hasOrderSliceRankLe_of_covered_sum (S ×ˢ (univ : Finset (Fin k → H))) _
    (fun w => coef w.1 w.2) (fun w j => (lbl w.1 j, w.2 j))
    (fun j l a => if l.2 = tag j a then basis j l.1 a else 0) ?_ ?_
  · intro w hw
    obtain ⟨j, hj⟩ := hcov w.1 (mem_product.mp hw).1
    exact ⟨j, mem_product.mpr ⟨hj, mem_univ _⟩⟩
  · intro x
    rw [hT, sum_product]
    refine sum_congr rfl fun ω _ => ?_
    rw [sum_eq_single (fun j => tag j (x j))]
    · simp
    · intro b _ hb
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hb
      rw [prod_eq_zero (mem_univ i) (ite_eq_right hi), mul_zero]
    · simp

private def shiftedPowers (p : ℕ) : Finset ((Fin p × Fin p × Fin p) × Fin p) :=
  (univ.filter fun τ : Fin p × Fin p × Fin p =>
    match τ with | (u, v, w) => u.val + v.val + w.val ≤ p - 1) ×ˢ univ

private def shiftedCoef (p : ℕ) (τ : (Fin p × Fin p × Fin p) × Fin p) (d : ZMod p) : ZMod p :=
  localFermatCoef p τ.1 * d ^ (τ.1.2.2.val - τ.2.val) * (τ.1.2.2.val.choose τ.2.val : ℕ)

private theorem shifted_expansion (p : ℕ) [Fact p.Prime] (a b c d : ZMod p) :
    (1 : ZMod p) - (a + b + c + d) ^ (p - 1) =
      ∑ τ ∈ shiftedPowers p, shiftedCoef p τ d *
        (a ^ τ.1.1.val * b ^ τ.1.2.1.val * c ^ min τ.2.val τ.1.2.2.val) := by
  rw [add_assoc, zmod_one_sub_add3_pow_eq_sum, shiftedPowers, sum_product]
  refine sum_congr rfl fun ⟨u, v, w⟩ _ => ?_
  dsimp only [shiftedCoef]
  rw [add_pow, mul_sum, mul_sum]
  let f (i : ℕ) := localFermatCoef p (u, v, w) * d ^ (w.val - i) * (w.val.choose i : ℕ) *
    (a ^ u.val * b ^ v.val * c ^ min i w.val)
  rw [Fin.sum_univ_eq_sum_range f]
  rw [← sum_subset (range_mono w.isLt)]
  · refine sum_congr rfl fun i hi => ?_
    dsimp only [f]
    rw [min_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
    ring
  · intro i _ hi
    have h := Nat.choose_eq_zero_of_lt (show w.val < i by simp only [mem_range] at hi; omega)
    simp [f, h]

/-- A labelled slice-rank bound for tricolored families with a shift depending
on the labels. Both the admissibility test and the shift may be arbitrary.
This original variant permits carries from any section of a quotient map. -/
theorem card_tricoloredSumFree_shift_le_lowDeg (p : ℕ) [Fact p.Prime] {n m : ℕ}
    {H : Type*} [Fintype H]
    (x y z : Fin m → Fin n → ZMod p) (X Y Z : Fin m → H)
    (ok : H → H → H → Prop) (c : H → H → H → Fin n → ZMod p)
    (hdiag : ∀ i j k : Fin m, x i + y j + z k + c (X i) (Y j) (Z k) = 0 ∧
      ok (X i) (Y j) (Z k) ↔ i = j ∧ j = k) :
    m ≤ 3 * lowDegMonomialCount p n * Fintype.card H := by
  classical
  let tag : Fin 3 → Fin m → H := ![X, Y, Z]
  let g (a : Fin 3 → H) : ZMod p := if ok (a 0) (a 1) (a 2) then 1 else 0
  let T (f : Fin 3 → Fin m) : ZMod p :=
    (∏ l : Fin n, (1 - (x (f 0) l + y (f 1) l + z (f 2) l +
      c (X (f 0)) (Y (f 1)) (Z (f 2)) l) ^ (p - 1))) * g (fun i => tag i (f i))
  have hT_diag : ∀ f : Fin 3 → Fin m, T f ≠ 0 ↔ ∀ i j : Fin 3, f i = f j := by
    intro f
    unfold T
    rw [mul_ne_zero_iff, prod_ne_zero_iff]
    change _ ∧ (if ok (X (f 0)) (Y (f 1)) (Z (f 2)) then (1 : ZMod p) else 0) ≠ 0 ↔ _
    simp only [zmod_one_sub_pow_eq_ite p, mem_univ, forall_true_left, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    have h := hdiag (f 0) (f 1) (f 2)
    simp only [funext_iff, Pi.add_apply, Pi.zero_apply] at h
    rw [h]
    constructor
    · rintro ⟨h₁, h₂⟩ i j
      fin_cases i <;> fin_cases j <;> simp [h₁, h₂]
    · exact fun h => ⟨h 0 1, h 1 2⟩
  let S := Fintype.piFinset fun _ : Fin n => shiftedPowers p
  let M := univ.filter fun α : Fin n → Fin p => 3 * (∑ l : Fin n, (α l).val) ≤ (p - 1) * n
  let lbl (ω : Fin n → (Fin p × Fin p × Fin p) × Fin p) : Fin 3 → Fin n → Fin p :=
    ![fun l => (ω l).1.1, fun l => (ω l).1.2.1, fun l => min (ω l).2 (ω l).1.2.2]
  let basis (j : Fin 3) (α : Fin n → Fin p) (i : Fin m) : ZMod p :=
    ∏ l : Fin n, ![x, y, z] j i l ^ (α l).val
  have hcov : ∀ ω ∈ S, ∃ j : Fin 3, lbl ω j ∈ M := by
    intro ω hω
    have hsum_le : (∑ l : Fin n, (lbl ω 0 l).val) + (∑ l : Fin n, (lbl ω 1 l).val) +
        (∑ l : Fin n, (lbl ω 2 l).val) ≤ (p - 1) * n := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine le_trans (sum_le_sum (g := fun _ => p - 1) ?_) (by simp [mul_comm])
      intro l _
      have h := (mem_filter.mp (mem_product.mp (Fintype.mem_piFinset.mp hω l)).1).2
      exact (Nat.add_le_add_left (Nat.min_le_right _ _) _).trans h
    by_cases h0 : 3 * (∑ l : Fin n, (lbl ω 0 l).val) ≤ (p - 1) * n
    · exact ⟨0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
    · by_cases h1 : 3 * (∑ l : Fin n, (lbl ω 1 l).val) ≤ (p - 1) * n
      · exact ⟨1, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
      · exact ⟨2, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  let coef (ω : Fin n → (Fin p × Fin p × Fin p) × Fin p) (a : Fin 3 → H) :=
    (∏ l : Fin n, shiftedCoef p (ω l) (c (a 0) (a 1) (a 2) l)) * g a
  have hsr : HasOrderSliceRankLe (ZMod p) 3 T (3 * #M * Fintype.card H) := by
    refine tagged_sum_rank S M tag coef lbl basis hcov fun f => ?_
    dsimp only [T]
    simp_rw [shifted_expansion p]
    rw [prod_univ_sum, sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    rw [prod_mul_distrib, Fin.prod_univ_three, mul_right_comm]
    unfold basis coef
    congr 1
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    rfl
  have hle := (hasOrderSliceRankLe_diagonal_iff (ZMod p) (by decide : 2 ≤ 3) hT_diag _).mp hsr
  simpa only [Fintype.card_fin, lowDegMonomialCount, M] using hle

/-- Helper for the mixed pair-sumset bound, after
[BlasiakChurchCohnGrochowNaslundSawinUmans2017, Theorem 4.14]. This proves the
prime-field slice step with a label factor, leaving the prime-power case and
the real exponential estimate to the source. Splitting each slice on a label
requires only addition and zero on the label type. -/
theorem card_tricoloredSumFree_prod_le_lowDeg (p : ℕ) [Fact p.Prime] {n m : ℕ}
    {H : Type*} [Fintype H] [Add H] [Zero H]
    (x y z : Fin m → Fin n → ZMod p) (X Y Z : Fin m → H)
    (hdiag : ∀ i j k : Fin m, x i + y j + z k = 0 ∧ X i + Y j + Z k = 0 ↔ i = j ∧ j = k) :
    m ≤ 3 * lowDegMonomialCount p n * Fintype.card H := by
  exact card_tricoloredSumFree_shift_le_lowDeg p x y z X Y Z (fun a b c => a + b + c = 0)
    (fun _ _ _ => 0) (by simpa using hdiag)

/-- **Blasiak–Church–Cohn–Grochow–Naslund–Sawin–Umans (2017) All-Prime Tri-Colored Sum-Free
Theorem** (covering every prime `p ≥ 2`, including `p = 2`, and all `n, m : ℕ`). -/
theorem card_tricoloredSumFree_le_lowDeg (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (x y z : Fin m → Fin n → ZMod p)
    (hdiag : ∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) :
    m ≤ 3 * lowDegMonomialCount p n := by
  simpa using card_tricoloredSumFree_prod_le_lowDeg p x y z (fun _ => (0 : ZMod 1))
    (fun _ => 0) (fun _ => 0) (by simpa using hdiag)

/-- Over `ZMod 3`, Mathlib's `ThreeAPFree` is equivalent to `x + y + z = 0 → x = y ∧ y = z`. -/
theorem threeAPFree_zmod3_iff {n : ℕ} (A : Set (Fin n → ZMod 3)) :
    ThreeAPFree A ↔ ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y ∧ y = z := by
  have hchar : (3 : ZMod 3) = 0 := rfl
  have heq : ∀ x y z : Fin n → ZMod 3, x + y = z + z ↔ x + y + z = 0 := by
    intro x y z
    constructor <;> intro h <;> funext i
    · have hi : x i + y i = z i + z i := by
        simpa only [Pi.add_apply] using congr_fun h i
      simp only [Pi.add_apply, Pi.zero_apply]
      calc
        x i + y i + z i = z i + z i + z i := by rw [hi]
        _ = 3 * z i := by ring
        _ = 0 := by rw [hchar, zero_mul]
    · have hi : x i + y i + z i = 0 := by
        simpa only [Pi.add_apply, Pi.zero_apply] using congr_fun h i
      simp only [Pi.add_apply]
      calc
        x i + y i = (x i + y i + z i) + (z i + z i) - 3 * z i := by ring
        _ = z i + z i := by rw [hi, hchar, zero_add, zero_mul, sub_zero]
  constructor
  · intro hA x hx y hy z hz hsum
    have hxz : x = z := hA hx hz hy ((heq x y z).mpr hsum)
    have hzy : z = y := hA.eq_right hx hz hy ((heq x y z).mpr hsum)
    exact ⟨hxz.trans hzy, hzy.symm⟩
  · intro hA a ha b hb c hc hsum
    obtain ⟨hac, hcb⟩ := hA a ha c hc b hb ((heq a c b).mp hsum)
    exact hac.trans hcb

/-- **Ellenberg–Gijswijt (2017) Cap-Set Theorem** for every odd prime `p` (`p ≠ 2`) and `n : ℕ`,
stated on Mathlib's `ThreeAPFree`. -/
theorem card_threeAPFree_le_lowDeg (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {n : ℕ}
    {A : Finset (Fin n → ZMod p)} (hA : ThreeAPFree (A : Set (Fin n → ZMod p))) :
    #A ≤ 3 * lowDegMonomialCount p n := by
  have hp_odd : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h20)
    have hp_prime : p.Prime := Fact.out
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have h2p : 2 ≤ p := hp_prime.two_le
    omega
  let e : Fin #A ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  refine card_tricoloredSumFree_le_lowDeg p
    (fun i => (2 : ZMod p)⁻¹ • (e i).val)
    (fun i => (2 : ZMod p)⁻¹ • (e i).val)
    (fun i => -(e i).val) fun i j k => ?_
  constructor
  · intro hsum
    have hxy : (e i).val + (e j).val = (e k).val + (e k).val := by
      funext l
      have hl : (2 : ZMod p)⁻¹ * (e i).val l + (2 : ZMod p)⁻¹ * (e j).val l + -((e k).val l) = 0 :=
        by simpa only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul] using
          congr_fun hsum l
      simp only [Pi.add_apply]
      calc
        (e i).val l + (e j).val l
            = 2 * ((2 : ZMod p)⁻¹ * ((e i).val l + (e j).val l)) := by
                rw [mul_inv_cancel_left₀ hp_odd]
        _ = 2 * (((2 : ZMod p)⁻¹ * (e i).val l + (2 : ZMod p)⁻¹ * (e j).val l + -((e k).val l)) +
              (e k).val l) := by ring
        _ = (e k).val l + (e k).val l := by rw [hl, zero_add]; ring
    have hik : (e i).val = (e k).val :=
      hA (mem_coe.mpr (e i).property) (mem_coe.mpr (e k).property) (mem_coe.mpr (e j).property) hxy
    have hkj : (e k).val = (e j).val :=
      hA.eq_right (mem_coe.mpr (e i).property) (mem_coe.mpr (e k).property)
        (mem_coe.mpr (e j).property) hxy
    exact ⟨e.injective (Subtype.ext (hik.trans hkj)), e.injective (Subtype.ext hkj.symm)⟩
  · rintro ⟨rfl, rfl⟩
    funext l
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
    calc
      (2 : ZMod p)⁻¹ * (e i).val l + (2 : ZMod p)⁻¹ * (e i).val l + -((e i).val l)
          = ((2 : ZMod p) * (2 : ZMod p)⁻¹) * (e i).val l - (e i).val l := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hp_odd, one_mul, sub_self]

/-- **Division-free rational Ellenberg–Gijswijt bound on `(ZMod 3)^n`:**
`5625 ^ n * #A ^ 3 ≤ 27 * 117649 ^ n` (`117649 / 5625 ≈ 20.9154 < 27`, effective base
`(117649 / 5625)^(1/3) ≈ 2.7552 < 3`). -/
theorem card_threeAPFree_zmod3_cube_le {n : ℕ} {A : Finset (Fin n → ZMod 3)}
    (hA : ThreeAPFree (A : Set (Fin n → ZMod 3))) :
    5625 ^ n * #A ^ 3 ≤ 27 * 117649 ^ n := by
  have hle : #A ≤ 3 * lowDegMonomialCount 3 n := card_threeAPFree_le_lowDeg 3 (by decide) hA
  have hcube : #A ^ 3 ≤ 27 * lowDegMonomialCount 3 n ^ 3 :=
    (Nat.pow_le_pow_left hle 3).trans_eq (by ring)
  have hcram : 5625 ^ n * lowDegMonomialCount 3 n ^ 3 ≤ 117649 ^ n :=
    homog_cramer_cube_le_of_eq (p := 3) (a := 3) (b := 5) (by decide)
      (by decide) (by decide)
  calc 5625 ^ n * #A ^ 3
      ≤ 5625 ^ n * (27 * lowDegMonomialCount 3 n ^ 3) := Nat.mul_le_mul_left _ hcube
    _ = 27 * (5625 ^ n * lowDegMonomialCount 3 n ^ 3) := by ring
    _ ≤ 27 * 117649 ^ n := Nat.mul_le_mul_left 27 hcram

/-- Explicit Cramer numerator at `r = (2 * p - 1) / (2 * p)` for all-odd-prime cap-set saving. -/
private def capSetCramerNum (p : ℕ) : ℕ :=
  ∑ j ∈ range p, (2 * p - 1) ^ (3 * j) * (2 * p) ^ (3 * (p - 1 - j))

/-- Explicit Cramer denominator `(2 * p - 1) ^ (p - 1) * (2 * p) ^ (2 * (p - 1))`. -/
private def capSetCramerDen (p : ℕ) : ℕ :=
  (2 * p - 1) ^ (p - 1) * (2 * p) ^ (2 * (p - 1))

-- Reversing the weights preserves the sum and increases the denominator
-- when the larger weight moves to the second position.
private theorem weight_le (p n u v : ℕ) :
    (u ^ (p - 1) * v ^ (2 * (p - 1))) ^ n * lowDegMonomialCount p n ^ 3 ≤
      (∑ j ∈ range p, u ^ j * v ^ (p - 1 - j)) ^ (3 * n) := by
  rcases le_total u v with h | h
  · exact homog_cramer_cube_le h
  rw [← sum_range_reflect]
  have he : (∑ j ∈ range p, u ^ (p - 1 - j) * v ^ (p - 1 - (p - 1 - j))) =
      ∑ j ∈ range p, v ^ j * u ^ (p - 1 - j) := by
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.sub_sub_self (show j ≤ p - 1 by have := mem_range.mp hj; omega), mul_comm]
  rw [he]
  refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ?_ n)) (homog_cramer_cube_le h)
  rw [two_mul, pow_add, pow_add]
  nlinarith only [Nat.mul_le_mul_left (u ^ (p - 1) * v ^ (p - 1)) (Nat.pow_le_pow_left h (p - 1))]

/-- An integer weight certificate for a rational monomial-count exponent. -/
theorem lowDegMonomialCount_pow_le_of_weight {p u v a e : ℕ} (hu : 0 < u)
    (h : (∑ j ∈ range p, u ^ j * v ^ (p - 1 - j)) ^ (3 * e) ≤
      (u ^ (p - 1) * v ^ (2 * (p - 1))) ^ e * p ^ (3 * a)) (n : ℕ) :
    lowDegMonomialCount p n ^ e ≤ (p ^ n) ^ a := by
  have hp : 0 < (u ^ (p - 1) * v ^ (2 * (p - 1))) ^ e := by
    by_cases h1 : p ≤ 1
    · simp [Nat.sub_eq_zero_of_le h1]
    have hn := single_le_sum (f := fun j => u ^ j * v ^ (p - 1 - j))
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (show p - 1 < p by omega))
    exact Nat.pos_of_mul_pos_right ((Nat.pow_pos (n := 3 * e)
      (lt_of_lt_of_le (by simp only [tsub_self, pow_zero, mul_one]; positivity) hn)).trans_le h)
  have H := Nat.pow_le_pow_left (weight_le p n u v) e
  rw [mul_pow, pow_right_comm _ n, pow_right_comm _ 3, ← pow_mul _ (3 * n),
    show 3 * n * e = 3 * e * n by ring, pow_mul _ (3 * e)] at H
  have H' := H.trans (Nat.pow_le_pow_left h n)
  rw [mul_pow _ (p ^ (3 * a)), pow_right_comm p, mul_comm 3 a, pow_mul _ a 3] at H'
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left H' (by positivity))

private theorem capSetCramerDen_pow_mul_lowDeg_le (p n : ℕ) :
    capSetCramerDen p ^ n * lowDegMonomialCount p n ≤ capSetCramerNum p ^ n := by
  have h := weight_le p n ((2 * p - 1) ^ 3) ((2 * p) ^ 3)
  rw [← Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0), mul_pow, pow_right_comm _ n,
    pow_right_comm (capSetCramerNum p) n, ← pow_mul (capSetCramerNum p)]
  unfold capSetCramerDen capSetCramerNum
  rw [mul_pow, pow_right_comm _ (p - 1), pow_right_comm _ (2 * (p - 1))]
  simpa only [← pow_mul] using h

private theorem cramer_ratio_pow_bounds {p : ℕ} (hp9 : 9 ≤ p) (hodd : p % 2 = 1) :
    let r : ℚ := (2 * (p : ℚ) - 1) / (2 * (p : ℚ))
    0 ≤ r ∧ (49 / 64 : ℚ) ^ 2 * (1 + 1 / (2 * (p : ℚ))) ≤ r ^ (p - 1) ∧
      (49 / 64 : ℚ) ^ 6 * (1 - 9 / (4 * (p : ℚ) ^ 2)) ≤ r ^ (3 * p) := by
  intro r
  set pQ : ℚ := (p : ℚ)
  have hpQ_ne : pQ ≠ 0 := by positivity
  have h2p_pos : 0 < 2 * pQ := by positivity
  have hp9Q : (9 : ℚ) ≤ pQ := by
    dsimp only [pQ]
    exact_mod_cast hp9
  have hr_eq : r = 1 - 1 / (2 * pQ) := by dsimp only [r]; field_simp [hpQ_ne]; ring
  have hr0 : 0 ≤ r := div_nonneg (by linarith only [hp9Q]) h2p_pos.le
  have hneg2 : (-2 : ℚ) ≤ -(1 / (2 * pQ)) := by
    have : 1 / (2 * pQ) ≤ 1 := (div_le_iff₀ h2p_pos).mpr (by linarith only [hp9Q])
    linarith only [this]
  let m : ℕ := (p - 1) / 2
  have hpm : p = 2 * m + 1 := by omega
  let b : ℕ := m / 2
  let c : ℕ := m - b
  have hbc_sum : b + c = m := by omega
  have hbc_prod : m ^ 2 ≤ 4 * (b * c) + 1 := by
    rcases (by omega : m = 2 * b ∨ m = 2 * b + 1) with hm | hm
    · rw [hm, show c = b by omega]
      ring_nf
      omega
    · rw [hm, show c = b + 1 by omega]
      ring_nf
      omega
  have hbern : ∀ k : ℕ, 1 - (k : ℚ) / (2 * pQ) ≤ r ^ k := fun k => by
    simpa only [mul_neg, mul_one_div, ← sub_eq_add_neg, ← hr_eq] using one_add_mul_le_pow hneg2 k
  have hrm : (49 / 64 : ℚ) * (1 + 1 / (4 * pQ)) ≤ r ^ m := by
    have hrc_nn : 0 ≤ 1 - (c : ℚ) / (2 * pQ) := by
      rw [sub_nonneg, div_le_iff₀ h2p_pos, one_mul]
      dsimp only [pQ]
      exact_mod_cast (show c ≤ 2 * p by omega)
    have hm_mul : (1 - (b : ℚ) / (2 * pQ)) * (1 - (c : ℚ) / (2 * pQ)) ≤ r ^ m := by
      rw [← hbc_sum, pow_add]
      exact mul_le_mul (hbern b) (hbern c) hrc_nn (pow_nonneg hr0 b)
    refine le_trans ?_ hm_mul
    have hbcQ : ((m : ℚ) ^ 2 - 1) ≤ 4 * ((b : ℚ) * (c : ℚ)) := by
      have h : ((m ^ 2 : ℕ) : ℚ) ≤ ((4 * (b * c) + 1 : ℕ) : ℚ) := by exact_mod_cast hbc_prod
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
      exact sub_le_iff_le_add.mpr h
    have hc_eq : (c : ℚ) = (m : ℚ) - (b : ℚ) := by
      have h : ((b + c : ℕ) : ℚ) = (m : ℚ) := by exact_mod_cast hbc_sum
      rw [Nat.cast_add] at h
      exact eq_sub_of_add_eq' h
    have hpQ_m : pQ = 2 * (m : ℚ) + 1 := by
      dsimp only [pQ]
      exact_mod_cast hpm
    rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_right ?_ (by positivity : (0 : ℚ) < 256 * pQ ^ 2)
    have hid : 256 * pQ ^ 2 *
        ((1 - (b : ℚ) / (2 * pQ)) * (1 - (c : ℚ) / (2 * pQ)) -
          (49 / 64 : ℚ) * (1 + 1 / (4 * pQ))) =
        16 * (4 * ((b : ℚ) * (c : ℚ)) - ((m : ℚ) ^ 2 - 1)) + (7 * pQ - 12) := by
      field_simp [hpQ_ne]
      rw [hc_eq, hpQ_m]
      ring
    rw [hid]
    linarith only [hp9Q, hbcQ]
  have hrp1 : (49 / 64 : ℚ) ^ 2 * (1 + 1 / (2 * pQ)) ≤ r ^ (p - 1) := by
    rw [show p - 1 = 2 * m by omega, pow_mul']
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hrm 2)
    have hdiff : ((49 / 64 : ℚ) * (1 + 1 / (4 * pQ))) ^ 2 -
        (49 / 64 : ℚ) ^ 2 * (1 + 1 / (2 * pQ)) = (49 / 64 : ℚ) ^ 2 * (1 / (4 * pQ)) ^ 2 := by ring
    exact sub_nonneg.mp (hdiff ▸ by positivity)
  have hr3p1 : (49 / 64 : ℚ) ^ 6 * (1 + 3 / (2 * pQ)) ≤ r ^ (3 * (p - 1)) := by
    rw [mul_comm 3 (p - 1), pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hrp1 3)
    set u : ℚ := 1 / (2 * pQ)
    have hdiff : ((49 / 64 : ℚ) ^ 2 * (1 + u)) ^ 3 - (49 / 64 : ℚ) ^ 6 * (1 + 3 * u) =
        (49 / 64 : ℚ) ^ 6 * (3 * u ^ 2 + u ^ 3) := by ring
    have hrem : 0 ≤ (49 / 64 : ℚ) ^ 6 * (3 * u ^ 2 + u ^ 3) := by positivity
    rw [show 3 / (2 * pQ) = 3 * u by dsimp only [u]; ring]
    exact sub_nonneg.mp (hdiff ▸ hrem)
  have hr3_nn : 0 ≤ 1 - 3 / (2 * pQ) := by
    rw [sub_nonneg, div_le_iff₀ h2p_pos, one_mul]
    dsimp only [pQ]
    exact_mod_cast (show 3 ≤ 2 * p by omega)
  refine ⟨hr0, hrp1, ?_⟩
  rw [show 3 * p = 3 * (p - 1) + 3 by omega, pow_add]
  have hmul := mul_le_mul hr3p1 (by simpa only [Nat.cast_ofNat] using hbern 3) hr3_nn
    (pow_nonneg hr0 (3 * (p - 1)))
  refine le_trans ?_ hmul
  have hid : (49 / 64 : ℚ) ^ 6 * (1 + 3 / (2 * pQ)) * (1 - 3 / (2 * pQ)) =
      (49 / 64 : ℚ) ^ 6 * (1 - 9 / (4 * pQ ^ 2)) := by
    field_simp
    ring
  exact hid.symm.le

private theorem capSetCramerNum_ratio_le {p : ℕ} (hp3 : 3 ≤ p) (hodd : p % 2 = 1) :
    25 * capSetCramerNum p ≤ 23 * p * capSetCramerDen p := by
  by_cases hp9 : p < 9
  · rcases (by omega : p = 3 ∨ p = 5 ∨ p = 7) with rfl | rfl | rfl <;> decide
  push Not at hp9
  set pQ : ℚ := (p : ℚ)
  have hpQ_ne : pQ ≠ 0 := by positivity
  let r : ℚ := (2 * pQ - 1) / (2 * pQ)
  obtain ⟨hr0, hrp1, hr3p⟩ := cramer_ratio_pow_bounds hp9 hodd
  have hp_1mr3 : pQ * (1 - r ^ 3) = (12 * pQ ^ 2 - 6 * pQ + 1) / (8 * pQ ^ 2) := by
    dsimp only [r]
    field_simp [hpQ_ne]
    ring
  have hp_1mr3_nn : 0 ≤ pQ * (1 - r ^ 3) := by
    rw [hp_1mr3]
    have hp9Q : (9 : ℚ) ≤ pQ := by
      dsimp only [pQ]
      exact_mod_cast hp9
    exact div_nonneg (by nlinarith only [hp9Q]) (by positivity)
  have hmain_rat : 25 * (1 - r ^ (3 * p)) ≤ 23 * pQ * (1 - r ^ 3) * r ^ (p - 1) := by
    have hrhs : 23 * ((12 * pQ ^ 2 - 6 * pQ + 1) / (8 * pQ ^ 2)) *
        ((49 / 64 : ℚ) ^ 2 * (1 + 1 / (2 * pQ))) ≤ 23 * pQ * (1 - r ^ 3) * r ^ (p - 1) := by
      calc _ = 23 * (pQ * (1 - r ^ 3)) * ((49 / 64 : ℚ) ^ 2 * (1 + 1 / (2 * pQ))) := by rw [hp_1mr3]
        _ ≤ 23 * (pQ * (1 - r ^ 3)) * r ^ (p - 1) := mul_le_mul_of_nonneg_left hrp1 (by positivity)
        _ = 23 * pQ * (1 - r ^ 3) * r ^ (p - 1) := by ring
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left hr3p 1) (by positivity)).trans
      (le_trans ?_ hrhs)
    obtain ⟨t, hpt⟩ : ∃ t : ℕ, p = 9 + t := ⟨p - 9, by omega⟩
    have hpQ_t : pQ = 9 + (t : ℚ) := by
      dsimp only [pQ]
      exact_mod_cast hpt
    rw [← sub_nonneg]
    refine nonneg_of_mul_nonneg_right ?_ (by positivity : (0 : ℚ) < 274877906944 * pQ ^ 3)
    have hcubic : (274877906944 : ℚ) * pQ ^ 3 *
        (23 * ((12 * pQ ^ 2 - 6 * pQ + 1) / (8 * pQ ^ 2)) *
            ((49 / 64 : ℚ) ^ 2 * (1 + 1 / (2 * pQ))) -
          25 * (1 - (49 / 64 : ℚ) ^ 6 * (1 - 9 / (4 * pQ ^ 2)))) =
        71110241508 * (t : ℚ) ^ 3 + 1919976520716 * (t : ℚ) ^ 2 +
          13239010867051 * (t : ℚ) + 15703987734587 := by
      field_simp [hpQ_ne]
      rw [hpQ_t]
      ring
    rw [hcubic]
    positivity
  have h1mr3_pos : 0 < 1 - r ^ 3 := by
    have hr_lt1 : r < 1 := by
      rw [show r = 1 - 1 / (2 * pQ) by dsimp only [r]; field_simp [hpQ_ne]]
      exact sub_lt_self 1 (by positivity)
    exact sub_pos.mpr (pow_lt_one₀ hr0 hr_lt1 (by decide : 3 ≠ 0))
  have hsum_le : 25 * (∑ j ∈ range p, (r ^ 3) ^ j) ≤ 23 * pQ * r ^ (p - 1) := by
    refine le_of_mul_le_mul_left ?_ h1mr3_pos
    have hgeom : (1 - r ^ 3) * (∑ j ∈ range p, (r ^ 3) ^ j) = 1 - r ^ (3 * p) := by
      have hg := mul_geom_sum (r ^ 3) p
      rw [← pow_mul] at hg
      rw [← neg_sub (r ^ 3), neg_mul, hg, neg_sub]
    calc (1 - r ^ 3) * (25 * ∑ j ∈ range p, (r ^ 3) ^ j)
        = 25 * (1 - r ^ (3 * p)) := by rw [← hgeom]; ring
      _ ≤ 23 * pQ * (1 - r ^ 3) * r ^ (p - 1) := hmain_rat
      _ = (1 - r ^ 3) * (23 * pQ * r ^ (p - 1)) := by ring
  have h2p1_cast : ((2 * p - 1 : ℕ) : ℚ) = 2 * pQ - 1 := by
    dsimp only [pQ]
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hnum_Q : (2 * pQ) ^ (3 * (p - 1)) * (∑ j ∈ range p, (r ^ 3) ^ j) =
      (capSetCramerNum p : ℚ) := by
    dsimp only [capSetCramerNum, r]
    rw [mul_sum, Nat.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [← pow_mul, div_pow, show 3 * (p - 1) = 3 * j + 3 * (p - 1 - j) by omega, pow_add (2 * pQ),
      mul_comm ((2 * pQ) ^ (3 * j)), mul_assoc, mul_div_cancel₀ _ (by positivity)]
    push_cast
    rw [h2p1_cast]
    ring
  have hden_Q : (2 * pQ) ^ (3 * (p - 1)) * r ^ (p - 1) = (capSetCramerDen p : ℚ) := by
    dsimp only [capSetCramerDen, r]
    rw [div_pow, show 3 * (p - 1) = (p - 1) + 2 * (p - 1) by omega, pow_add (2 * pQ),
      mul_comm ((2 * pQ) ^ (p - 1)), mul_assoc, mul_div_cancel₀ _ (by positivity)]
    push_cast
    rw [h2p1_cast]
    ring
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (2 * pQ) ^ (3 * (p - 1)))
  have hscaled : ((25 * capSetCramerNum p : ℕ) : ℚ) ≤ ((23 * p * capSetCramerDen p : ℕ) : ℚ) := by
    push_cast
    calc 25 * (capSetCramerNum p : ℚ)
        = (2 * pQ) ^ (3 * (p - 1)) * (25 * ∑ j ∈ range p, (r ^ 3) ^ j) := by rw [← hnum_Q]; ring
      _ ≤ (2 * pQ) ^ (3 * (p - 1)) * (23 * pQ * r ^ (p - 1)) := hmul
      _ = 23 * (p : ℚ) * (capSetCramerDen p : ℚ) := by rw [← hden_Q]; dsimp only [pQ]; ring
  exact Nat.cast_le.mp hscaled

/-- Explicit rational Cramer bounds for every odd integer `p ≥ 3`: positive denominator, uniform
`25 * capSetCramerNum p ≤ 23 * p * capSetCramerDen p`, and exact degree-generating inequality
`capSetCramerDen p ^ n * lowDegMonomialCount p n ≤ capSetCramerNum p ^ n`. -/
private theorem capSetCramerNum_mul_le {p : ℕ} (hp3 : 3 ≤ p) (hodd : p % 2 = 1) :
    1 ≤ capSetCramerDen p ∧ 25 * capSetCramerNum p ≤ 23 * p * capSetCramerDen p ∧
      ∀ n : ℕ, capSetCramerDen p ^ n * lowDegMonomialCount p n ≤ capSetCramerNum p ^ n :=
  ⟨Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega)),
    capSetCramerNum_ratio_le hp3 hodd, capSetCramerDen_pow_mul_lowDeg_le p⟩

private theorem odd_prime_lowDeg_pow_le (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (n : ℕ) :
    25 ^ n * lowDegMonomialCount p n ≤ (23 * p) ^ n := by
  have hp_prime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  have hodd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left hp
  obtain ⟨hden, hratio, hcram⟩ := capSetCramerNum_mul_le hp3 hodd
  have hpos : 0 < capSetCramerDen p ^ n := Nat.one_le_pow n _ hden
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc
    capSetCramerDen p ^ n * (25 ^ n * lowDegMonomialCount p n)
        = 25 ^ n * (capSetCramerDen p ^ n * lowDegMonomialCount p n) := by ring
    _ ≤ 25 ^ n * capSetCramerNum p ^ n := Nat.mul_le_mul_left _ (hcram n)
    _ = (25 * capSetCramerNum p) ^ n := (mul_pow _ _ _).symm
    _ ≤ (23 * p * capSetCramerDen p) ^ n := Nat.pow_le_pow_left hratio n
    _ = capSetCramerDen p ^ n * (23 * p) ^ n := by rw [mul_pow, mul_comm]

/-- Uniform monomial-count estimate for every prime, including two. -/
theorem lowDegMonomialCount_pow_le_all_prime (p : ℕ) [Fact p.Prime] (n : ℕ) :
    20 ^ n * lowDegMonomialCount p n ≤ (19 * p) ^ n := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [← Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)]
    have hc := four_pow_mul_sum_choose_cube_le n
    rw [← lowDegMonomialCount_two_eq] at hc
    calc
      (20 ^ n * lowDegMonomialCount 2 n) ^ 3
          = 2000 ^ n * (4 ^ n * lowDegMonomialCount 2 n ^ 3) := by
              rw [mul_pow, pow_right_comm 20 n 3, show 20 ^ 3 = 2000 * 4 by decide, mul_pow]
              ring
      _ ≤ 2000 ^ n * 27 ^ n := Nat.mul_le_mul_left _ hc
      _ = 54000 ^ n := by
            rw [← mul_pow]
            norm_num
      _ ≤ (54872 : ℕ) ^ n := Nat.pow_le_pow_left (by decide) n
      _ = ((19 * 2) ^ n) ^ 3 := by
            rw [pow_right_comm (19 * 2) n 3]
            norm_num
  · have h25 := odd_prime_lowDeg_pow_le p hp2 n
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 25 ^ n)
    calc
      25 ^ n * (20 ^ n * lowDegMonomialCount p n)
          = 20 ^ n * (25 ^ n * lowDegMonomialCount p n) := by ring
      _ ≤ 20 ^ n * (23 * p) ^ n := Nat.mul_le_mul_left _ h25
      _ = (460 * p) ^ n := by rw [← mul_pow]; ring_nf
      _ ≤ (475 * p) ^ n := Nat.pow_le_pow_left (by omega) n
      _ = 25 ^ n * (19 * p) ^ n := by rw [← mul_pow]; ring_nf

/-- **Universal all-prime (`p ≥ 2`, including `p = 2`) zero-`Real` exponential tri-colored saving:**
`20 ^ n * m ≤ 3 * (19 * p) ^ n`. -/
theorem tricoloredSumFree_pow_mul_le_all_prime (p : ℕ) [Fact p.Prime] {n m : ℕ}
    (x y z : Fin m → Fin n → ZMod p)
    (hdiag : ∀ i j k : Fin m, x i + y j + z k = 0 ↔ i = j ∧ j = k) :
    20 ^ n * m ≤ 3 * (19 * p) ^ n := by
  have hm : m ≤ 3 * lowDegMonomialCount p n := card_tricoloredSumFree_le_lowDeg p x y z hdiag
  have h20 := lowDegMonomialCount_pow_le_all_prime p n
  calc
    20 ^ n * m ≤ 20 ^ n * (3 * lowDegMonomialCount p n) := Nat.mul_le_mul_left _ hm
    _ = 3 * (20 ^ n * lowDegMonomialCount p n) := by ring
    _ ≤ 3 * (19 * p) ^ n := Nat.mul_le_mul_left 3 h20

/-- **Universal all-odd-prime (`p ≥ 3`) pure-`ℕ` exponential cap-set bound:**
`25 ^ n * #A ≤ 3 * (23 * p) ^ n`. -/
theorem card_threeAPFree_all_odd_prime_le (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {n : ℕ}
    {A : Finset (Fin n → ZMod p)} (hA : ThreeAPFree (A : Set (Fin n → ZMod p))) :
    25 ^ n * #A ≤ 3 * (23 * p) ^ n := by
  have hle := card_threeAPFree_le_lowDeg p hp hA
  have h25 := odd_prime_lowDeg_pow_le p hp n
  calc
    25 ^ n * #A ≤ 25 ^ n * (3 * lowDegMonomialCount p n) := Nat.mul_le_mul_left _ hle
    _ = 3 * (25 ^ n * lowDegMonomialCount p n) := by ring
    _ ≤ 3 * (23 * p) ^ n := Nat.mul_le_mul_left 3 h25

/-- Coordinate-concatenation product preserves `ThreeAPFree` and multiplies cardinalities. -/
theorem exists_threeAPFree_prodConcat {p n₁ n₂ : ℕ} {A : Finset (Fin n₁ → ZMod p)}
    {B : Finset (Fin n₂ → ZMod p)} (hA : ThreeAPFree (A : Set (Fin n₁ → ZMod p)))
    (hB : ThreeAPFree (B : Set (Fin n₂ → ZMod p))) :
    ∃ C : Finset (Fin (n₁ + n₂) → ZMod p),
      ThreeAPFree (C : Set (Fin (n₁ + n₂) → ZMod p)) ∧ #C = #A * #B := by
  refine ⟨prodConcatFinset A B, fun a ha b hb c hc hsum => ?_, card_prodConcatFinset A B⟩
  have hsum' : a + c = 2 • b := by
    rw [two_nsmul]
    exact hsum
  obtain ⟨qa, qc, qb, haA, haB, hcA, hcB, hbA, hbB, rfl, rfl, rfl, hsum₁, hsum₂⟩ :=
    prodConcatFinset_threeAP_decomp (mem_coe.mp ha) (mem_coe.mp hc) (mem_coe.mp hb) hsum'
  rw [two_nsmul] at hsum₁ hsum₂
  rw [hA (mem_coe.mpr haA) (mem_coe.mpr hbA) (mem_coe.mpr hcA) hsum₁,
    hB (mem_coe.mpr haB) (mem_coe.mpr hbB) (mem_coe.mpr hcB) hsum₂]

/-- **Explicit `20`-element cap set in `AG(4, 3)`** (realizing the maximum cap size `20` established
for `PG(4, 3)` by Pellegrino, 1970): the punctured isotropic cone
`{x : Fin 4 → ZMod 3 | x ≠ 0 ∧ x 0 * x 1 = x 2 ^ 2 + x 3 ^ 2}` of an elliptic quadric. -/
@[expose] def pellegrinoCap4 : Finset (Fin 4 → ZMod 3) :=
  univ.filter fun x => x ≠ 0 ∧ x 0 * x 1 = x 2 ^ 2 + x 3 ^ 2

private def pellegrinoQuad (x : Fin 4 → ZMod 3) : ZMod 3 :=
  x 0 * x 1 - x 2 ^ 2 - x 3 ^ 2

private def pellegrinoBilin (x y : Fin 4 → ZMod 3) : ZMod 3 :=
  x 0 * y 1 + x 1 * y 0 + x 2 * y 2 + x 3 * y 3

private theorem pellegrinoQuad_add (x y : Fin 4 → ZMod 3) :
    pellegrinoQuad (x + y) = pellegrinoQuad x + pellegrinoQuad y + pellegrinoBilin x y := by
  dsimp only [pellegrinoQuad, pellegrinoBilin, Pi.add_apply]
  have hchar : (3 : ZMod 3) = 0 := rfl
  calc
    (x 0 + y 0) * (x 1 + y 1) - (x 2 + y 2) ^ 2 - (x 3 + y 3) ^ 2
        = (x 0 * x 1 - x 2 ^ 2 - x 3 ^ 2) + (y 0 * y 1 - y 2 ^ 2 - y 3 ^ 2) +
            (x 0 * y 1 + x 1 * y 0 + x 2 * y 2 + x 3 * y 3) -
            3 * (x 2 * y 2 + x 3 * y 3) := by ring
    _ = _ := by rw [hchar, zero_mul, sub_zero]

private theorem zmod3_sq_add_sq_eq_zero :
    ∀ a b : ZMod 3, a ^ 2 + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  decide

private theorem zmod3_add_eq_zero_of_ne_zero_ne :
    ∀ c d : ZMod 3, c ≠ 0 → d ≠ 0 → c ≠ d → c + d = 0 := by
  decide

private theorem zmod3_neg_add_self : ∀ a : ZMod 3, -(a + a) = a := by
  decide

private theorem zmod3_neg_add_two_mul : ∀ a : ZMod 3, -(a + 2 * a) = 0 := by
  decide

private theorem zmod3_eq_two_of_ne : ∀ a : ZMod 3, a ≠ 0 → a ≠ 1 → a = 2 := by
  decide

private theorem pellegrinoQuad_tail_zero {w : Fin 4 → ZMod 3}
    (hw0 : w 0 = 0) (hwQ : pellegrinoQuad w = 0) : w 2 = 0 ∧ w 3 = 0 := by
  dsimp only [pellegrinoQuad] at hwQ
  rw [hw0, zero_mul, zero_sub] at hwQ
  have hsq : w 2 ^ 2 + w 3 ^ 2 = 0 := by
    calc w 2 ^ 2 + w 3 ^ 2 = -(-w 2 ^ 2 - w 3 ^ 2) := by ring
      _ = 0 := by rw [hwQ, neg_zero]
  exact zmod3_sq_add_sq_eq_zero (w 2) (w 3) hsq

private theorem pellegrino_eq_smul_of_bilin_zero {x y : Fin 4 → ZMod 3}
    (hxQ0 : x 0 * x 1 = x 2 ^ 2 + x 3 ^ 2) (hyQ0 : y 0 * y 1 = y 2 ^ 2 + y 3 ^ 2)
    (hBxy : pellegrinoBilin x y = 0) (hx0 : x 0 ≠ 0) :
    y = (y 0 * (x 0)⁻¹) • x := by
  have hQx : pellegrinoQuad x = 0 := by dsimp only [pellegrinoQuad]; rw [hxQ0]; ring
  have hQy : pellegrinoQuad y = 0 := by dsimp only [pellegrinoQuad]; rw [hyQ0]; ring
  let w : Fin 4 → ZMod 3 := y 0 • x - x 0 • y
  have hw0 : w 0 = 0 := by dsimp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hwQ : pellegrinoQuad w = 0 := by
    dsimp only [pellegrinoQuad, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hchar : (3 : ZMod 3) = 0 := rfl
    calc (y 0 * x 0 - x 0 * y 0) * (y 0 * x 1 - x 0 * y 1) -
          (y 0 * x 2 - x 0 * y 2) ^ 2 - (y 0 * x 3 - x 0 * y 3) ^ 2
        = y 0 ^ 2 * pellegrinoQuad x + x 0 ^ 2 * pellegrinoQuad y -
            x 0 * y 0 * pellegrinoBilin x y + 3 * x 0 * y 0 * (x 2 * y 2 + x 3 * y 3) := by
            dsimp only [pellegrinoQuad, pellegrinoBilin]; ring
      _ = 0 := by rw [hQx, hQy, hBxy, hchar]; ring
  obtain ⟨hw2, hw3⟩ := pellegrinoQuad_tail_zero hw0 hwQ
  have hw1 : w 1 = 0 := by
    have hBw : pellegrinoBilin w x = 0 := by
      dsimp only [pellegrinoBilin, w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hchar : (3 : ZMod 3) = 0 := rfl
      calc (y 0 * x 0 - x 0 * y 0) * x 1 + (y 0 * x 1 - x 0 * y 1) * x 0 +
            (y 0 * x 2 - x 0 * y 2) * x 2 + (y 0 * x 3 - x 0 * y 3) * x 3
          = y 0 * (2 * (x 0 * x 1) + x 2 ^ 2 + x 3 ^ 2) - x 0 * pellegrinoBilin x y := by
              dsimp only [pellegrinoBilin]; ring
        _ = y 0 * (3 * (x 2 ^ 2 + x 3 ^ 2)) - x 0 * pellegrinoBilin x y := by rw [hxQ0]; ring
        _ = 0 := by rw [hchar, hBxy]; ring
    simp only [pellegrinoBilin, hw0, hw2, hw3, zero_mul, zero_add, add_zero] at hBw
    exact (mul_eq_zero.mp hBw).resolve_right hx0
  have hw_zero : w = 0 := funext fun i => by fin_cases i <;> assumption
  funext i
  have hwi : y 0 * x i - x 0 * y i = 0 := by
    simpa only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
      congr_fun hw_zero i
  dsimp only [Pi.smul_apply, smul_eq_mul]
  calc y i = (x 0)⁻¹ * (x 0 * y i) := by rw [inv_mul_cancel_left₀ hx0]
    _ = (x 0)⁻¹ * (y 0 * x i) := by rw [(sub_eq_zero.mp hwi).symm]
    _ = y 0 * (x 0)⁻¹ * x i := by ring

/-- `pellegrinoCap4` is `ThreeAPFree` of cardinality `20` in `Fin 4 → ZMod 3`. -/
theorem threeAPFree_and_card_pellegrinoCap4 :
    ThreeAPFree (pellegrinoCap4 : Set (Fin 4 → ZMod 3)) ∧ #pellegrinoCap4 = 20 := by
  refine ⟨?_, by decide⟩
  rw [threeAPFree_zmod3_iff]
  intro x hx y hy z hz hsum
  rcases (mem_filter.mp (mem_coe.mp hx)).right with ⟨hx_ne, hxQ0⟩
  rcases (mem_filter.mp (mem_coe.mp hy)).right with ⟨hy_ne, hyQ0⟩
  rcases (mem_filter.mp (mem_coe.mp hz)).right with ⟨hz_ne, hzQ0⟩
  have hQx : pellegrinoQuad x = 0 := by dsimp only [pellegrinoQuad]; rw [hxQ0]; ring
  have hQy : pellegrinoQuad y = 0 := by dsimp only [pellegrinoQuad]; rw [hyQ0]; ring
  have hQz : pellegrinoQuad z = 0 := by dsimp only [pellegrinoQuad]; rw [hzQ0]; ring
  have hz_eq : z = -(x + y) := eq_neg_of_add_eq_zero_right hsum
  have hBxy : pellegrinoBilin x y = 0 := by
    have hQxy : pellegrinoQuad (x + y) = 0 := by
      have hneg : pellegrinoQuad (-(x + y)) = pellegrinoQuad (x + y) := by
        dsimp only [pellegrinoQuad, Pi.neg_apply]
        ring
      rw [← hneg, ← hz_eq, hQz]
    have h := pellegrinoQuad_add x y
    rw [hQxy, hQx, hQy, zero_add, zero_add] at h
    exact h.symm
  have hxy_eq : x = y := by
    by_cases hx0 : x 0 = 0
    · obtain ⟨hx2, hx3⟩ := pellegrinoQuad_tail_zero hx0 hQx
      have hx1_ne : x 1 ≠ 0 := fun hx1 => hx_ne (funext fun i => by fin_cases i <;> assumption)
      have hy0 : y 0 = 0 := by
        simp only [pellegrinoBilin, hx0, hx2, hx3, zero_mul, zero_add, add_zero] at hBxy
        exact (mul_eq_zero.mp hBxy).resolve_left hx1_ne
      obtain ⟨hy2, hy3⟩ := pellegrinoQuad_tail_zero hy0 hQy
      have hy1_ne : y 1 ≠ 0 := fun hy1 => hy_ne (funext fun i => by fin_cases i <;> assumption)
      have hx1_eq_y1 : x 1 = y 1 := by
        by_contra hne1
        have hxy1_zero := zmod3_add_eq_zero_of_ne_zero_ne (x 1) (y 1) hx1_ne hy1_ne hne1
        apply hz_ne
        rw [hz_eq]
        funext i
        fin_cases i <;> simp only [Pi.neg_apply, Pi.add_apply, Pi.zero_apply, Fin.zero_eta,
          Fin.mk_one, Fin.reduceFinMk, hx0, hy0, hx2, hy2, hx3, hy3, hxy1_zero, add_zero, neg_zero]
      funext i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hx0, hy0, hx1_eq_y1,
        hx2, hy2, hx3, hy3]
    · have hy_lam := pellegrino_eq_smul_of_bilin_zero hxQ0 hyQ0 hBxy hx0
      set lam : ZMod 3 := y 0 * (x 0)⁻¹
      have hlam_ne0 : lam ≠ 0 := fun hl0 => hy_ne (by rw [hy_lam, hl0, zero_smul])
      have hlam_eq1 : lam = 1 := by
        by_contra hne1
        have hlam2 := zmod3_eq_two_of_ne lam hlam_ne0 hne1
        apply hz_ne
        rw [hz_eq, hy_lam, hlam2]
        exact funext fun i => zmod3_neg_add_two_mul (x i)
      rw [hy_lam, hlam_eq1, one_smul]
  refine ⟨hxy_eq, ?_⟩
  rw [hz_eq, hxy_eq]
  exact funext fun i => (zmod3_neg_add_self (y i)).symm

/-- **Super-`2^n` cap-set product lower bound on `(ZMod 3)^(4 * m)`:** explicit `ThreeAPFree` sets
of size `20 ^ m`, strictly exceeding `2 ^ (4 * m) = 16 ^ m` for every `1 ≤ m`. -/
theorem exists_threeAPFree_zmod3_twenty_pow (m : ℕ) :
    ∃ A : Finset (Fin (4 * m) → ZMod 3),
      ThreeAPFree (A : Set (Fin (4 * m) → ZMod 3)) ∧ #A = 20 ^ m ∧
      (1 ≤ m → 2 ^ (4 * m) < #A) := by
  have hex : ∃ A : Finset (Fin (4 * m) → ZMod 3),
      ThreeAPFree (A : Set (Fin (4 * m) → ZMod 3)) ∧ #A = 20 ^ m := by
    induction m with
    | zero =>
      refine ⟨{0}, ?_, by simp only [card_singleton, pow_zero]⟩
      rw [coe_singleton]
      exact threeAPFree_singleton 0
    | succ m ih =>
      obtain ⟨A, hA, hcardA⟩ := ih
      obtain ⟨hpCap, hpCard⟩ := threeAPFree_and_card_pellegrinoCap4
      obtain ⟨C, hC, hcardC⟩ := exists_threeAPFree_prodConcat hA hpCap
      exact ⟨C, hC, by rw [hcardC, hcardA, hpCard, pow_succ]⟩
  obtain ⟨A, hA, hcardA⟩ := hex
  refine ⟨A, hA, hcardA, fun hm => ?_⟩
  rw [hcardA, pow_mul]
  exact Nat.pow_lt_pow_left (by decide : 2 ^ 4 < 20) (by omega : m ≠ 0)

/-! ### 3. Croot–Lev–Pach (2017) exponential `3`-AP-free bound on `(ZMod 4)^n` -/

/-- `A ⊆ (Fin n → ZMod 4)` has no three distinct elements in arithmetic progression
(`x + y = 2 • z → x = y`). Unlike Mathlib's `ThreeAPFree` (`a + c = b + b → a = b`), which forbids
`2`-element pairs `{x, x + 2 • u}` on `(ZMod 4)^n` because `2 • (2 • u) = 0`, requiring only
`x = y` handles `2`-torsion faithfully (while additive cancellation still rules out `x = z ≠ y`
and `y = z ≠ x`). -/
@[expose] def IsZModFourThreeAPFree {n : ℕ} (A : Finset (Fin n → ZMod 4)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y = 2 • z → x = y

/-- Computable decidability of `IsZModFourThreeAPFree`. -/
instance instDecidableIsZModFourThreeAPFree {n : ℕ}
    (A : Finset (Fin n → ZMod 4)) : Decidable (IsZModFourThreeAPFree A) :=
  inferInstanceAs (Decidable (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y = 2 • z → x = y))

private def liftZ4Bit {n : ℕ} (c : Fin n → ZMod 2) : Fin n → ZMod 4 :=
  fun i => if c i = 0 then 0 else 1

private def liftZ4Two {n : ℕ} (u : Fin n → ZMod 2) : Fin n → ZMod 4 :=
  fun i => if u i = 0 then 0 else 2

private theorem liftZ4_coord_inj :
    ∀ c₁ c₂ u₁ u₂ : ZMod 2,
      (if c₁ = 0 then (0 : ZMod 4) else 1) + (if u₁ = 0 then 0 else 2) =
        (if c₂ = 0 then 0 else 1) + (if u₂ = 0 then 0 else 2) → c₁ = c₂ ∧ u₁ = u₂ := by
  decide

private theorem liftZ4_coord_add :
    ∀ c u v w : ZMod 2,
      ((if c = 0 then (0 : ZMod 4) else 1) + (if u = 0 then 0 else 2)) +
        ((if c = 0 then 0 else 1) + (if v = 0 then 0 else 2)) =
        2 • ((if c + u + v = (0 : ZMod 2) then (0 : ZMod 4) else 1) +
          (if w = 0 then 0 else 2)) := by
  decide

private theorem zmod2_add_self : ∀ a b : ZMod 2, a + b + b = a := by
  decide

private theorem fin3_eq_two_of_ne : ∀ s : Fin 3, s ≠ 0 → s ≠ 1 → s = 2 := by
  decide

private theorem liftZ4_bijective (n : ℕ) :
    Function.Bijective
      (fun q : (Fin n → ZMod 2) × (Fin n → ZMod 2) => liftZ4Bit q.fst + liftZ4Two q.snd) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro q₁ q₂ hEq
    ext i
    · exact (liftZ4_coord_inj (q₁.fst i) (q₂.fst i) (q₁.snd i) (q₂.snd i) (congr_fun hEq i)).left
    · exact (liftZ4_coord_inj (q₁.fst i) (q₂.fst i) (q₁.snd i) (q₂.snd i) (congr_fun hEq i)).right
  · simp only [Fintype.card_prod, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin,
      ZMod.card]
    rw [← mul_pow]
    norm_num

private theorem liftZ4_add_eq_two_smul {n : ℕ} (c u v w : Fin n → ZMod 2) :
    (liftZ4Bit c + liftZ4Two u) + (liftZ4Bit c + liftZ4Two v) =
      2 • (liftZ4Bit (c + u + v) + liftZ4Two w) := by
  funext i
  exact liftZ4_coord_add (c i) (u i) (v i) (w i)

private theorem zmod2_multilinear_eq_zero_imp {n : ℕ} {MK : Finset (Finset (Fin n))}
    (α : MK → ZMod 2)
    (hall : ∀ x : Fin n → ZMod 2, (∑ I : MK, α I * ∏ i ∈ I.val, x i) = 0) : α = 0 := by
  by_contra hne
  have hNZ : (univ.filter fun I : MK => α I ≠ 0).Nonempty := by
    have hex : ∃ I : MK, α I ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hne (funext h0)
    obtain ⟨I, hI⟩ := hex
    exact ⟨I, mem_filter.mpr ⟨mem_univ I, hI⟩⟩
  obtain ⟨I₀, hI₀_mem, hI₀_min⟩ := exists_min_image _ (fun I : MK => #I.val) hNZ
  have hαI₀ : α I₀ ≠ 0 := (mem_filter.mp hI₀_mem).right
  let x₀ : Fin n → ZMod 2 := fun i => if i ∈ I₀.val then 1 else 0
  have heval := hall x₀
  rw [Fintype.sum_eq_single I₀] at heval
  · have hprod1 : ∏ i ∈ I₀.val, x₀ i = 1 :=
      prod_eq_one fun i hi => by simp only [x₀, ite_eq_left hi]
    rw [hprod1, mul_one] at heval
    exact hαI₀ heval
  · intro I hI_ne
    by_cases hα0 : α I = 0
    · rw [hα0, zero_mul]
    · have hI_in : I ∈ univ.filter (fun J : MK => α J ≠ 0) :=
        mem_filter.mpr ⟨mem_univ I, hα0⟩
      have hcard_le : #I₀.val ≤ #I.val := hI₀_min I hI_in
      have hnot_sub : ¬ I.val ⊆ I₀.val := by
        intro hsub
        exact hI_ne (Subtype.ext (eq_of_subset_of_card_le hsub hcard_le))
      obtain ⟨i₀, hi₀I, hi₀_not⟩ := not_subset.mp hnot_sub
      have hprod0 : ∏ i ∈ I.val, x₀ i = 0 :=
        prod_eq_zero hi₀I (by simp only [x₀, ite_eq_right hi₀_not])
      rw [hprod0, mul_zero]

private theorem choose_sum_split_complement {n k : ℕ} (hk : k ≤ n) :
    (∑ j ∈ range (k + 1), n.choose j) + ∑ j ∈ range (n - k), n.choose j = 2 ^ n := by
  rw [← Nat.sum_range_choose n]
  have hsplit : n + 1 = (k + 1) + (n - k) := by omega
  rw [hsplit, sum_range_add (fun m => n.choose m) (k + 1) (n - k)]
  congr 1
  refine sum_bij (s := range (n - k)) (t := range (n - k))
    (f := fun j => n.choose j) (g := fun j => n.choose (k + 1 + j))
    (fun j _ => n - k - 1 - j) ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_range.mp hj
    exact mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ hEq
    have := mem_range.mp hj₁
    have := mem_range.mp hj₂
    omega
  · intro j hj
    have := mem_range.mp hj
    exact ⟨n - k - 1 - j, mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have _ := mem_range.mp hj
    have hsub : k + 1 + (n - k - 1 - j) = n - j := by omega
    rw [hsub]
    exact (Nat.choose_symm (by omega : j ≤ n)).symm

private theorem exists_zmod2_lowDeg_vanishing_outside {n k : ℕ} (hk : k ≤ n)
    {S' : Finset (Fin n → ZMod 2)} (hgt : ∑ j ∈ range (n - k), n.choose j < #S') :
    ∃ α : (univ.filter fun I : Finset (Fin n) => #I ≤ k) → ZMod 2,
      (∀ x : Fin n → ZMod 2, x ∉ S' → ∑ I, α I * ∏ i ∈ I.val, x i = 0) ∧
      ∃ c₀ ∈ S', ∑ I, α I * ∏ i ∈ I.val, c₀ i ≠ 0 := by
  let MK : Finset (Finset (Fin n)) := univ.filter fun I => #I ≤ k
  have hMK_card : #MK = ∑ j ∈ range (k + 1), n.choose j := card_powerset_le_eq_sum_choose n k
  let complS' : Finset (Fin n → ZMod 2) := univ \ S'
  have hcompl_card : #complS' + #S' = 2 ^ n := by
    simpa only [complS', card_univ, Fintype.card_pi, prod_const, Fintype.card_fin, ZMod.card] using
      card_sdiff_add_card_eq_card (subset_univ S')
  have hlt_dim : #complS' < #MK := by
    have hcs := choose_sum_split_complement hk
    omega
  let evalCompl : (MK → ZMod 2) →ₗ[ZMod 2] ({x : Fin n → ZMod 2 // x ∈ complS'} → ZMod 2) :=
    { toFun := fun α x => ∑ I : MK, α I * ∏ i ∈ I.val, x.val i
      map_add' := fun α₁ α₂ => by ext x; simp only [Pi.add_apply, add_mul, sum_add_distrib]
      map_smul' := fun s α => by
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun _ _ => by ring }
  have hnot_inj : ¬ Function.Injective evalCompl := fun hinj => by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_pi, Fintype.card_coe] at hle
    omega
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨α, hα_compl, hα_ne⟩ := hnot_inj
  have hvan : ∀ x : Fin n → ZMod 2, x ∉ S' → ∑ I : MK, α I * ∏ i ∈ I.val, x i = 0 := fun x hx =>
    congr_fun hα_compl ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩
  obtain ⟨c₀, hc₀_ne⟩ : ∃ c₀ : Fin n → ZMod 2, ∑ I : MK, α I * ∏ i ∈ I.val, c₀ i ≠ 0 := by
    by_contra hall0
    push Not at hall0
    exact hα_ne (zmod2_multilinear_eq_zero_imp α hall0)
  have hc₀_S' : c₀ ∈ S' := by
    by_contra hnot
    exact hc₀_ne (hvan c₀ hnot)
  exact ⟨α, hvan, c₀, hc₀_S', hc₀_ne⟩

private theorem zmod2_prod_add3_split {n : ℕ} (I : Finset (Fin n)) (c₀ u v : Fin n → ZMod 2) :
    ∏ i ∈ I, (c₀ + u + v) i =
      ∑ σ ∈ Fintype.piFinset (fun i : Fin n => if i ∈ I then (univ : Finset (Fin 3)) else {0}),
        (∏ i ∈ I.filter (fun i => σ i = 0), c₀ i) *
          ((∏ i ∈ I.filter (fun i => σ i = 1), u i) *
            ∏ i ∈ I.filter (fun i => σ i = 2), v i) := by
  have hfilter_I : univ.filter (fun i : Fin n => i ∈ I) = I := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
  have hterm_eq : ∏ i ∈ I, (c₀ + u + v) i =
      ∏ i : Fin n, ∑ s ∈ (if i ∈ I then (univ : Finset (Fin 3)) else {0}),
        (if i ∈ I then match s with | 0 => c₀ i | 1 => u i | 2 => v i else 1) := by
    rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin n => i ∈ I)]
    have hnot1 : ∏ i ∈ univ.filter (fun i : Fin n => i ∉ I),
        ∑ s ∈ (if i ∈ I then (univ : Finset (Fin 3)) else {0}),
          (if i ∈ I then match s with | 0 => c₀ i | 1 => u i | 2 => v i else 1) = 1 :=
      prod_eq_one fun i hi => by simp only [ite_eq_right (mem_filter.mp hi).right, sum_singleton]
    rw [hfilter_I, hnot1, mul_one]
    exact prod_congr rfl fun i hi => by
      simp only [ite_eq_left hi, Fin.sum_univ_three, Pi.add_apply]
  rw [hterm_eq, prod_univ_sum]
  refine sum_congr rfl fun σ _ => ?_
  have hout : ∏ i : Fin n, (if i ∈ I then match σ i with | 0 => c₀ i | 1 => u i | 2 => v i else 1) =
      ∏ i ∈ I, match σ i with | 0 => c₀ i | 1 => u i | 2 => v i := by
    rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin n => i ∈ I), hfilter_I,
      prod_eq_one (fun i hi => ite_eq_right (mem_filter.mp hi).right), mul_one]
    exact prod_congr rfl fun i hi => ite_eq_left hi
  rw [hout, ← prod_filter_mul_prod_filter_not I (fun i => σ i = 0)]
  congr 1
  · exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).right]
  · rw [← prod_filter_mul_prod_filter_not (I.filter fun i => σ i ≠ 0) (fun i => σ i = 1)]
    have hf1 : (I.filter fun i => σ i ≠ 0).filter (fun i => σ i = 1) =
        I.filter (fun i => σ i = 1) := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.left.left, h.right⟩, fun h => ⟨⟨h.left, by rw [h.right]; decide⟩, h.right⟩⟩
    have hf2 : (I.filter fun i => σ i ≠ 0).filter (fun i => σ i ≠ 1) =
        I.filter (fun i => σ i = 2) := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.left.left, fin3_eq_two_of_ne (σ i) h.left.right h.right⟩,
        fun h => ⟨⟨h.left, by rw [h.right]; decide⟩, by rw [h.right]; decide⟩⟩
    rw [hf1, hf2]
    congr 1
    · exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).right]
    · exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).right]

private theorem zmod2_multilinear_shift_sliceRank_le {n k : ℕ}
    (α : (univ.filter fun I : Finset (Fin n) => #I ≤ k) → ZMod 2)
    (c₀ : Fin n → ZMod 2) (U : Finset (Fin n → ZMod 2)) :
    HasOrderSliceRankLe (ZMod 2) 2
      (fun f : Fin 2 → U => ∑ I, α I * ∏ i ∈ I.val, (c₀ + (f 0).val + (f 1).val) i)
      (2 * ∑ j ∈ range (k / 2 + 1), n.choose j) := by
  let MK : Finset (Finset (Fin n)) := univ.filter fun I => #I ≤ k
  let idxSet : Finset (MK × (Fin n → Fin 3)) :=
    univ.filter fun ω => ∀ i : Fin n, i ∉ ω.fst.val → ω.snd i = 0
  let Mhalf : Finset (Finset (Fin n)) := univ.filter fun J => #J ≤ k / 2
  let lbl : MK × (Fin n → Fin 3) → Fin 2 → Finset (Fin n) := fun ω j =>
    match j with
    | 0 => ω.fst.val.filter fun i => ω.snd i = 1
    | 1 => ω.fst.val.filter fun i => ω.snd i = 2
  let basis : Fin 2 → Finset (Fin n) → U → ZMod 2 := fun _ J u => ∏ i ∈ J, u.val i
  let coef : MK × (Fin n → Fin 3) → ZMod 2 := fun ω =>
    α ω.fst * ∏ i ∈ ω.fst.val.filter (fun i => ω.snd i = 0), c₀ i
  have hcov : ∀ ω ∈ idxSet, ∃ j : Fin 2, lbl ω j ∈ Mhalf := by
    intro ω _
    have hdisj : Disjoint (lbl ω 0) (lbl ω 1) :=
      disjoint_filter.mpr fun _ _ h1 h2 => absurd (h1.symm.trans h2) (by decide)
    have hc1 := card_union_of_disjoint hdisj
    have hc2 : #(lbl ω 0 ∪ lbl ω 1) ≤ #ω.fst.val :=
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have hc3 := (mem_filter.mp ω.fst.property).right
    exact if h0 : #(lbl ω 0) ≤ k / 2 then ⟨0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
      else ⟨1, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  have hT₂_exp : ∀ f : Fin 2 → U,
      ∑ I : MK, α I * ∏ i ∈ I.val, (c₀ + (f 0).val + (f 1).val) i =
        ∑ ω ∈ idxSet, coef ω * ∏ j : Fin 2, basis j (lbl ω j) (f j) := by
    intro f
    have hfibre : idxSet = univ.biUnion (fun I : MK =>
        (Fintype.piFinset fun i : Fin n =>
          if i ∈ I.val then (univ : Finset (Fin 3)) else {0}).image (fun σ => (I, σ))) := by
      ext ⟨I, σ⟩
      simp only [idxSet, mem_filter, mem_univ, true_and, mem_biUnion, mem_image,
        Fintype.mem_piFinset, Prod.mk.injEq]
      refine ⟨fun h => ⟨I, ⟨σ, fun i => by
        split_ifs with hi
        · exact mem_univ _
        · exact mem_singleton.mpr (h i hi), rfl, rfl⟩⟩, ?_⟩
      rintro ⟨_, σ', hσ', rfl, rfl⟩ i hi
      have := hσ' i
      rw [ite_eq_right hi] at this
      exact mem_singleton.mp this
    rw [hfibre, sum_biUnion]
    · refine Fintype.sum_congr _ _ fun I => ?_
      rw [sum_image (fun _ _ _ _ h => congr_arg Prod.snd h)]
      dsimp only [coef, basis, lbl]
      simp_rw [mul_assoc, ← mul_sum, Fin.prod_univ_two]
      exact congr_arg (α I * ·) (zmod2_prod_add3_split I.val c₀ (f 0).val (f 1).val)
    · intro I₁ _ I₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro ω h₁ h₂
      rcases mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases mem_image.mp h₂ with ⟨_, _, hEq⟩
      exact hne (congr_arg Prod.fst hEq).symm
  have hsr := hasOrderSliceRankLe_of_covered_sum idxSet Mhalf coef lbl basis hcov hT₂_exp
  rwa [card_powerset_le_eq_sum_choose n (k / 2)] at hsr

/-- **Croot–Lev–Pach (2017) `(ZMod 4)^n` `3`-AP-Free Bound** (`∀ n : ℕ`). -/
theorem card_zmodFour_threeAPFree_le {n : ℕ} {A : Finset (Fin n → ZMod 4)}
    (hA : IsZModFourThreeAPFree A) :
    #A ≤ 3 * 2 ^ n * ∑ j ∈ range (n / 3 + 1), n.choose j := by
  by_cases hn0 : n = 0
  · subst hn0
    have hcard1 : #A ≤ 1 := (card_le_univ A).trans_eq (by
      simp only [Fintype.card_pi, univ_eq_empty, prod_empty])
    simp only [Nat.zero_div, zero_add, range_one, sum_singleton, Nat.choose_zero_right, pow_zero,
      mul_one]
    omega
  let Ac : (Fin n → ZMod 2) → Finset (Fin n → ZMod 2) :=
    fun c => univ.filter fun u => liftZ4Bit c + liftZ4Two u ∈ A
  have hA_sum : #A = ∑ c : Fin n → ZMod 2, #(Ac c) := by
    have hbij := liftZ4_bijective n
    have hEq : #A = #(univ.filter fun q : (Fin n → ZMod 2) × (Fin n → ZMod 2) =>
        liftZ4Bit q.fst + liftZ4Two q.snd ∈ A) := by
      symm
      refine card_bij (fun q _ => liftZ4Bit q.fst + liftZ4Two q.snd)
        (fun _ hq => (mem_filter.mp hq).right) (fun _ _ _ _ h => hbij.injective h)
        (fun x hx => by
          obtain ⟨q, hq⟩ := hbij.surjective x
          exact ⟨q, mem_filter.mpr ⟨mem_univ q, by dsimp only at hq; rwa [hq]⟩, hq⟩)
    rw [hEq, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]
    exact sum_congr rfl fun c _ => by simp only [Ac, card_filter]
  let S : Finset (Fin n → ZMod 2) := univ.filter fun c => (Ac c).Nonempty
  have hdisj_shift : ∀ c u, u ∈ Ac c → ∀ v ∈ Ac c, u ≠ v → c + u + v ∉ S := by
    intro c u hu v hv huv hmemS
    obtain ⟨w, hw⟩ := (mem_filter.mp hmemS).right
    have hxy := hA _ (mem_filter.mp hu).right _ (mem_filter.mp hv).right _ (mem_filter.mp hw).right
      (liftZ4_add_eq_two_smul c u v w)
    exact huv (congr_arg Prod.snd
      ((liftZ4_bijective n).injective (a₁ := (c, u)) (a₂ := (c, v)) hxy))
  let k : ℕ := (2 * n) / 3
  let R : ℕ := 2 * ∑ j ∈ range (k / 2 + 1), n.choose j
  let S' : Finset (Fin n → ZMod 2) := S.filter fun c => R < #(Ac c)
  have hS'_le : #S' ≤ ∑ j ∈ range (n - k), n.choose j := by
    by_contra hgt
    push Not at hgt
    obtain ⟨α, hP_compl, c₀, hc₀_S', hc₀_ne⟩ := exists_zmod2_lowDeg_vanishing_outside (by omega) hgt
    let P : (Fin n → ZMod 2) → ZMod 2 := fun x => ∑ I, α I * ∏ i ∈ I.val, x i
    let T₂ : (Fin 2 → Ac c₀) → ZMod 2 := fun f => P (c₀ + (f 0).val + (f 1).val)
    have hT₂_diag : ∀ f : Fin 2 → Ac c₀, T₂ f ≠ 0 ↔ ∀ i j : Fin 2, f i = f j := by
      intro f
      have hoff : f 0 ≠ f 1 → T₂ f = 0 := fun h01 =>
        hP_compl _ fun hm => hdisj_shift c₀ (f 0).val (f 0).property
          (f 1).val (f 1).property (fun hv => h01 (Subtype.ext hv)) (mem_filter.mp hm).left
      refine ⟨fun hne i j => by
          fin_cases i <;> fin_cases j <;>
            first | rfl | exact by_contra fun h => hne (hoff h)
                  | exact by_contra fun h => hne (hoff (Ne.symm h)),
        fun hall => ?_⟩
      have hsum_c₀ : c₀ + (f 0).val + (f 1).val = c₀ := by
        rw [congr_arg Subtype.val (hall 0 1)]
        exact funext fun i => zmod2_add_self (c₀ i) ((f 1).val i)
      dsimp only [T₂]
      rwa [hsum_c₀]
    have hAc_le : Fintype.card (Ac c₀) ≤ R :=
      (hasOrderSliceRankLe_diagonal_iff (ZMod 2) (by decide : 2 ≤ 2) hT₂_diag R).mp
        (zmod2_multilinear_shift_sliceRank_le α c₀ (Ac c₀))
    rw [Fintype.card_coe] at hAc_le
    have := (mem_filter.mp hc₀_S').right
    omega
  have hS'_le3 : #S' ≤ ∑ j ∈ range (n / 3 + 1), n.choose j :=
    hS'_le.trans (sum_le_sum_of_subset (range_mono (by omega)))
  have hR_eq : R = 2 * ∑ j ∈ range (n / 3 + 1), n.choose j := by
    dsimp only [R]
    rw [show k / 2 = n / 3 by omega]
  have hcard_univ : #(univ : Finset (Fin n → ZMod 2)) = 2 ^ n := by
    simp only [card_univ, Fintype.card_pi, prod_const, Fintype.card_fin, ZMod.card]
  have hnotS'_le : ∀ c ∈ univ.filter (fun c => c ∉ S'), #(Ac c) ≤ R := by
    intro c hc
    have hnot := (mem_filter.mp hc).right
    by_cases hcS : c ∈ S
    · by_contra hgt; push Not at hgt; exact hnot (mem_filter.mpr ⟨hcS, hgt⟩)
    · have hemp : Ac c = ∅ := by
        by_contra hne; exact hcS (mem_filter.mpr ⟨mem_univ c, ne_empty_iff_nonempty.mp hne⟩)
      rw [hemp, card_empty]; exact Nat.zero_le R
  rw [hA_sum, ← sum_filter_add_sum_filter_not univ (fun c => c ∈ S'),
    show univ.filter (fun c => c ∈ S') = S' by ext c; simp only [mem_filter, mem_univ, true_and]]
  have hpart1 : ∑ c ∈ S', #(Ac c) ≤ #S' * 2 ^ n :=
    (sum_le_sum fun c _ => (card_le_univ (Ac c)).trans_eq hcard_univ).trans_eq
      (by rw [sum_const, smul_eq_mul])
  have hpart2 : ∑ c ∈ univ.filter (fun c => c ∉ S'), #(Ac c) ≤ 2 ^ n * R :=
    ((sum_le_sum hnotS'_le).trans (sum_le_sum_of_subset (filter_subset _ _))).trans_eq (by
      rw [sum_const, hcard_univ, smul_eq_mul])
  calc (∑ c ∈ S', #(Ac c)) + ∑ c ∈ univ.filter (fun c => c ∉ S'), #(Ac c)
      ≤ #S' * 2 ^ n + 2 ^ n * R := add_le_add hpart1 hpart2
    _ ≤ (∑ j ∈ range (n / 3 + 1), n.choose j) * 2 ^ n +
          2 ^ n * (2 * ∑ j ∈ range (n / 3 + 1), n.choose j) := by
          rw [← hR_eq]
          exact add_le_add (Nat.mul_le_mul_right _ hS'_le3) le_rfl
    _ = 3 * 2 ^ n * ∑ j ∈ range (n / 3 + 1), n.choose j := by ring

/-- **Pure-`ℕ` exponential saving on `(ZMod 4)^n`:** `#A ^ 3 ≤ 27 * 54 ^ n` (`54 < 64 = 4 ^ 3`,
exact base `3 * 2^(1/3) ≈ 3.7798 < 4`). -/
theorem card_zmodFour_threeAPFree_cube_le {n : ℕ} {A : Finset (Fin n → ZMod 4)}
    (hA : IsZModFourThreeAPFree A) :
    #A ^ 3 ≤ 27 * 54 ^ n := by
  have hle := card_zmodFour_threeAPFree_le hA
  have hc := four_pow_mul_sum_choose_cube_le n
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 4 ^ n)
  calc
    4 ^ n * #A ^ 3
        ≤ 4 ^ n * (3 * 2 ^ n * ∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)
    _ = 27 * 8 ^ n * (4 ^ n * (∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3) := by
          rw [mul_pow, mul_pow, pow_right_comm 2 n 3, show 2 ^ 3 = 8 by decide]
          ring
    _ ≤ 27 * 8 ^ n * 27 ^ n := Nat.mul_le_mul_left _ hc
    _ = 4 ^ n * (27 * 54 ^ n) := by
          have h8_27 : 8 ^ n * 27 ^ n = 4 ^ n * 54 ^ n := by
            rw [← mul_pow, ← mul_pow]
            norm_num
          calc
            27 * 8 ^ n * 27 ^ n = 27 * (8 ^ n * 27 ^ n) := by ring
            _ = 27 * (4 ^ n * 54 ^ n) := by rw [h8_27]
            _ = 4 ^ n * (27 * 54 ^ n) := by ring

private def zmodFourBase2 : Finset (Fin 2 → ZMod 4) :=
  {![0, 0], ![2, 2], ![0, 1], ![2, 1], ![1, 0], ![1, 2]}

private theorem isZModFourThreeAPFree_and_card_base2 :
    IsZModFourThreeAPFree zmodFourBase2 ∧ #zmodFourBase2 = 6 :=
  ⟨by decide, by decide⟩

private theorem isZModFourThreeAPFree_prodConcat {n₁ n₂ : ℕ}
    {A : Finset (Fin n₁ → ZMod 4)} {B : Finset (Fin n₂ → ZMod 4)}
    (hA : IsZModFourThreeAPFree A) (hB : IsZModFourThreeAPFree B) :
    ∃ C : Finset (Fin (n₁ + n₂) → ZMod 4), IsZModFourThreeAPFree C ∧ #C = #A * #B := by
  refine ⟨prodConcatFinset A B, fun x hx y hy z hz hsum => ?_, card_prodConcatFinset A B⟩
  obtain ⟨qx, qy, qz, hxA, hxB, hyA, hyB, hzA, hzB, rfl, rfl, rfl, hsum₁, hsum₂⟩ :=
    prodConcatFinset_threeAP_decomp hx hy hz hsum
  rw [hA qx.fst hxA qy.fst hyA qz.fst hzA hsum₁, hB qx.snd hxB qy.snd hyB qz.snd hzB hsum₂]

/-- **Super-`2^n` `(ZMod 4)^(2 * m)` lower bound:** `3`-AP-free sets of size
`6 ^ m > 2 ^ (2 * m)` for every `1 ≤ m`. -/
theorem exists_zmodFour_threeAPFree_six_pow (m : ℕ) :
    ∃ A : Finset (Fin (2 * m) → ZMod 4), IsZModFourThreeAPFree A ∧ #A = 6 ^ m ∧
      (1 ≤ m → 2 ^ (2 * m) < #A) := by
  have hex : ∃ A : Finset (Fin (2 * m) → ZMod 4), IsZModFourThreeAPFree A ∧ #A = 6 ^ m := by
    induction m with
    | zero =>
      refine ⟨{0}, ?_, by simp only [card_singleton, pow_zero]⟩
      intro x hx y hy _ _ _
      rw [mem_singleton.mp hx, mem_singleton.mp hy]
    | succ m ih =>
      obtain ⟨A, hA, hcardA⟩ := ih
      obtain ⟨hB, hcardB⟩ := isZModFourThreeAPFree_and_card_base2
      obtain ⟨C, hC, hcardC⟩ := isZModFourThreeAPFree_prodConcat hA hB
      exact ⟨C, hC, by rw [hcardC, hcardA, hcardB, pow_succ]⟩
  obtain ⟨A, hA, hcardA⟩ := hex
  refine ⟨A, hA, hcardA, fun hm => ?_⟩
  rw [hcardA, pow_mul]
  exact Nat.pow_lt_pow_left (by decide : 2 ^ 2 < 6) (by omega : m ≠ 0)

/-! ### 4. Naslund–Sawin (2017) exponential bound on `3`-sunflower-free set families -/

private theorem not_containsSunflower_three_iff {α : Type*} [DecidableEq α]
    (ℱ : Finset (Finset α)) :
    ¬ Cslib.ContainsSunflower 3 ℱ ↔
      ∀ A ∈ ℱ, ∀ B ∈ ℱ, ∀ C ∈ ℱ,
        A ≠ B → B ≠ C → A ≠ C → ¬ (A ∩ B = B ∩ C ∧ B ∩ C = A ∩ C) := by
  constructor
  · intro hℱ A hA B hB C hC hAB hBC hAC ⟨hI1, hI2⟩
    apply hℱ
    refine ⟨{A, B, C}, ?_, ?_, A ∩ B, ?_, ?_⟩
    · intro X hX
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> assumption
    · rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp only [mem_singleton]
        exact hBC
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hAB, hAC⟩
    · intro X hX
      simp only [mem_insert, mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact inter_subset_left
      · exact inter_subset_right
      · exact hI1 ▸ inter_subset_right
    · intro X hX Y hY hXY
      simp only [mem_coe, mem_insert, mem_singleton] at hX hY
      rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      · exact absurd rfl hXY
      · rfl
      · exact (hI1.trans hI2).symm
      · exact inter_comm _ _
      · exact absurd rfl hXY
      · exact hI1.symm
      · exact (inter_comm _ _).trans (hI1.trans hI2).symm
      · exact (inter_comm _ _).trans hI1.symm
      · exact absurd rfl hXY
  · rintro h ⟨S, hSℱ, hScard, K, hK⟩
    obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.mp hScard
    have hAS : A ∈ ({A, B, C} : Finset (Finset α)) := mem_insert_self A _
    have hBS : B ∈ ({A, B, C} : Finset (Finset α)) :=
      mem_insert_of_mem (mem_insert_self B _)
    have hCS : C ∈ ({A, B, C} : Finset (Finset α)) :=
      mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self C))
    exact h A (hSℱ hAS) B (hSℱ hBS) C (hSℱ hCS) hAB hBC hAC
      ⟨(hK.2 (mem_coe.mpr hAS) (mem_coe.mpr hBS) hAB).trans
          (hK.2 (mem_coe.mpr hBS) (mem_coe.mpr hCS) hBC).symm,
        (hK.2 (mem_coe.mpr hBS) (mem_coe.mpr hCS) hBC).trans
          (hK.2 (mem_coe.mpr hAS) (mem_coe.mpr hCS) hAC).symm⟩

private def indQ {n : ℕ} (A : Finset (Fin n)) (i : Fin n) : ℚ :=
  if i ∈ A then 1 else 0

private theorem not_equal_uniform_exists_diff {n k : ℕ} {X Y : Finset (Fin n)}
    (hX : #X = k) (hY : #Y = k) (hne : X ≠ Y) : ∃ i : Fin n, i ∈ X ∧ i ∉ Y := by
  have hnot_sub : ¬ X ⊆ Y := fun hsub =>
    hne (eq_of_subset_of_card_le hsub (by omega))
  exact not_subset.mp hnot_sub

private theorem sunflower_indicator_tensor_diag {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) (hunif : ∀ A ∈ ℱ, #A = k) (f : Fin 3 → ℱ) :
    (∏ i : Fin n, (2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i))) ≠ 0 ↔
      ∀ a b : Fin 3, f a = f b := by
  constructor
  · intro hne a b
    by_contra hab
    have hprod_ne : ∀ i : Fin n,
        2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i) ≠ 0 :=
      fun i hi0 => hne (prod_eq_zero (mem_univ i) hi0)
    have htwo : ∀ {a b c : Fin 3}, f a = f b → f a ≠ f c →
        (∀ i : Fin n, indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i =
          indQ (f a).val i + indQ (f b).val i + indQ (f c).val i) → False := by
      intro a b c heq hdiff hsum_eq
      obtain ⟨i, hiA, hiC⟩ := not_equal_uniform_exists_diff
        (hunif (f a).val (f a).property) (hunif (f c).val (f c).property)
        (fun hv => hdiff (Subtype.ext hv))
      apply hprod_ne i
      rw [hsum_eq i, heq]
      have hiB : i ∈ (f b).val := heq ▸ hiA
      simp only [indQ, ite_eq_left hiB, ite_eq_right hiC]
      norm_num
    by_cases h01 : f 0 = f 1
    · by_cases h02 : f 0 = f 2
      · have hall3 : ∀ x : Fin 3, f x = f 0 := fun x => by
          fin_cases x <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
            h01.symm, h02.symm]
        exact hab ((hall3 a).trans (hall3 b).symm)
      · exact htwo h01 h02 fun _ => rfl
    · by_cases h02 : f 0 = f 2
      · exact htwo h02 h01 fun _ => by ring
      · by_cases h12 : f 1 = f 2
        · exact htwo h12 (Ne.symm h01) fun _ => by ring
        · have hpetal_coord : ∀ i : Fin n,
              ((i ∈ (f 0).val ∧ i ∈ (f 1).val) ↔ (i ∈ (f 1).val ∧ i ∈ (f 2).val)) ∧
                ((i ∈ (f 1).val ∧ i ∈ (f 2).val) ↔ (i ∈ (f 0).val ∧ i ∈ (f 2).val)) := by
            intro i
            have hni := hprod_ne i
            dsimp only [indQ] at hni
            by_cases h0 : i ∈ (f 0).val <;> by_cases h1 : i ∈ (f 1).val <;>
              by_cases h2 : i ∈ (f 2).val <;>
              simp only [h0, h1, h2, ite_true, ite_false, and_self, and_true, true_and,
                and_false] at hni ⊢ <;> norm_num at hni
          exact (not_containsSunflower_three_iff ℱ).mp hℱ
            (f 0).val (f 0).property (f 1).val (f 1).property (f 2).val (f 2).property
            (fun hv => h01 (Subtype.ext hv)) (fun hv => h12 (Subtype.ext hv))
            (fun hv => h02 (Subtype.ext hv))
            ⟨ext fun i => by simp only [mem_inter]; exact (hpetal_coord i).left,
             ext fun i => by simp only [mem_inter]; exact (hpetal_coord i).right⟩
  · intro hall
    rw [← hall 0 1, ← hall 0 2]
    refine prod_ne_zero_iff.mpr fun i _ => ?_
    by_cases hi : i ∈ (f 0).val <;> simp only [indQ, hi, ite_true, ite_false] <;> norm_num

private theorem sunflower_indicator_tensor_sliceRank_le {n : ℕ} (ℱ : Finset (Finset (Fin n))) :
    HasOrderSliceRankLe ℚ 3
      (fun f : Fin 3 → ℱ =>
        ∏ i : Fin n, (2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i)))
      (3 * ∑ j ∈ range (n / 3 + 1), n.choose j) := by
  let M : Finset (Finset (Fin n)) := univ.filter fun J => #J ≤ n / 3
  let lbl : (Fin n → Fin 4) → Fin 3 → Finset (Fin n) := fun σ j =>
    univ.filter fun i => σ i = ⟨j.val + 1, by omega⟩
  let basis : Fin 3 → Finset (Fin n) → ℱ → ℚ := fun _ J X => ∏ i ∈ J, indQ X.val i
  let coef : (Fin n → Fin 4) → ℚ := fun σ => ∏ i : Fin n, if σ i = 0 then 2 else -1
  have hcov : ∀ σ ∈ (univ : Finset (Fin n → Fin 4)), ∃ j : Fin 3, lbl σ j ∈ M := by
    intro σ _
    have hd01 : Disjoint (lbl σ 0) (lbl σ 1) :=
      disjoint_filter.mpr fun _ _ h0 h1 => absurd (h0.symm.trans h1) (by decide)
    have hd01_2 : Disjoint (lbl σ 0 ∪ lbl σ 1) (lbl σ 2) :=
      disjoint_left.mpr fun i hi h2 => by
        have hs2 := (mem_filter.mp h2).right
        rcases mem_union.mp hi with h0 | h1
        · exact absurd ((mem_filter.mp h0).right.symm.trans hs2) (by decide)
        · exact absurd ((mem_filter.mp h1).right.symm.trans hs2) (by decide)
    have hc1 := card_union_of_disjoint hd01
    have hc2 := card_union_of_disjoint hd01_2
    have hc3 : #(lbl σ 0 ∪ lbl σ 1 ∪ lbl σ 2) ≤ n := by
      simpa only [card_univ, Fintype.card_fin] using card_le_univ (lbl σ 0 ∪ lbl σ 1 ∪ lbl σ 2)
    by_cases h0 : #(lbl σ 0) ≤ n / 3
    · exact ⟨0, mem_filter.mpr ⟨mem_univ _, h0⟩⟩
    · by_cases h1 : #(lbl σ 1) ≤ n / 3
      · exact ⟨1, mem_filter.mpr ⟨mem_univ _, h1⟩⟩
      · exact ⟨2, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩
  have hT_exp : ∀ f : Fin 3 → ℱ,
      (∏ i : Fin n, (2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i))) =
        ∑ σ ∈ (univ : Finset (Fin n → Fin 4)), coef σ * ∏ j : Fin 3, basis j (lbl σ j) (f j) := by
    intro f
    let term : Fin n → Fin 4 → ℚ := fun i s =>
      match s with
      | 0 => 2
      | 1 => -indQ (f 0).val i
      | 2 => -indQ (f 1).val i
      | 3 => -indQ (f 2).val i
    have hfac : ∀ i : Fin n,
        2 - (indQ (f 0).val i + indQ (f 1).val i + indQ (f 2).val i) = ∑ s : Fin 4, term i s :=
      fun i => by rw [Fin.sum_univ_four]; dsimp only [term]; ring
    simp_rw [hfac]
    rw [Fintype.prod_sum term]
    refine sum_congr rfl fun σ _ => ?_
    dsimp only [coef, basis, lbl, term]
    rw [Fin.prod_univ_three]
    have hsplit : ∀ (c : Fin 4) (g : Fin n → ℚ),
        ∏ i ∈ univ.filter (fun i : Fin n => σ i = c), g i =
          ∏ i : Fin n, if σ i = c then g i else 1 := fun c g => by
      rw [← prod_filter_mul_prod_filter_not univ (fun i : Fin n => σ i = c),
        prod_eq_one (fun i hi => ite_eq_right (mem_filter.mp hi).right), mul_one]
      exact prod_congr rfl fun i hi => (ite_eq_left (mem_filter.mp hi).right).symm
    change _ = (∏ i : Fin n, if σ i = 0 then (2 : ℚ) else -1) *
      ((∏ i ∈ univ.filter (fun i => σ i = 1), indQ (f 0).val i) *
        (∏ i ∈ univ.filter (fun i => σ i = 2), indQ (f 1).val i) *
        (∏ i ∈ univ.filter (fun i => σ i = 3), indQ (f 2).val i))
    rw [hsplit 1, hsplit 2, hsplit 3, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    generalize σ i = s
    fin_cases s <;> norm_num
  have hsr := hasOrderSliceRankLe_of_covered_sum univ M coef lbl basis hcov hT_exp
  rwa [card_powerset_le_eq_sum_choose n (n / 3)] at hsr

/-- **Naslund–Sawin (2017) Uniform `3`-Sunflower-Free Bound** (`∀ n k : ℕ`), stated directly on
`¬ Cslib.ContainsSunflower 3 ℱ`. -/
theorem card_uniform_threeSunflowerFree_le {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) (hunif : ∀ A ∈ ℱ, #A = k) :
    #ℱ ≤ 3 * ∑ j ∈ range (n / 3 + 1), n.choose j := by
  have hle := (hasOrderSliceRankLe_diagonal_iff ℚ (by decide : 2 ≤ 3)
    (sunflower_indicator_tensor_diag hℱ hunif) _).mp (sunflower_indicator_tensor_sliceRank_le ℱ)
  rwa [Fintype.card_coe] at hle

/-- **Division-free Naslund–Sawin uniform cube bound**
(`(27 / 4)^(1/3) = 3 / 2^(2/3) ≈ 1.8899 < 2`). -/
theorem card_uniform_threeSunflowerFree_cube_le {n k : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) (hunif : ∀ A ∈ ℱ, #A = k) :
    4 ^ n * #ℱ ^ 3 ≤ 27 * 27 ^ n := by
  have hle := card_uniform_threeSunflowerFree_le hℱ hunif
  have hc := four_pow_mul_sum_choose_cube_le n
  calc
    4 ^ n * #ℱ ^ 3
        ≤ 4 ^ n * (3 * ∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hle 3)
    _ = 27 * (4 ^ n * (∑ j ∈ range (n / 3 + 1), n.choose j) ^ 3) := by ring
    _ ≤ 27 * 27 ^ n := Nat.mul_le_mul_left 27 hc

/-- **Division-free Naslund–Sawin general `3`-sunflower-free bound** (`∀ n : ℕ`). -/
theorem card_threeSunflowerFree_cube_le {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) :
    4 ^ n * #ℱ ^ 3 ≤ 27 * (n + 1) ^ 3 * 27 ^ n := by
  let layer : ℕ → Finset (Finset (Fin n)) := fun k => ℱ.filter fun A => #A = k
  have hmaps : ∀ A ∈ ℱ, #A ∈ range (n + 1) := by
    intro A _
    have hle : #A ≤ n := by
      calc
        #A ≤ #(univ : Finset (Fin n)) := card_le_univ A
        _ = n := by rw [card_univ, Fintype.card_fin]
    exact mem_range.mpr (Nat.lt_succ_of_le hle)
  have hsum_layers : #ℱ = ∑ k ∈ range (n + 1), #(layer k) :=
    card_eq_sum_card_fiberwise hmaps
  obtain ⟨k₀, _, hk₀_max⟩ :=
    exists_max_image (range (n + 1)) (fun k => #(layer k)) ⟨0, mem_range.mpr (Nat.zero_lt_succ n)⟩
  have hℱ_le : #ℱ ≤ (n + 1) * #(layer k₀) := by
    calc
      #ℱ = ∑ k ∈ range (n + 1), #(layer k) := hsum_layers
      _ ≤ ∑ _k ∈ range (n + 1), #(layer k₀) := sum_le_sum fun k hk => hk₀_max k hk
      _ = (n + 1) * #(layer k₀) := by rw [sum_const, card_range, smul_eq_mul]
  have hlayer_sf : ¬ Cslib.ContainsSunflower 3 (layer k₀) := by
    rintro ⟨S, hS, hcard, K, hK⟩
    exact hℱ ⟨S, hS.trans (filter_subset _ _), hcard, K, hK⟩
  have hlayer_unif : ∀ A ∈ layer k₀, #A = k₀ := fun A hA => (mem_filter.mp hA).right
  have hcube0 := card_uniform_threeSunflowerFree_cube_le hlayer_sf hlayer_unif
  calc
    4 ^ n * #ℱ ^ 3
        ≤ 4 ^ n * ((n + 1) * #(layer k₀)) ^ 3 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℱ_le 3)
    _ = (n + 1) ^ 3 * (4 ^ n * #(layer k₀) ^ 3) := by ring
    _ ≤ (n + 1) ^ 3 * (27 * 27 ^ n) := Nat.mul_le_mul_left _ hcube0
    _ = 27 * (n + 1) ^ 3 * 27 ^ n := by ring

private def finsetDisjUnion {n₁ n₂ : ℕ} (A : Finset (Fin n₁)) (B : Finset (Fin n₂)) :
    Finset (Fin (n₁ + n₂)) :=
  A.image (Fin.castAdd n₂) ∪ B.image (Fin.natAdd n₁)

private theorem finsetDisjUnion_left {n₁ n₂ : ℕ} (A : Finset (Fin n₁)) (B : Finset (Fin n₂))
    (i : Fin n₁) : Fin.castAdd n₂ i ∈ finsetDisjUnion A B ↔ i ∈ A := by
  simp only [finsetDisjUnion, mem_union, mem_image]
  constructor
  · rintro (⟨i', hi', hEq⟩ | ⟨j, _, hEq⟩)
    · have hv : (Fin.castAdd n₂ i').val = (Fin.castAdd n₂ i).val :=
        congr_arg (@Fin.val (n₁ + n₂)) hEq
      simp only [Fin.val_castAdd] at hv
      rwa [Fin.ext hv] at hi'
    · have hv : (Fin.natAdd n₁ j).val = (Fin.castAdd n₂ i).val :=
        congr_arg (@Fin.val (n₁ + n₂)) hEq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      have := i.isLt
      omega
  · intro hi
    exact Or.inl ⟨i, hi, rfl⟩

private theorem finsetDisjUnion_right {n₁ n₂ : ℕ} (A : Finset (Fin n₁)) (B : Finset (Fin n₂))
    (j : Fin n₂) : Fin.natAdd n₁ j ∈ finsetDisjUnion A B ↔ j ∈ B := by
  simp only [finsetDisjUnion, mem_union, mem_image]
  constructor
  · rintro (⟨i, _, hEq⟩ | ⟨j', hj', hEq⟩)
    · have hv : (Fin.castAdd n₂ i).val = (Fin.natAdd n₁ j).val :=
        congr_arg (@Fin.val (n₁ + n₂)) hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      have := i.isLt
      omega
    · have hv : (Fin.natAdd n₁ j').val = (Fin.natAdd n₁ j).val :=
        congr_arg (@Fin.val (n₁ + n₂)) hEq
      simp only [Fin.val_natAdd] at hv
      have hj_eq : j' = j := Fin.ext (by omega)
      rwa [← hj_eq]
  · intro hj
    exact Or.inr ⟨j, hj, rfl⟩

private theorem finsetDisjUnion_inj {n₁ n₂ : ℕ} {A₁ A₂ : Finset (Fin n₁)}
    {B₁ B₂ : Finset (Fin n₂)} (h : finsetDisjUnion A₁ B₁ = finsetDisjUnion A₂ B₂) :
    A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · ext i
    rw [← finsetDisjUnion_left A₁ B₁ i, h, finsetDisjUnion_left A₂ B₂ i]
  · ext j
    rw [← finsetDisjUnion_right A₁ B₁ j, h, finsetDisjUnion_right A₂ B₂ j]

private theorem card_finsetDisjUnion {n₁ n₂ : ℕ} (A : Finset (Fin n₁)) (B : Finset (Fin n₂)) :
    #(finsetDisjUnion A B) = #A + #B := by
  dsimp only [finsetDisjUnion]
  have hdisj : Disjoint (A.image (Fin.castAdd n₂)) (B.image (Fin.natAdd n₁)) := by
    rw [disjoint_left]
    intro x hx₁ hx₂
    rcases mem_image.mp hx₁ with ⟨i, _, rfl⟩
    rcases mem_image.mp hx₂ with ⟨j, _, hEq⟩
    have hv : (Fin.natAdd n₁ j).val = (Fin.castAdd n₂ i).val :=
      congr_arg (@Fin.val (n₁ + n₂)) hEq
    simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
    have := i.isLt
    omega
  have hinj_cast : Function.Injective (Fin.castAdd n₂ : Fin n₁ → Fin (n₁ + n₂)) := by
    intro i₁ i₂ h
    have hv : (Fin.castAdd n₂ i₁).val = (Fin.castAdd n₂ i₂).val :=
      congr_arg (@Fin.val (n₁ + n₂)) h
    simp only [Fin.val_castAdd] at hv
    exact Fin.ext hv
  have hinj_nat : Function.Injective (Fin.natAdd n₁ : Fin n₂ → Fin (n₁ + n₂)) := by
    intro j₁ j₂ h
    have hv : (Fin.natAdd n₁ j₁).val = (Fin.natAdd n₁ j₂).val :=
      congr_arg (@Fin.val (n₁ + n₂)) h
    simp only [Fin.val_natAdd] at hv
    exact Fin.ext (by omega)
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ hinj_cast,
    card_image_of_injective _ hinj_nat]

private theorem uniform_threeSunflowerFree_eq_of_petal_eq {n d : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : ¬ Cslib.ContainsSunflower 3 ℱ) (hunif : ∀ X ∈ ℱ, #X = d)
    {X₁ X₂ X₃ : Finset (Fin n)} (h₁ : X₁ ∈ ℱ) (h₂ : X₂ ∈ ℱ) (h₃ : X₃ ∈ ℱ)
    (h12 : X₁ ∩ X₂ = X₂ ∩ X₃) (h23 : X₂ ∩ X₃ = X₁ ∩ X₃) : X₁ = X₂ ∧ X₂ = X₃ := by
  have hunif_sub_eq : ∀ {U V : Finset (Fin n)}, U ∈ ℱ → V ∈ ℱ → U ⊆ V → U = V :=
    fun hU hV hsub => eq_of_subset_of_card_le hsub (by rw [hunif _ hU, hunif _ hV])
  by_cases hX12 : X₁ = X₂
  · refine ⟨hX12, ?_⟩
    subst hX12
    have hsub : X₁ ⊆ X₃ := inter_eq_left.mp (by simpa only [inter_self] using h12.symm)
    exact hunif_sub_eq h₁ h₃ hsub
  · by_cases hX23 : X₂ = X₃
    · exfalso
      subst hX23
      have hsub : X₂ ⊆ X₁ :=
        inter_eq_left.mp (by rw [inter_comm X₁ X₂] at h12; simpa only [inter_self] using h12)
      exact hX12 (hunif_sub_eq h₂ h₁ hsub).symm
    · by_cases hX13 : X₁ = X₃
      · exfalso
        subst hX13
        have hsub : X₁ ⊆ X₂ :=
          inter_eq_left.mp (by rw [inter_comm X₁ X₂]; simpa only [inter_self] using h23)
        exact hX12 (hunif_sub_eq h₁ h₂ hsub)
      · exact absurd ⟨h12, h23⟩
          ((not_containsSunflower_three_iff ℱ).mp hℱ X₁ h₁ X₂ h₂ X₃ h₃ hX12 hX23 hX13)

private theorem finsetDisjUnion_inter_eq {n₁ n₂ : ℕ} {A₁ A₂ A₃ A₄ : Finset (Fin n₁)}
    {B₁ B₂ B₃ B₄ : Finset (Fin n₂)}
    (h : finsetDisjUnion A₁ B₁ ∩ finsetDisjUnion A₂ B₂ =
      finsetDisjUnion A₃ B₃ ∩ finsetDisjUnion A₄ B₄) :
    A₁ ∩ A₂ = A₃ ∩ A₄ ∧ B₁ ∩ B₂ = B₃ ∩ B₄ := by
  constructor
  · ext i
    simpa only [mem_inter, finsetDisjUnion_left] using Finset.ext_iff.mp h (Fin.castAdd n₂ i)
  · ext j
    simpa only [mem_inter, finsetDisjUnion_right] using Finset.ext_iff.mp h (Fin.natAdd n₁ j)

/-- Coordinate-disjoint product powers of a uniform `3`-sunflower-free family: given a `d`-uniform
family `ℬ` of `c` subsets of `Fin b` with `¬ Cslib.ContainsSunflower 3 ℬ`, constructs for every
`m : ℕ` a `(d * m)`-uniform family `ℱ` of `c ^ m` subsets of `Fin (b * m)` with
`¬ Cslib.ContainsSunflower 3 ℱ`. -/
theorem exists_uniform_threeSunflowerFree_pow {b d c : ℕ}
    {ℬ : Finset (Finset (Fin b))} (hℬ_sf : ¬ Cslib.ContainsSunflower 3 ℬ)
    (hℬ_unif : ∀ X ∈ ℬ, #X = d) (hℬ_card : #ℬ = c) (m : ℕ) :
    ∃ ℱ : Finset (Finset (Fin (b * m))),
      ¬ Cslib.ContainsSunflower 3 ℱ ∧ (∀ X ∈ ℱ, #X = d * m) ∧ #ℱ = c ^ m := by
  induction m with
  | zero =>
    refine ⟨{∅}, ?_, ?_, by simp only [card_singleton, pow_zero]⟩
    · rintro ⟨S, hS, hcard, _⟩
      have hle : #S ≤ 1 := (card_le_card hS).trans (by simp only [card_singleton, le_refl])
      omega
    · intro X hX
      rw [mem_singleton.mp hX, card_empty, mul_zero]
  | succ m ih =>
    obtain ⟨ℱ, hℱ_sf, hℱ_unif, hℱ_card⟩ := ih
    let f : Finset (Fin (b * m)) × Finset (Fin b) → Finset (Fin (b * m + b)) :=
      fun q => finsetDisjUnion q.fst q.snd
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hEq
      obtain ⟨h₁, h₂⟩ := finsetDisjUnion_inj hEq
      exact Prod.ext h₁ h₂
    refine ⟨(ℱ ×ˢ ℬ).image f, ?_, ?_, ?_⟩
    · rw [not_containsSunflower_three_iff]
      intro U₁ hU₁ U₂ hU₂ U₃ hU₃ h12_ne _ _ ⟨hI12, hI23⟩
      rcases mem_image.mp hU₁ with ⟨q₁, hq₁, rfl⟩
      rcases mem_image.mp hU₂ with ⟨q₂, hq₂, rfl⟩
      rcases mem_image.mp hU₃ with ⟨q₃, hq₃, rfl⟩
      rcases mem_product.mp hq₁ with ⟨hA₁, hB₁⟩
      rcases mem_product.mp hq₂ with ⟨hA₂, hB₂⟩
      rcases mem_product.mp hq₃ with ⟨hA₃, hB₃⟩
      obtain ⟨hA_pet1, hB_pet1⟩ := finsetDisjUnion_inter_eq hI12
      obtain ⟨hA_pet2, hB_pet2⟩ := finsetDisjUnion_inter_eq hI23
      obtain ⟨hAeq12, _⟩ := uniform_threeSunflowerFree_eq_of_petal_eq hℱ_sf hℱ_unif
        hA₁ hA₂ hA₃ hA_pet1 hA_pet2
      obtain ⟨hBeq12, _⟩ := uniform_threeSunflowerFree_eq_of_petal_eq hℬ_sf hℬ_unif
        hB₁ hB₂ hB₃ hB_pet1 hB_pet2
      exact h12_ne (congr_arg f (Prod.ext hAeq12 hBeq12))
    · intro X hX
      rcases mem_image.mp hX with ⟨q, hq, rfl⟩
      rcases mem_product.mp hq with ⟨hA, hB⟩
      dsimp only [f]
      rw [card_finsetDisjUnion, hℱ_unif q.fst hA, hℬ_unif q.snd hB, Nat.mul_succ]
    · rw [card_image_of_injective _ hf_inj, card_product, hℱ_card, hℬ_card, pow_succ]

/-- **Explicit `3 ^ m` `(2 * m)`-uniform `3`-sunflower-free family on `Fin (3 * m)`**
(base `3^(1/3) ≈ 1.4422`, improving on the `2 ^ m` graph family on `Fin (2 * m)` from
`Cslib.Sunflower.graphFamily` whose base is `2^(1/2) ≈ 1.4142`). -/
theorem exists_threeSunflowerFree_three_pow (m : ℕ) :
    ∃ 𝒢 : Finset (Finset (Fin (3 * m))),
      ¬ Cslib.ContainsSunflower 3 𝒢 ∧ (∀ X ∈ 𝒢, #X = 2 * m) ∧ #𝒢 = 3 ^ m := by
  let base₃ : Finset (Finset (Fin 3)) := {{0, 1}, {1, 2}, {0, 2}}
  have hb₃_sf : ¬ Cslib.ContainsSunflower 3 base₃ :=
    (not_containsSunflower_three_iff base₃).mpr (by decide)
  have hb₃_unif : ∀ X ∈ base₃, #X = 2 := by decide
  have hb₃_card : #base₃ = 3 := by decide
  exact exists_uniform_threeSunflowerFree_pow hb₃_sf hb₃_unif hb₃_card m

end Cslib.Combinatorics.SliceRankMethod
