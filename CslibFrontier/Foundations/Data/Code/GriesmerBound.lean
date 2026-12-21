/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import CslibFrontier.Foundations.Data.Nat.CeilDiv.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Zero-`Real` linear-code Griesmer bound

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
core of the **Griesmer bound** (Griesmer 1960; Solomon and Stiffler 1965;
[MacWilliamsSloane1977]): for any linear code `C : Submodule F (ι → F)` over a finite field `F` of
size `q = |F|` whose nonzero codewords all have support size (Hamming weight) at least `d`,
`∑ i ∈ Finset.range (Module.finrank F C), d ⌈/⌉ Fintype.card F ^ i ≤ Fintype.card ι`.

Factored out of `CslibFrontier/Foundations/Data/Code/Griesmer.lean` without importing
`Mathlib.InformationTheory.Hamming` (which pulls in `Real`) so zero-`Real` algebraic complexity
modules can share the exact same Griesmer proof.

## Main results

* `Cslib.Code.sum_card_filter_ne_zero_sub_smul`: coset Hamming-weight sum identity
  `∑ a : F, |{i | (x - a • c) i ≠ 0}| = |F| * |{j | c j = 0 ∧ x j ≠ 0}| +`
  `(|F| - 1) * |{i | c i ≠ 0}|`.
* `Cslib.Code.sum_ceilDiv_pow_le_card_of_forall_card_ne_zero`: zero-`Real` Griesmer bound for any
  linear code over a finite field.

## References

* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Code

open Finset
open scoped BigOperators

private theorem card_zero_subtype_add_card_ne_zero {ι M : Type*} [Fintype ι] [Zero M]
    [DecidableEq M] (c : ι → M) :
    Fintype.card {i : ι // c i = 0} + (univ.filter fun i : ι => c i ≠ 0).card = Fintype.card ι := by
  classical
  rw [Fintype.card_subtype]
  exact card_filter_add_card_filter_not (fun i : ι => c i = 0)

/-- Coset Hamming-weight sum identity over a finite field `F`: summing the support size of
`x - a • c` over all `a : F` yields
`|F| * |{j : {i // c i = 0} | x j ≠ 0}| + (|F| - 1) * |{i | c i ≠ 0}|`. -/
theorem sum_card_filter_ne_zero_sub_smul {ι F : Type*} [Fintype ι] [Field F] [Fintype F]
    [DecidableEq F] (x c : ι → F) :
    ∑ a : F, (univ.filter fun i : ι => (x - a • c) i ≠ 0).card =
      Fintype.card F * (univ.filter fun j : {i : ι // c i = 0} => x j.val ≠ 0).card +
        (Fintype.card F - 1) * (univ.filter fun i : ι => c i ≠ 0).card := by
  classical
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, card_filter]
  rw [sum_comm, ← sum_filter_add_sum_filter_not univ (fun i : ι => c i = 0)]
  congr 1
  · rw [← Finset.sum_subtype (univ.filter fun i : ι => c i = 0) (fun _ => by simp)
        (fun i => if x i ≠ 0 then 1 else 0), mul_sum]
    exact sum_congr rfl fun i hi => by
      simp only [(mem_filter.1 hi).2, mul_zero, sub_zero, sum_const, card_univ, smul_eq_mul]
  · rw [← sum_filter, mul_sum]
    exact sum_congr rfl fun i hi => by
      have hci : c i ≠ 0 := (mem_filter.1 hi).2
      rw [← card_filter, show (univ.filter fun a : F => x i - a * c i ≠ 0) =
          univ.erase (x i / c i) from Finset.ext fun a => by
        simp only [mem_filter, mem_univ, true_and, mem_erase, and_true, ne_eq, sub_eq_zero,
          eq_div_iff hci, eq_comm],
        card_erase_of_mem (mem_univ _), card_univ, mul_one]

private theorem sum_ceilDiv_pow_le_card_of_finrank_card_ne_zero {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] :
    ∀ (k : ℕ) {ι : Type*} [Fintype ι] (C : Submodule F (ι → F)),
      Module.finrank F C = k → ∀ {d : ℕ},
        (∀ x ∈ C, x ≠ 0 → d ≤ (univ.filter fun i : ι => x i ≠ 0).card) →
        ∑ i ∈ range k, d ⌈/⌉ Fintype.card F ^ i ≤ Fintype.card ι
  | 0, _, _, _, _, _, _ => by simp
  | k + 1, ι, _, C, hk, d, hd => by
    classical
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := C) fun hbot =>
      Nat.zero_ne_add_one k (finrank_bot F (ι → F) ▸ hbot ▸ hk)
    obtain ⟨c, hc_mem, hd₀_min⟩ := exists_min_image
      (univ.filter fun x : ι → F => x ∈ C ∧ x ≠ 0) (fun x => #{i : ι | x i ≠ 0})
      ⟨v, mem_filter.2 ⟨mem_univ _, hv, hv0⟩⟩
    obtain ⟨hc, hc0⟩ := (mem_filter.1 hc_mem).2
    set d₀ := #{i : ι | c i ≠ 0}
    have hd_le_d₀ : d ≤ d₀ := hd c hc hc0
    have hq_pos : 0 < Fintype.card F := Fintype.card_pos
    let resMap : C →ₗ[F] ({i : ι // c i = 0} → F) :=
      (LinearMap.funLeft F F (Subtype.val : {i : ι // c i = 0} → ι)).comp C.subtype
    have hcoset_lb (xSub : C) (hne : ∀ a : F, xSub.val - a • c ≠ 0) :
        Fintype.card F * d₀ ≤
          Fintype.card F * #{j : {i : ι // c i = 0} | resMap xSub j ≠ 0} +
            (Fintype.card F - 1) * d₀ := by
      change Fintype.card F * d₀ ≤
        Fintype.card F * #{j : {i : ι // c i = 0} | xSub.val j.val ≠ 0} + _
      rw [← sum_card_filter_ne_zero_sub_smul xSub.val c, ← card_univ, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun a _ =>
        hd₀_min _ (mem_filter.2 ⟨mem_univ _, C.sub_mem xSub.property (C.smul_mem a hc), hne a⟩)
    have hker : LinearMap.ker resMap = F ∙ (⟨c, hc⟩ : C) := le_antisymm
      (fun xSub hxker => by_contra fun hx_not => by
        have hsum_ge := hcoset_lb xSub fun a h0 => hx_not <|
          Submodule.mem_span_singleton.2 ⟨a, Subtype.ext (sub_eq_zero.1 h0).symm⟩
        rw [show resMap xSub = 0 from hxker] at hsum_ge
        simp only [Pi.zero_apply, ne_eq, not_true_eq_false, filter_false, card_empty, mul_zero,
          zero_add] at hsum_ge
        have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
        exact not_lt_of_ge hsum_ge (Nat.mul_lt_mul_of_pos_right (by omega) (by omega)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 (funext fun i => i.property))
    have hfinrank_res : Module.finrank F (LinearMap.range resMap) = k := by
      have hrn := LinearMap.finrank_range_add_finrank_ker resMap
      rw [hker, finrank_span_singleton (show (⟨c, hc⟩ : C) ≠ 0 from
        fun h => hc0 (congrArg Subtype.val h)), hk] at hrn
      omega
    have hmin_res : ∀ y ∈ LinearMap.range resMap, y ≠ 0 →
        d ⌈/⌉ Fintype.card F ≤ #{j : {i : ι // c i = 0} | y j ≠ 0} := by
      rintro _ ⟨xSub, rfl⟩ hy0
      have hsum_ge := hcoset_lb xSub fun a h0 => hy0 <| funext fun i => by
        simpa only [resMap, LinearMap.comp_apply, LinearMap.funLeft_apply, Submodule.coe_subtype,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, i.property, mul_zero, sub_zero,
          Pi.zero_apply] using congrFun h0 i.val
      have : Fintype.card F * d₀ = (Fintype.card F - 1) * d₀ + d₀ := by
        rw [← Nat.add_one_mul, Nat.sub_add_cancel hq_pos]
      exact (ceilDiv_le_iff_le_mul hq_pos).2 (by omega)
    have hih := sum_ceilDiv_pow_le_card_of_finrank_card_ne_zero k
      (LinearMap.range resMap) hfinrank_res hmin_res
    have hcard_zero := card_zero_subtype_add_card_ne_zero c
    rw [sum_range_succ', pow_zero, ceilDiv_one,
      sum_congr rfl fun i _ => by rw [pow_succ', ← Nat.ceilDiv_ceilDiv hq_pos (pow_pos hq_pos i)]]
    omega

/-- **The Griesmer bound** (Griesmer 1960; Solomon and Stiffler 1965; [MacWilliamsSloane1977]),
in strictly zero-`Real` form: for any linear code `C : Submodule F (ι → F)` over a finite field `F`
of size `q = |F|` whose nonzero codewords all have support size (Hamming weight) at least `d`,
`∑ i ∈ Finset.range (Module.finrank F C), d ⌈/⌉ Fintype.card F ^ i ≤ Fintype.card ι`. -/
theorem sum_ceilDiv_pow_le_card_of_forall_card_ne_zero {ι F : Type*} [Fintype ι] [Field F]
    [Fintype F] [DecidableEq F] (C : Submodule F (ι → F)) {d : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ (univ.filter fun i : ι => x i ≠ 0).card) :
    ∑ i ∈ range (Module.finrank F C), d ⌈/⌉ Fintype.card F ^ i ≤ Fintype.card ι :=
  sum_ceilDiv_pow_le_card_of_finrank_card_ne_zero (Module.finrank F C) C rfl hd

end Cslib.Code
