/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# Extended Ternary Golay `[12, 6, 6]_3` Code, `G_{11}`, and Witt `S(5, 6, 12)`

This module constructs Pless's Paley-`5` symmetry extended ternary Golay `[12, 6, 6]_3` code
(`extTernaryGolay12`) as the row space of `[I_6 | A_5]` over `ZMod 3`, where `A_5` is the
symmetric `6 × 6` Paley-`5` conference matrix (`A_5^T = A_5`, `A_5^2 = -I_6`).

It proves that `extTernaryGolay12` is a `6`-dimensional self-dual ternary code with weights
divisible by `3`, minimum weight `6`, and exact weight distribution `(1, 264, 440, 24)`, that
puncturing at any coordinate yields a `2`-perfect `[11, 6, 5]_3` ternary Golay code
(`exists_ternaryGolay11_perfect`), and that the supports of its `264` weight-`6` codewords form
the `132`-hexad Witt Steiner system `S(5, 6, 12)` (`exists_steinerSystem_5_6_12`).

## Main definitions

* `Cslib.Code.TietavainenGolay.paley5Entry`: entries of the symmetric `6 × 6` Paley-`5`
  conference matrix over `ZMod 3`.
* `Cslib.Code.TietavainenGolay.extTernaryGolay12`: Pless's extended ternary Golay `[12, 6, 6]_3`
  symmetry code.

## Main results

* `Cslib.Code.TietavainenGolay.exists_ternaryGolay11_perfect`: existence of a `2`-perfect linear
  `[11, 6, 5]_3` ternary Golay code obtained by puncturing `extTernaryGolay12`.
* `Cslib.Code.TietavainenGolay.exists_steinerSystem_5_6_12`: existence of the `132`-hexad Witt
  Steiner system `S(5, 6, 12)`.
* `Cslib.Code.TietavainenGolay.extTernaryGolay12_properties`: dimension `6`, self-duality,
  weights divisible by `3`, minimum weight `6`, and exact weight enumerator `(1, 264, 440, 24)`.

## Implementation notes

* Self-duality and minimum weight `6` follow algebraically from `A_5^T = A_5` and `A_5^2 = -I_6`
  without enumerating all `3^6 = 729` codewords.
* Existence of a hexad containing any `5`-subset `T` uses a counting argument on the `16`
  ternary words supported on `T \ {p}` versus the at most `6` codewords of weight `6` avoiding
  `p`, factored into reusable lemmas (`card_hexads_avoiding_le_three`,
  `card_ternaryWords_supported_on`, `card_bad_hexad_codewords_le_six`).
-/

assert_not_exists Real

public section

namespace Cslib.Code.TietavainenGolay

open Finset

universe u

/-! ### Paley-5 Symmetry Construction and Core Code Invariants -/

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Symmetric `6 × 6` Paley-5 conference matrix entry over `ZMod 3` (`A^T = A`, `A^2 = -I_6`). -/
@[expose] def paley5Entry (r c : Fin 6) : ZMod 3 :=
  if r = c then 0
  else if r.val = 0 ∨ c.val = 0 then 1
  else if (c.val + 5 - r.val) % 5 = 1 ∨ (c.val + 5 - r.val) % 5 = 4 then 1
  else 2

/-- Extended ternary Golay `[12, 6, 6]_3` symmetry code `rowSpace [I_6 | A_5]`. -/
@[expose] def extTernaryGolay12 : Submodule (ZMod 3) (Fin 12 → ZMod 3) :=
  Submodule.span (ZMod 3)
    (Set.range fun r : Fin 6 => fun j : Fin 12 =>
      if hj : j.val < 6 then (if j.val = r.val then 1 else 0)
      else paley5Entry r ⟨j.val - 6, by omega⟩)

section Paley5

private def paleyGen (r : Fin 6) : Fin 12 → ZMod 3 :=
  fun j =>
    if hj : j.val < 6 then (if j.val = r.val then 1 else 0)
    else paley5Entry r ⟨j.val - 6, by omega⟩

private def golay12Map : (Fin 6 → ZMod 3) →ₗ[ZMod 3] (Fin 12 → ZMod 3) where
  toFun u := ∑ r : Fin 6, u r • paleyGen r
  map_add' u v := by
    simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' s u := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, RingHom.id_apply]

private lemma range_golay12Map : LinearMap.range golay12Map = extTernaryGolay12 := by
  unfold extTernaryGolay12
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    change ∑ r : Fin 6, u r • paleyGen r ∈ _
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (show paleyGen r ∈ Set.range paleyGen from ⟨r, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    refine ⟨(Pi.single r (1 : ZMod 3) : Fin 6 → ZMod 3), ?_⟩
    change ∑ s : Fin 6, (Pi.single r (1 : ZMod 3) : Fin 6 → ZMod 3) s • paleyGen s = paleyGen r
    simp [Pi.single_apply]

private lemma golay12Map_left (u : Fin 6 → ZMod 3) (i : Fin 6) :
    golay12Map u ⟨i.val, by omega⟩ = u i := by
  change ∑ r : Fin 6, u r * paleyGen r ⟨i.val, by omega⟩ = u i
  rw [Finset.sum_eq_single i]
  · simp [paleyGen, i.isLt]
  · intro r _ hne
    have hval : i.val ≠ r.val := fun h => hne (Fin.ext h.symm)
    simp [paleyGen, i.isLt, hval]
  · intro h
    exact absurd (mem_univ i) h

private lemma golay12Map_right (u : Fin 6 → ZMod 3) (k : Fin 6) :
    golay12Map u ⟨6 + k.val, by omega⟩ = ∑ r : Fin 6, u r * paley5Entry r k := by
  change ∑ r : Fin 6, u r * paleyGen r ⟨6 + k.val, by omega⟩ = _
  refine Finset.sum_congr rfl fun r _ => ?_
  have h6 : ¬ (6 + k.val < 6) := by omega
  simp [paleyGen, h6]

private lemma golay12Map_injective : Function.Injective golay12Map := by
  intro u v h
  funext i
  rw [← golay12Map_left u i, ← golay12Map_left v i, h]

private lemma paley5Entry_symm (r c : Fin 6) : paley5Entry r c = paley5Entry c r := by
  fin_cases r <;> fin_cases c <;> decide

private lemma paley5Entry_dot (r c : Fin 6) :
    ∑ k : Fin 6, paley5Entry r k * paley5Entry c k = if r = c then 2 else 0 := by
  fin_cases r <;> fin_cases c <;> decide

private lemma paley5Entry_eq_zero_iff (r c : Fin 6) : paley5Entry r c = 0 ↔ r = c := by
  fin_cases r <;> fin_cases c <;> decide

private lemma sum_fin12_split {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    (∑ i : Fin 12, f i) =
      (∑ i : Fin 6, f ⟨i.val, by omega⟩) + (∑ i : Fin 6, f ⟨6 + i.val, by omega⟩) := by
  have h := Fin.sum_univ_add (f := fun i : Fin (6 + 6) => f ⟨i.val, by omega⟩)
  simpa [Fin.natAdd, Fin.castAdd, Nat.add_comm] using h

private lemma paleyGen_orth (r c : Fin 6) : dotProduct (paleyGen r) (paleyGen c) = 0 := by
  unfold dotProduct
  rw [sum_fin12_split]
  have hleft : ∑ i : Fin 6, paleyGen r ⟨i.val, by omega⟩ * paleyGen c ⟨i.val, by omega⟩ =
      if r = c then 1 else 0 := by
    by_cases hrc : r = c
    · subst hrc
      simp only [ite_true]
      rw [Finset.sum_eq_single r]
      · simp [paleyGen, r.isLt]
      · intro i _ hne
        have hval : i.val ≠ r.val := fun h => hne (Fin.ext h)
        simp [paleyGen, i.isLt, hval]
      · intro h
        exact absurd (mem_univ r) h
    · simp only [hrc, ite_false]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hir : i.val = r.val
      · have hrc' : r.val ≠ c.val := fun h => hrc (Fin.ext h)
        simp [paleyGen, hir, hrc']
      · simp [paleyGen, hir]
  have hright : ∑ i : Fin 6, paleyGen r ⟨6 + i.val, by omega⟩ * paleyGen c ⟨6 + i.val, by omega⟩ =
      if r = c then 2 else 0 := by
    have h6 : ∀ i : Fin 6, ¬ (6 + i.val < 6) := fun i => by omega
    simpa [paleyGen, h6] using paley5Entry_dot r c
  rw [hleft, hright]
  split_ifs <;> decide

private lemma zmod3_two_ne_zero : (2 : ZMod 3) ≠ 0 := by decide

private lemma zmod3_two_eq_neg_one : (2 : ZMod 3) = -1 := by decide

private lemma zmod3_mul_two_eq_zero {a : ZMod 3} (h : 2 * a = 0) : a = 0 := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)

private lemma zmod3_mul_two_ne_zero_iff (a : ZMod 3) : (2 : ZMod 3) * a ≠ 0 ↔ a ≠ 0 := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> decide

private lemma zmod3_eq_or_eq_neg {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) : a = b ∨ a = -b := by
  rcases zmod3_cases a with rfl | rfl | rfl <;> rcases zmod3_cases b with rfl | rfl | rfl <;>
    first | exact absurd rfl ha | exact absurd rfl hb | decide

private lemma zmod3_eq_zero_of_eq_neg {a : ZMod 3} (h : a = -a) : a = 0 := by
  rcases zmod3_cases a with rfl | rfl | rfl
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)

private lemma paleyGen1_at6_ne_zero : paleyGen 1 ⟨6, by omega⟩ ≠ 0 := by decide

private lemma zmod3_dotProduct_self {m : ℕ} (c : Fin m → ZMod 3) :
    dotProduct c c = (codeWordWeight c : ZMod 3) := by
  unfold dotProduct codeWordWeight
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zmod3_cases (c i) with hx | hx | hx <;> rw [hx] <;> decide

/-- The weight of `golay12Map u` splits into the weight of `u` plus the weight of `u · A_5`. -/
private lemma golay12Map_weight_split (u : Fin 6 → ZMod 3) :
    codeWordWeight (golay12Map u) =
      codeWordWeight u +
      codeWordWeight (fun k : Fin 6 => ∑ r : Fin 6, u r * paley5Entry r k) := by
  unfold codeWordWeight
  simp_rw [Finset.card_filter]
  rw [sum_fin12_split]
  have hL : ∑ i : Fin 6, (if golay12Map u ⟨i.val, by omega⟩ ≠ 0 then 1 else 0) =
      ∑ i : Fin 6, if u i ≠ 0 then 1 else 0 :=
    Finset.sum_congr rfl fun i _ => by rw [golay12Map_left]
  have hR : ∑ k : Fin 6, (if golay12Map u ⟨6 + k.val, by omega⟩ ≠ 0 then 1 else 0) =
      ∑ k : Fin 6, if (∑ r : Fin 6, u r * paley5Entry r k) ≠ 0 then 1 else 0 :=
    Finset.sum_congr rfl fun k _ => by rw [golay12Map_right]
  rw [hL, hR]

/-- Every weight-`1` message vector encodes to a weight-`6` ternary Golay codeword. -/
private lemma golay12Map_weight_of_weight_one (u : Fin 6 → ZMod 3) (hu1 : codeWordWeight u = 1) :
    codeWordWeight (golay12Map u) = 6 := by
  obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hu1
  have hur0 : u r₀ ≠ 0 := by
    have hmem : r₀ ∈ univ.filter fun i => u i ≠ 0 := by
      rw [hr₀]
      exact mem_singleton_self r₀
    exact (Finset.mem_filter.mp hmem).right
  have hu_other : ∀ r : Fin 6, r ≠ r₀ → u r = 0 := by
    intro r hne
    by_contra hnz
    have hmem : r ∈ univ.filter fun i => u i ≠ 0 := Finset.mem_filter.mpr ⟨mem_univ r, hnz⟩
    rw [hr₀, mem_singleton] at hmem
    exact hne hmem
  rw [golay12Map_weight_split, hu1]
  have hv5 : codeWordWeight (fun k : Fin 6 => ∑ r : Fin 6, u r * paley5Entry r k) = 5 := by
    have hfilt : (univ.filter fun k : Fin 6 =>
        (∑ r : Fin 6, u r * paley5Entry r k) ≠ 0) = univ.erase r₀ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, mem_erase]
      rw [Finset.sum_eq_single r₀ (fun r _ hne => by rw [hu_other r hne, zero_mul])
        (fun h => absurd (mem_univ r₀) h)]
      rw [mul_ne_zero_iff]
      simp [hur0, paley5Entry_eq_zero_iff, ne_comm]
    unfold codeWordWeight
    rw [hfilt, Finset.card_erase_of_mem (mem_univ r₀)]
    decide
  rw [hv5]

/-- Applying `A_5` twice scales a vector by `2 = -1` over `ZMod 3`. -/
private lemma paley5_sq_mul (u : Fin 6 → ZMod 3) :
    (fun i : Fin 6 => ∑ k : Fin 6, (∑ r : Fin 6, u r * paley5Entry r k) * paley5Entry k i) =
      fun i => 2 * u i := by
  funext i
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc ∑ r : Fin 6, ∑ k : Fin 6, u r * paley5Entry r k * paley5Entry k i
      = ∑ r : Fin 6, u r * ∑ k : Fin 6, paley5Entry r k * paley5Entry i k := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [paley5Entry_symm k i, mul_assoc]
    _ = ∑ r : Fin 6, u r * (if r = i then 2 else 0) := by
        refine Finset.sum_congr rfl fun r _ => by rw [paley5Entry_dot]
    _ = 2 * u i := by simp [mul_comm]

/-- Core structural invariants of the extended ternary Golay code `extTernaryGolay12`. -/
private structure ExtTernaryGolayCore : Prop where
  finrank_eq : Module.finrank (ZMod 3) extTernaryGolay12 = 6
  selfDual : ∀ y : Fin 12 → ZMod 3,
    (∀ c ∈ extTernaryGolay12, dotProduct c y = 0) ↔ y ∈ extTernaryGolay12
  dvd_three_weight : ∀ c ∈ extTernaryGolay12, 3 ∣ codeWordWeight c
  minWeight_ge : ∀ c ∈ extTernaryGolay12, c ≠ 0 → 6 ≤ codeWordWeight c

private lemma extTernaryGolay12_core : ExtTernaryGolayCore := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  -- Establish dimension `6`, self-duality, and weight divisibility by `3`.
  have hfr : Module.finrank (ZMod 3) extTernaryGolay12 = 6 := by
    rw [← range_golay12Map, LinearMap.finrank_range_of_inj golay12Map_injective,
      Module.finrank_fin_fun]
  have horth : ∀ u v : Fin 6 → ZMod 3, dotProduct (golay12Map u) (golay12Map v) = 0 := by
    intro u v
    change dotProduct (∑ r : Fin 6, u r • paleyGen r) (∑ c : Fin 6, v c • paleyGen c) = 0
    rw [sum_dotProduct]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [smul_dotProduct, dotProduct_sum]
    rw [Finset.sum_eq_zero fun c _ => by rw [dotProduct_smul, paleyGen_orth, smul_zero], smul_zero]
  have hdual : ∀ y : Fin 12 → ZMod 3,
      (∀ c ∈ extTernaryGolay12, dotProduct c y = 0) ↔ y ∈ extTernaryGolay12 := by
    rw [← range_golay12Map]
    exact selfDual_of_range_injective golay12Map golay12Map_injective rfl horth
  have hwt3 : ∀ c ∈ extTernaryGolay12, 3 ∣ codeWordWeight c := by
    intro c hc
    have h0 : dotProduct c c = 0 := (hdual c).mpr hc c hc
    rw [zmod3_dotProduct_self, ZMod.natCast_eq_zero_iff] at h0
    exact h0
  -- Rule out weight-`3` codewords using `golay12Map_weight_of_weight_one` and `A_5^2 = 2 I_6`.
  have hmin6 : ∀ c ∈ extTernaryGolay12, c ≠ 0 → 6 ≤ codeWordWeight c := by
    intro c hc hne
    have h3 := hwt3 c hc
    have hpos : 0 < codeWordWeight c := Nat.pos_of_ne_zero (mt codeWordWeight_eq_zero.mp hne)
    by_contra hlt
    have hwc3 : codeWordWeight c = 3 := by omega
    rw [← range_golay12Map] at hc
    obtain ⟨u, rfl⟩ := hc
    set v : Fin 6 → ZMod 3 := fun k => ∑ r : Fin 6, u r * paley5Entry r k
    have hsum : codeWordWeight u + codeWordWeight v = 3 := by
      rw [← golay12Map_weight_split u, hwc3]
    by_cases hu : codeWordWeight u ≤ 1
    · have hu1 : codeWordWeight u = 1 := by
        by_contra hne1
        have hu0 : u = 0 := codeWordWeight_eq_zero.mp (by omega)
        exact hne (by rw [hu0, map_zero])
      have h6 := golay12Map_weight_of_weight_one u hu1
      omega
    · have hswap : (fun i : Fin 6 => ∑ k : Fin 6, v k * paley5Entry k i) =
          fun i => 2 * u i := paley5_sq_mul u
      have hv1 : codeWordWeight v = 1 := by
        by_contra hne1
        have hv0 : v = 0 := codeWordWeight_eq_zero.mp (by omega)
        have hu0 : u = 0 := by
          funext i
          have h0 : 2 * u i = 0 := by simpa [hv0] using (congr_fun hswap i).symm
          exact zmod3_mul_two_eq_zero h0
        exact hne (by rw [hu0, map_zero])
      have hwt2u : codeWordWeight (fun i : Fin 6 => (2 : ZMod 3) * u i) = codeWordWeight u := by
        unfold codeWordWeight
        congr 1
        ext i
        simp only [mem_filter, mem_univ, true_and]
        exact zmod3_mul_two_ne_zero_iff (u i)
      have hv6 := golay12Map_weight_of_weight_one v hv1
      rw [golay12Map_weight_split v, hswap, hwt2u] at hv6
      omega
  exact ⟨hfr, hdual, hwt3, hmin6⟩

end Paley5

/-! ### Punctured `G_{11}`, Witt Hexads `S(5, 6, 12)`, and Weight Distribution -/

section TernaryGolaySteiner

private lemma ternaryGolay11_at (p : Fin 12) :
    IsLinearPerfectCode 3 11 6 5 2 (extTernaryGolay12.map (punctureLin (ZMod 3) p)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcore := extTernaryGolay12_core
  exact puncture_perfectCode_at (e := 2) extTernaryGolay12 hcore.finrank_eq hcore.minWeight_ge
    (by decide) p

/-- Perfect ternary Golay `[11, 6, 5]_3` code obtained by puncturing `extTernaryGolay12`. -/
theorem exists_ternaryGolay11_perfect :
    ∃ (C : Submodule (ZMod 3) (Fin 11 → ZMod 3)) (Cfin : Finset (Fin 11 → ZMod 3)),
      (∀ x : Fin 11 → ZMod 3, x ∈ Cfin ↔ x ∈ C) ∧
      Module.finrank (ZMod 3) C = 6 ∧
      (∀ c ∈ C, c ≠ 0 → 5 ≤ codeWordWeight c) ∧
      Cfin.card = 3 ^ 6 ∧
      IsPerfectCode 2 Cfin :=
  exists_linear_perfectCode_of_at (ternaryGolay11_at (Fin.last 11))

private lemma codeWordWeight_add_le_dist_add_two_inter {α : Type u} [Zero α] [DecidableEq α]
    {m : ℕ} (x y : Fin m → α) :
    codeWordWeight x + codeWordWeight y ≤
      codeWordDist x y + 2 * (univ.filter fun i : Fin m => x i ≠ 0 ∧ y i ≠ 0).card := by
  unfold codeWordWeight codeWordDist
  simp_rw [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hx : x i = 0 <;> by_cases hy : y i = 0
  · simp [hx, hy]
  · simp [hx, hy, Ne.symm hy]
  · simp [hx, hy]
  · by_cases hxy : x i = y i <;> simp [hx, hy, hxy]

private def supp12 (c : Fin 12 → ZMod 3) : Finset (Fin 12) :=
  univ.filter fun i => c i ≠ 0

private def ternaryGolayW6 [DecidablePred (· ∈ extTernaryGolay12)] : Finset (Fin 12 → ZMod 3) :=
  univ.filter fun c : Fin 12 → ZMod 3 => c ∈ extTernaryGolay12 ∧ codeWordWeight c = 6

private def ternaryGolayHexads [DecidablePred (· ∈ extTernaryGolay12)] :
    Finset (Finset (Fin 12)) :=
  ternaryGolayW6.image supp12

private lemma ternaryGolay12_same_supp {c₁ c₂ : Fin 12 → ZMod 3}
    (h1G : c₁ ∈ extTernaryGolay12) (hw1 : codeWordWeight c₁ = 6)
    (h2G : c₂ ∈ extTernaryGolay12) (hseq : supp12 c₁ = supp12 c₂) :
    c₁ = c₂ ∨ c₁ = -c₂ := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcore := extTernaryGolay12_core
  have hne : (supp12 c₁).Nonempty := Finset.card_pos.mp (by
    change codeWordWeight c₁ > 0
    omega)
  obtain ⟨i₀, hi₀⟩ := hne
  have h1i : c₁ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).right
  have hi₀2 : i₀ ∈ supp12 c₂ := hseq ▸ hi₀
  have h2i : c₂ i₀ ≠ 0 := (Finset.mem_filter.mp hi₀2).right
  let lam : ZMod 3 := c₁ i₀ * (c₂ i₀)⁻¹
  have hdiff_mem : c₁ - lam • c₂ ∈ extTernaryGolay12 :=
    extTernaryGolay12.sub_mem h1G (extTernaryGolay12.smul_mem lam h2G)
  have hdiff_i0 : (c₁ - lam • c₂) i₀ = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lam]
    rw [mul_assoc, inv_mul_cancel₀ h2i, mul_one, sub_self]
  have hdiff_sub : supp12 (c₁ - lam • c₂) ⊆ (supp12 c₁).erase i₀ := by
    intro i hi
    have hnz := (Finset.mem_filter.mp hi).right
    refine Finset.mem_erase.mpr ⟨fun heq => hnz (heq ▸ hdiff_i0), ?_⟩
    by_contra hnot
    have h10 : c₁ i = 0 := by
      simp only [supp12, mem_filter, mem_univ, true_and, not_not] at hnot
      exact hnot
    have h20 : c₂ i = 0 := by
      rw [hseq] at hnot
      simp only [supp12, mem_filter, mem_univ, true_and, not_not] at hnot
      exact hnot
    apply hnz
    simp [h10, h20]
  have hwt_le5 : codeWordWeight (c₁ - lam • c₂) ≤ 5 := by
    calc codeWordWeight (c₁ - lam • c₂)
        ≤ ((supp12 c₁).erase i₀).card := Finset.card_le_card hdiff_sub
      _ = (supp12 c₁).card - 1 := Finset.card_erase_of_mem hi₀
      _ = 5 := by
        change codeWordWeight c₁ - 1 = 5
        omega
  have hdiff0 : c₁ - lam • c₂ = 0 := by
    by_contra hne0
    have h6 := hcore.minWeight_ge _ hdiff_mem hne0
    omega
  have hcl : c₁ = lam • c₂ := sub_eq_zero.mp hdiff0
  have hlam : lam = 1 ∨ lam = 2 := by
    have hlam_ne : lam ≠ 0 := mul_ne_zero h1i (inv_ne_zero h2i)
    rcases zmod3_cases lam with h | h | h
    · exact absurd h hlam_ne
    · exact Or.inl h
    · exact Or.inr h
  rcases hlam with hlam | hlam
  · left
    simpa [hlam] using hcl
  · right
    rw [hcl, hlam]
    funext i
    simp [zmod3_two_eq_neg_one]

private lemma ternaryGolay12_uniq5 {T : Finset (Fin 12)} (hTcard : T.card = 5)
    {c₁ c₂ : Fin 12 → ZMod 3}
    (h1G : c₁ ∈ extTernaryGolay12) (hw1 : codeWordWeight c₁ = 6)
    (h2G : c₂ ∈ extTernaryGolay12) (hw2 : codeWordWeight c₂ = 6)
    (hT1 : T ⊆ supp12 c₁) (hT2 : T ⊆ supp12 c₂) :
    supp12 c₁ = supp12 c₂ := by
  have hcore := extTernaryGolay12_core
  -- Partition `T` by whether `c₁ i = c₂ i` or `c₁ i = -c₂ i`; one side has size `≥ 3`.
  let T1 : Finset (Fin 12) := T.filter fun i => c₁ i = c₂ i
  let T2 : Finset (Fin 12) := T.filter fun i => c₁ i = -c₂ i
  have hTpart : T1.card + T2.card = 5 := by
    rw [← Finset.card_union_of_disjoint]
    · have hun : T1 ∪ T2 = T := by
        ext i
        simp only [mem_union, T1, T2, mem_filter]
        constructor
        · rintro (h | h) <;> exact h.left
        · intro hiT
          have h1i : c₁ i ≠ 0 := (Finset.mem_filter.mp (hT1 hiT)).right
          have h2i : c₂ i ≠ 0 := (Finset.mem_filter.mp (hT2 hiT)).right
          rcases zmod3_eq_or_eq_neg h1i h2i with h | h
          · exact Or.inl ⟨hiT, h⟩
          · exact Or.inr ⟨hiT, h⟩
      rw [hun, hTcard]
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1i : c₁ i ≠ 0 := (Finset.mem_filter.mp (hT1 (Finset.mem_filter.mp hi1).left)).right
      have heq1 := (Finset.mem_filter.mp hi1).right
      have heq2 := (Finset.mem_filter.mp hi2).right
      have h20 : c₂ i = 0 := zmod3_eq_zero_of_eq_neg (heq1.symm.trans heq2)
      exact h1i (heq1.trans h20)
  have hkill : ∀ (s : ZMod 3) (Ts : Finset (Fin 12)),
      s ≠ 0 → Ts ⊆ T → 3 ≤ Ts.card → (∀ i ∈ Ts, c₁ i = s * c₂ i) →
        supp12 c₁ = supp12 c₂ := by
    intro s Ts hs hTsT hTs3 hmatch
    have hdiff_sub : supp12 (c₁ - s • c₂) ⊆ (supp12 c₁ ∪ supp12 c₂) \ Ts := by
      intro i hi
      have hnz := (Finset.mem_filter.mp hi).right
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · by_contra hnot
        simp only [mem_union, supp12, mem_filter, mem_univ, true_and, not_or, not_not] at hnot
        apply hnz
        simp [hnot.left, hnot.right]
      · intro hiTs
        apply hnz
        simp [hmatch i hiTs]
    have hunion_le : (supp12 c₁ ∪ supp12 c₂).card ≤ 7 := by
      have hc1 : (supp12 c₁).card = 6 := hw1
      have hc2 : (supp12 c₂).card = 6 := hw2
      finset_card
    have hwt_le4 : codeWordWeight (c₁ - s • c₂) ≤ 4 := by
      have hsub_u : Ts ⊆ supp12 c₁ ∪ supp12 c₂ :=
        hTsT.trans (hT1.trans Finset.subset_union_left)
      calc codeWordWeight (c₁ - s • c₂)
          ≤ ((supp12 c₁ ∪ supp12 c₂) \ Ts).card := Finset.card_le_card hdiff_sub
        _ = (supp12 c₁ ∪ supp12 c₂).card - Ts.card := Finset.card_sdiff_of_subset hsub_u
        _ ≤ 4 := by omega
    have hdiff0 : c₁ - s • c₂ = 0 := by
      by_contra hne0
      have h6 := hcore.minWeight_ge _ (extTernaryGolay12.sub_mem h1G
        (extTernaryGolay12.smul_mem s h2G)) hne0
      omega
    have hcl : c₁ = s • c₂ := sub_eq_zero.mp hdiff0
    ext i
    simp only [supp12, mem_filter, mem_univ, true_and, hcl, Pi.smul_apply, smul_eq_mul,
      mul_ne_zero_iff]
    exact ⟨fun h => h.right, fun h => ⟨hs, h⟩⟩
  by_cases h3 : 3 ≤ T1.card
  · exact hkill 1 T1 one_ne_zero (Finset.filter_subset _ _) h3 fun i hi => by
      simpa using (Finset.mem_filter.mp hi).right
  · exact hkill 2 T2 zmod3_two_ne_zero (Finset.filter_subset _ _) (by omega) fun i hi => by
      simpa [zmod3_two_eq_neg_one] using (Finset.mem_filter.mp hi).right

/-- At most `3` hexads of `extTernaryGolay12` contain `T \ {p}` while avoiding `p`, because their
`2`-element remainders are pairwise disjoint inside the `7`-element set `univ \ T`. -/
private lemma card_hexads_avoiding_le_three [DecidablePred (· ∈ extTernaryGolay12)]
    {T : Finset (Fin 12)} (hTcard : T.card = 5) {p : Fin 12} (hpT : p ∈ T) :
    (ternaryGolayHexads.filter fun B => T.erase p ⊆ B ∧ p ∉ B).card ≤ 3 := by
  let T' : Finset (Fin 12) := T.erase p
  have hT'card : T'.card = 4 := by
    rw [Finset.card_erase_of_mem hpT, hTcard]
  set ℋ : Finset (Finset (Fin 12)) := ternaryGolayHexads.filter fun B => T' ⊆ B ∧ p ∉ B
  have hdisj : Set.PairwiseDisjoint (ℋ : Set (Finset (Fin 12))) (fun B => B \ T') := by
    intro B₁ hB₁ B₂ hB₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_sdiff.mp hx₁ with ⟨hxB₁, hxT'⟩
    rcases Finset.mem_sdiff.mp hx₂ with ⟨hxB₂, _⟩
    have hT5 : (insert x T').card = 5 := by
      rw [Finset.card_insert_of_notMem hxT', hT'card]
    have h1 := Finset.mem_filter.mp hB₁
    have h2 := Finset.mem_filter.mp hB₂
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp h1.left
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp h2.left
    rcases (Finset.mem_filter.mp hc₁).right with ⟨h1G, hw1⟩
    rcases (Finset.mem_filter.mp hc₂).right with ⟨h2G, hw2⟩
    exact hne (ternaryGolay12_uniq5 hT5 h1G hw1 h2G hw2
      (Finset.insert_subset hxB₁ h1.right.left)
      (Finset.insert_subset hxB₂ h2.right.left))
  have hsub : (ℋ.biUnion fun B => B \ T') ⊆ univ \ T := by
    intro x hx
    obtain ⟨B, hBℋ, hxBT'⟩ := Finset.mem_biUnion.mp hx
    rcases Finset.mem_filter.mp hBℋ with ⟨_, _, hpB⟩
    rcases Finset.mem_sdiff.mp hxBT' with ⟨hxB, hxT'⟩
    refine Finset.mem_sdiff.mpr ⟨mem_univ x, fun hxT => ?_⟩
    by_cases hxp : x = p
    · exact hpB (hxp ▸ hxB)
    · exact hxT' (Finset.mem_erase.mpr ⟨hxp, hxT⟩)
  have hcard_bi : (ℋ.biUnion fun B => B \ T').card = 2 * ℋ.card := by
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ B ∈ ℋ, (B \ T').card = 2 := by
      intro B hBℋ
      rcases Finset.mem_filter.mp hBℋ with ⟨hBℬ, hT'B, _⟩
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hBℬ
      have hw6 : (supp12 c).card = 6 := (Finset.mem_filter.mp hc).right.right
      rw [Finset.card_sdiff_of_subset hT'B, hw6, hT'card]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle : (ℋ.biUnion fun B => B \ T').card ≤ 7 := by
    have hcard_u : (univ \ T).card = 7 := by finset_card
    have hle' := Finset.card_le_card hsub
    omega
  rw [hcard_bi] at hle
  omega

/-- There are exactly `2 ^ 4 = 16` ternary words of length `11` whose support matches a `4`-subset
`T'` not containing `p`. -/
private lemma card_ternaryWords_supported_on {T' : Finset (Fin 12)} (hT'card : T'.card = 4)
    {p : Fin 12} (hpT' : p ∉ T') :
    (univ.filter fun z : Fin 11 → ZMod 3 =>
      ∀ i : Fin 11, (z i ≠ 0 ↔ p.succAbove i ∈ T')).card = 16 := by
  let S' : Finset (Fin 11) := univ.filter fun i : Fin 11 => p.succAbove i ∈ T'
  have hS'card : S'.card = 4 := by
    rw [card_filter_succAbove_mem p T' hpT', hT'card]
  have e :
      {z : Fin 11 → ZMod 3 // z ∈ univ.filter fun z : Fin 11 → ZMod 3 =>
        ∀ i : Fin 11, (z i ≠ 0 ↔ p.succAbove i ∈ T')} ≃ (S' → {a : ZMod 3 // a ≠ 0}) :=
    { toFun := fun z i => ⟨z.val i.val,
        ((Finset.mem_filter.mp z.property).right i.val).mpr
          (Finset.mem_filter.mp i.property).right⟩
      invFun := fun g => ⟨fun i => if hi : i ∈ S' then (g ⟨i, hi⟩).val else 0, by
        refine Finset.mem_filter.mpr ⟨mem_univ _, fun i => ?_⟩
        by_cases hi : i ∈ S'
        · simp [hi, (g ⟨i, hi⟩).property, (Finset.mem_filter.mp hi).right]
        · have hnot : p.succAbove i ∉ T' := fun h =>
            hi (Finset.mem_filter.mpr ⟨mem_univ i, h⟩)
          simp [hi, hnot]⟩
      left_inv := fun z => by
        ext i
        by_cases hi : i ∈ S'
        · simp [hi]
        · simp only [hi, dite_false]
          have hnot : p.succAbove i ∉ T' := fun h =>
            hi (Finset.mem_filter.mpr ⟨mem_univ i, h⟩)
          by_contra hnz
          exact hnot (((Finset.mem_filter.mp z.property).right i).mp (Ne.symm hnz))
      right_inv := fun g => by
        ext i
        simp [i.property] }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_pi]
  simp [hS'card]

/-- Each hexad carries at most `2` weight-`6` codewords (`±c₀`), so `≤ 3` hexads yield `≤ 6`
codewords. -/
private lemma card_bad_hexad_codewords_le_six [DecidablePred (· ∈ extTernaryGolay12)]
    {ℋ : Finset (Finset (Fin 12))} (hℋ : ℋ.card ≤ 3) :
    (ternaryGolayW6.filter fun c => supp12 c ∈ ℋ).card ≤ 6 := by
  have hpart : (ternaryGolayW6.filter fun c => supp12 c ∈ ℋ) =
      ℋ.biUnion fun B => ternaryGolayW6.filter fun c => supp12 c = B := by
    ext c
    simp only [mem_filter, mem_biUnion]
    exact ⟨fun h => ⟨supp12 c, h.right, h.left, rfl⟩,
      fun ⟨B, hB, hcW, hEq⟩ => ⟨hcW, hEq ▸ hB⟩⟩
  rw [hpart, Finset.card_biUnion (pairwiseDisjoint_filter_eq ternaryGolayW6 ℋ supp12)]
  have hterm : ∀ B ∈ ℋ, (ternaryGolayW6.filter fun c => supp12 c = B).card ≤ 2 := by
    intro B _
    by_cases hne : (ternaryGolayW6.filter fun c => supp12 c = B).Nonempty
    · obtain ⟨c₀, hc₀⟩ := hne
      have hc₀W := (Finset.mem_filter.mp hc₀).left
      have hc₀B := (Finset.mem_filter.mp hc₀).right
      rcases (Finset.mem_filter.mp hc₀W).right with ⟨h0G, _⟩
      have hsub2 : (ternaryGolayW6.filter fun c => supp12 c = B) ⊆ ({c₀, -c₀} : Finset _) := by
        intro c hc
        rcases Finset.mem_filter.mp hc with ⟨hcW, hcB⟩
        rcases (Finset.mem_filter.mp hcW).right with ⟨hG, hw6⟩
        simp only [mem_insert, mem_singleton]
        exact ternaryGolay12_same_supp hG hw6 h0G (hcB.trans hc₀B.symm)
      calc (ternaryGolayW6.filter fun c => supp12 c = B).card ≤ ({c₀, -c₀} : Finset _).card :=
            Finset.card_le_card hsub2
        _ ≤ 2 := Finset.card_le_two
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  calc ∑ B ∈ ℋ, (ternaryGolayW6.filter fun c => supp12 c = B).card
      ≤ ∑ _B ∈ ℋ, 2 := Finset.sum_le_sum hterm
    _ = ℋ.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 6 := by omega

private lemma ternaryGolay12_exists5
    {T : Finset (Fin 12)} (hTcard : T.card = 5) :
    ∃ c : Fin 12 → ZMod 3, c ∈ extTernaryGolay12 ∧ codeWordWeight c = 6 ∧ T ⊆ supp12 c := by
  classical
  have hcore := extTernaryGolay12_core
  -- Pick `p ∈ T` and select a weight-`4` word `z` supported on `T' = T \ {p}` that avoids the
  -- `≤ 6` restrictions of weight-`6` codewords vanishing at `p`.
  obtain ⟨p, hpT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let T' : Finset (Fin 12) := T.erase p
  have hT'card : T'.card = 4 := by
    rw [Finset.card_erase_of_mem hpT, hTcard]
  set ℋ : Finset (Finset (Fin 12)) := ternaryGolayHexads.filter fun B => T' ⊆ B ∧ p ∉ B
  let Z : Finset (Fin 11 → ZMod 3) :=
    univ.filter fun z : Fin 11 → ZMod 3 => ∀ i : Fin 11, (z i ≠ 0 ↔ p.succAbove i ∈ T')
  have hZcard : Z.card = 16 :=
    card_ternaryWords_supported_on hT'card (Finset.notMem_erase p T)
  let badC : Finset (Fin 12 → ZMod 3) := ternaryGolayW6.filter fun c => supp12 c ∈ ℋ
  have hbad_le6 : badC.card ≤ 6 :=
    card_bad_hexad_codewords_le_six (card_hexads_avoiding_le_three hTcard hpT)
  let restrictT' : (Fin 12 → ZMod 3) → (Fin 11 → ZMod 3) :=
    fun c i => if p.succAbove i ∈ T' then c (p.succAbove i) else 0
  have hbadImg_le6 : (badC.image restrictT').card ≤ 6 :=
    Finset.card_image_le.trans hbad_le6
  have hex_good : ∃ z ∈ Z, z ∉ badC.image restrictT' := by
    by_contra hall
    push Not at hall
    have hle := Finset.card_le_card (s := Z) (t := badC.image restrictT') hall
    omega
  obtain ⟨z, hzZ, hz_notbad⟩ := hex_good
  -- Decode `z` in the `2`-perfect punctured code `G_{11}` to a weight-`6` codeword `c`.
  have hwt_z : codeWordWeight z = 4 := by
    have hfilt : (univ.filter fun i : Fin 11 => z i ≠ 0) =
        (univ.filter fun i : Fin 11 => p.succAbove i ∈ T') := by
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact (Finset.mem_filter.mp hzZ).right i
    change (univ.filter fun i : Fin 11 => z i ≠ 0).card = 4
    rw [hfilt, card_filter_succAbove_mem p T' (Finset.notMem_erase p T), hT'card]
  obtain ⟨c, hcG, hdist, hc_ne, hfc_le6, hwp⟩ := exists_puncture_closest_codeword
    extTernaryGolay12 p (ternaryGolay11_at p).isPerfectCode (by omega : 2 < codeWordWeight z)
  have hc_ge6 : 6 ≤ codeWordWeight c := hcore.minWeight_ge c hcG hc_ne
  set f := punctureLin (ZMod 3) p
  have h3 := hcore.dvd_three_weight c hcG
  have hwc6 : codeWordWeight c = 6 := by
    split_ifs at hwp <;> omega
  have hcW6 : c ∈ ternaryGolayW6 := Finset.mem_filter.mpr ⟨mem_univ c, hcG, hwc6⟩
  -- Because `z` avoided `badC.image restrictT'`, we must have `c p ≠ 0`.
  have hcp : c p ≠ 0 := by
    intro hcp0
    simp only [hcp0, ne_eq, not_true_eq_false, ite_false, add_zero] at hwp
    have hwfc6 : codeWordWeight (f c) = 6 := by omega
    have hinter_le4 : (univ.filter fun i : Fin 11 => z i ≠ 0 ∧ f c i ≠ 0).card ≤ 4 := by
      rw [← hwt_z]
      exact Finset.card_le_card fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact hi.left
    let D1 : Finset (Fin 11) := univ.filter fun i => f c i ≠ 0 ∧ z i = 0
    let D2 : Finset (Fin 11) := univ.filter fun i => z i ≠ 0 ∧ z i ≠ f c i
    have hD_disj : Disjoint D1 D2 := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_filter.mp h2).right.left (Finset.mem_filter.mp h1).right.right
    have hD_sub : D1 ∪ D2 ⊆ univ.filter fun i => z i ≠ f c i := by
      intro i hi
      simp only [mem_union, D1, D2, mem_filter, mem_univ, true_and] at hi ⊢
      rcases hi with ⟨h1, h2⟩ | ⟨_, h2⟩
      · exact h2.symm ▸ Ne.symm h1
      · exact h2
    have hdist_lb : D1.card + D2.card ≤ codeWordDist z (f c) := by
      rw [← Finset.card_union_of_disjoint hD_disj]
      exact Finset.card_le_card hD_sub
    have hD1_ge2 : 2 ≤ D1.card := by
      have hsplit : D1.card + (univ.filter fun i : Fin 11 => z i ≠ 0 ∧ f c i ≠ 0).card =
          codeWordWeight (f c) := by
        rw [← Finset.card_union_of_disjoint]
        · unfold codeWordWeight
          congr 1
          ext i
          simp only [mem_union, D1, mem_filter, mem_univ, true_and]
          by_cases hz : z i = 0 <;> simp [hz]
        · rw [Finset.disjoint_left]
          intro i h1 h2
          exact (Finset.mem_filter.mp h2).right.left (Finset.mem_filter.mp h1).right.right
      omega
    have hD2_zero : D2.card = 0 := by omega
    have hmatch_z : ∀ i : Fin 11, z i ≠ 0 → z i = f c i := by
      intro i hzi
      by_contra hne
      have hiD2 : i ∈ D2 := Finset.mem_filter.mpr ⟨mem_univ i, hzi, hne⟩
      have hpos := Finset.card_pos.mpr ⟨i, hiD2⟩
      omega
    have hT'sub : T' ⊆ supp12 c := by
      intro q hq
      rcases Finset.mem_erase.mp hq with ⟨hqp, _⟩
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hqp
      have hzi : z i ≠ 0 := ((Finset.mem_filter.mp hzZ).right i).mpr hq
      have heq : z i = c (p.succAbove i) := hmatch_z i hzi
      exact Finset.mem_filter.mpr ⟨mem_univ _, heq ▸ hzi⟩
    have hcbad : c ∈ badC := by
      refine Finset.mem_filter.mpr ⟨hcW6, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨c, hcW6, rfl⟩, hT'sub, ?_⟩⟩
      simp [supp12, hcp0]
    have hres : restrictT' c = z := by
      funext i
      by_cases hi : p.succAbove i ∈ T'
      · have hzi : z i ≠ 0 := ((Finset.mem_filter.mp hzZ).right i).mpr hi
        have heq : z i = c (p.succAbove i) := hmatch_z i hzi
        simp [restrictT', hi, heq.symm]
      · have hzi : z i = 0 := by
          by_contra hnz
          exact hi (((Finset.mem_filter.mp hzZ).right i).mp hnz)
        simp [restrictT', hi, hzi]
    exact hz_notbad (Finset.mem_image.mpr ⟨c, hcbad, hres⟩)
  -- Since `c p ≠ 0` and `wt(f c) = 5` with `dist(z, f c) ≤ 2`, `supp(f c)` covers all of `T'`.
  have hwfc5 : codeWordWeight (f c) = 5 := by
    simp only [hcp, ne_eq, not_false_eq_true, ite_true] at hwp
    omega
  have hinter_eq :
      (univ.filter fun i : Fin 11 => z i ≠ 0 ∧ f c i ≠ 0) =
        (univ.filter fun i : Fin 11 => z i ≠ 0) := by
    have hbound := codeWordWeight_add_le_dist_add_two_inter z (f c)
    exact Finset.eq_of_subset_of_card_le
      (fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact hi.left)
      (by
        change codeWordWeight z ≤ _
        omega)
  have hTsub : T ⊆ supp12 c := by
    intro q hqT
    simp only [supp12, mem_filter, mem_univ, true_and]
    by_cases hqp : q = p
    · exact hqp ▸ hcp
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hqp
      have hi : i ∈ univ.filter fun k : Fin 11 => z k ≠ 0 :=
        Finset.mem_filter.mpr ⟨mem_univ i,
          ((Finset.mem_filter.mp hzZ).right i).mpr (Finset.mem_erase.mpr ⟨hqp, hqT⟩)⟩
      rw [← hinter_eq] at hi
      exact (Finset.mem_filter.mp hi).right.right
  exact ⟨c, hcG, hwc6, hTsub⟩

private lemma hexads_isSteinerSystem [DecidablePred (· ∈ extTernaryGolay12)] :
    ternaryGolayHexads.card = 132 ∧
    ternaryGolayW6.card = 264 ∧
    IsSteinerSystem 5 6 12 ternaryGolayHexads := by
  have hS : IsSteinerSystem 5 6 12 ternaryGolayHexads :=
    isSteinerSystem_codeword_supports extTernaryGolay12
      (fun _ hT => ternaryGolay12_exists5 hT)
      (fun _ hT _ _ h1G hw1 h2G hw2 hT1 hT2 => ternaryGolay12_uniq5 hT h1G hw1 h2G hw2 hT1 hT2)
  have hℬcard : ternaryGolayHexads.card = 132 :=
    card_of_isSteinerSystem_eq hS (by decide) (by decide)
  have hW6card : ternaryGolayW6.card = 264 := by
    have hpart : ternaryGolayW6 =
        ternaryGolayHexads.biUnion fun B => ternaryGolayW6.filter fun c => supp12 c = B := by
      ext c
      simp only [mem_biUnion, mem_filter]
      exact ⟨fun hc => ⟨supp12 c, Finset.mem_image.mpr ⟨c, hc, rfl⟩, hc, rfl⟩,
        fun ⟨_, _, hc, _⟩ => hc⟩
    rw [hpart,
      Finset.card_biUnion (pairwiseDisjoint_filter_eq ternaryGolayW6 ternaryGolayHexads supp12)]
    have hterm : ∀ B ∈ ternaryGolayHexads,
        (ternaryGolayW6.filter fun c => supp12 c = B).card = 2 := by
      intro B hB
      obtain ⟨c₀, hc₀W, rfl⟩ := Finset.mem_image.mp hB
      rcases (Finset.mem_filter.mp hc₀W).right with ⟨h0G, hw0⟩
      have hc₀ne : c₀ ≠ -c₀ := by
        intro hneg
        have h0 : c₀ = 0 := by
          funext i
          exact zmod3_eq_zero_of_eq_neg (congr_fun hneg i)
        rw [h0, codeWordWeight_zero] at hw0
        omega
      have hpair : (ternaryGolayW6.filter fun c => supp12 c = supp12 c₀) = {c₀, -c₀} := by
        ext c
        simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hcW, hseq⟩
          rcases (Finset.mem_filter.mp hcW).right with ⟨hG, hw6⟩
          exact ternaryGolay12_same_supp hG hw6 h0G hseq
        · rintro (rfl | rfl)
          · exact ⟨hc₀W, rfl⟩
          · have hsupp_neg : supp12 (-c₀) = supp12 c₀ := by
              ext i
              simp [supp12]
            refine ⟨Finset.mem_filter.mpr ⟨mem_univ _, extTernaryGolay12.neg_mem h0G, ?_⟩,
              hsupp_neg⟩
            change (supp12 (-c₀)).card = 6
            rw [hsupp_neg]
            exact hw0
      rw [hpair, Finset.card_pair hc₀ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hℬcard]
  exact ⟨hℬcard, hW6card, hS⟩

/-- Witt–Golay Steiner system `S(5, 6, 12)` formed by the `132` hexads of `extTernaryGolay12`. -/
theorem exists_steinerSystem_5_6_12 :
    ∃ ℬ : Finset (Finset (Fin 12)), ℬ.card = 132 ∧ IsSteinerSystem 5 6 12 ℬ := by
  classical
  have h := hexads_isSteinerSystem
  exact ⟨ternaryGolayHexads, h.left, h.right.right⟩

private lemma sum_four_weights (f : ℕ → ℕ) :
    ∑ w ∈ ({0, 6, 9, 12} : Finset ℕ), f w = f 0 + f 6 + f 9 + f 12 := by
  simp [add_assoc]

/-- Extended ternary Golay `[12, 6, 6]_3` properties: dimension `6`, self-duality, weights
divisible by `3`, minimum weight `6`, and exact weight distribution `(1, 264, 440, 24)`. -/
theorem extTernaryGolay12_properties [DecidablePred (· ∈ extTernaryGolay12)] :
    Module.finrank (ZMod 3) extTernaryGolay12 = 6 ∧
    (∀ y : Fin 12 → ZMod 3,
      (∀ c ∈ extTernaryGolay12, dotProduct c y = 0) ↔ y ∈ extTernaryGolay12) ∧
    (∀ c ∈ extTernaryGolay12, 3 ∣ codeWordWeight c) ∧
    (∀ c ∈ extTernaryGolay12, c ≠ 0 → 6 ≤ codeWordWeight c) ∧
    (univ.filter fun c : Fin 12 → ZMod 3 =>
      c ∈ extTernaryGolay12 ∧ codeWordWeight c = 6).card = 264 ∧
    (univ.filter fun c : Fin 12 → ZMod 3 =>
      c ∈ extTernaryGolay12 ∧ codeWordWeight c = 9).card = 440 ∧
    (univ.filter fun c : Fin 12 → ZMod 3 =>
      c ∈ extTernaryGolay12 ∧ codeWordWeight c = 12).card = 24 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcore := extTernaryGolay12_core
  have hA6 : (univ.filter fun c : Fin 12 → ZMod 3 =>
      c ∈ extTernaryGolay12 ∧ codeWordWeight c = 6).card = 264 :=
    hexads_isSteinerSystem.right.left
  have hA0 := card_submodule_weight_zero extTernaryGolay12
  let Gfin : Finset (Fin 12 → ZMod 3) := univ.filter fun c => c ∈ extTernaryGolay12
  have hGcard : Gfin.card = 729 := by
    rw [card_finset_of_submodule, hcore.finrank_eq, ZMod.card]
    rfl
  -- Compute the sum of all codeword weights (`12 * 486 = 5832`) via coordinate projections.
  have hsum_wt : ∑ c ∈ Gfin, codeWordWeight c = 5832 := by
    have hswap : ∑ c ∈ Gfin, codeWordWeight c =
        ∑ i : Fin 12, (Gfin.filter fun c => c i ≠ 0).card := by
      calc ∑ c ∈ Gfin, codeWordWeight c
          = ∑ c ∈ Gfin, ∑ i : Fin 12, if c i ≠ 0 then 1 else 0 := by
            refine Finset.sum_congr rfl fun c _ => by
              unfold codeWordWeight
              rw [Finset.card_filter]
        _ = ∑ i : Fin 12, ∑ c ∈ Gfin, if c i ≠ 0 then 1 else 0 := Finset.sum_comm
        _ = ∑ i : Fin 12, (Gfin.filter fun c => c i ≠ 0).card := by
            refine Finset.sum_congr rfl fun i _ => (Finset.card_filter _ _).symm
    rw [hswap]
    have hcoord : ∀ i : Fin 12, (Gfin.filter fun c => c i ≠ 0).card = 486 := by
      intro i
      let ev : extTernaryGolay12 →ₗ[ZMod 3] ZMod 3 :=
        { toFun := fun c => c.val i
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hsurj : Function.Surjective ev := by
        have hex : ∃ c ∈ extTernaryGolay12, c i ≠ 0 := by
          by_cases hi6 : i.val < 6
          · refine ⟨paleyGen ⟨i.val, hi6⟩, Submodule.subset_span ⟨⟨i.val, hi6⟩, rfl⟩, ?_⟩
            simp [paleyGen, hi6]
          · by_cases hi6eq : i.val = 6
            · refine ⟨paleyGen 1, Submodule.subset_span ⟨1, rfl⟩, ?_⟩
              have hi_eq : i = ⟨6, by omega⟩ := Fin.ext hi6eq
              rw [hi_eq]
              exact paleyGen1_at6_ne_zero
            · refine ⟨paleyGen 0, Submodule.subset_span ⟨0, rfl⟩, ?_⟩
              simp only [paleyGen, hi6, dite_false, paley5Entry]
              have hne : (0 : Fin 6) ≠ ⟨i.val - 6, by omega⟩ := by
                intro h
                have hval := congr_arg Fin.val h
                dsimp at hval
                omega
              simp [hne]
        obtain ⟨c, hcG, hci⟩ := hex
        intro y
        refine ⟨(y * (c i)⁻¹) • ⟨c, hcG⟩, ?_⟩
        change y * (c i)⁻¹ * c i = y
        rw [mul_assoc, inv_mul_cancel₀ hci, mul_one]
      have hker_fr : Module.finrank (ZMod 3) (LinearMap.ker ev) = 5 := by
        have hs := LinearMap.finrank_range_add_finrank_ker ev
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
          hcore.finrank_eq] at hs
        omega
      have hker_card : (Gfin.filter fun c => c i = 0).card = 243 := by
        classical
        have hbij : (Gfin.filter fun c => c i = 0).card = Fintype.card (LinearMap.ker ev) := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun x => ⟨⟨x.val, (Finset.mem_filter.mp
                (Finset.mem_filter.mp x.property).left).right⟩,
                LinearMap.mem_ker.mpr (Finset.mem_filter.mp x.property).right⟩
              invFun := fun y => ⟨y.val.val, Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨mem_univ _, y.val.property⟩,
                  LinearMap.mem_ker.mp y.property⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hbij, Module.card_eq_pow_finrank (K := ZMod 3) (V := LinearMap.ker ev),
          hker_fr, ZMod.card]
        rfl
      have hcomp := Finset.card_filter_add_card_filter_not (s := Gfin) (p := fun c => c i = 0)
      have hne_eq : (Gfin.filter fun c => ¬ c i = 0) = (Gfin.filter fun c => c i ≠ 0) := rfl
      rw [hne_eq, hker_card, hGcard] at hcomp
      omega
    rw [Finset.sum_congr rfl fun i _ => hcoord i, Finset.sum_const, smul_eq_mul]
    rfl
  -- Solve the two linear equations in `(A₉, A₁₂)` from total count `729` and weight sum `5832`.
  have hws : ∀ c ∈ extTernaryGolay12, codeWordWeight c ∈ ({0, 6, 9, 12} : Finset ℕ) := by
    intro c hcG
    have h3 := hcore.dvd_three_weight c hcG
    have hle12 : codeWordWeight c ≤ 12 := codeWordDist_le_length c 0
    have hge6 := weight_zero_or_ge_of_minWeight (hcore.minWeight_ge c hcG)
    simp only [mem_insert, mem_singleton]
    omega
  have hcard_eq := card_filter_mem_eq_sum_weightCount extTernaryGolay12 {0, 6, 9, 12} hws
  have hwt_eq := sum_codeWordWeight_eq_sum_mul_weightCount extTernaryGolay12 {0, 6, 9, 12} hws
  change Gfin.card = _ at hcard_eq
  change ∑ c ∈ Gfin, codeWordWeight c = _ at hwt_eq
  rw [hGcard, sum_four_weights] at hcard_eq
  rw [hsum_wt, sum_four_weights] at hwt_eq
  rw [hA0, hA6] at hcard_eq hwt_eq
  have hA9 : (univ.filter fun c : Fin 12 → ZMod 3 =>
      c ∈ extTernaryGolay12 ∧ codeWordWeight c = 9).card = 440 := by omega
  have hA12 : (univ.filter fun c : Fin 12 → ZMod 3 =>
      c ∈ extTernaryGolay12 ∧ codeWordWeight c = 12).card = 24 := by omega
  exact ⟨hcore.finrank_eq, hcore.selfDual, hcore.dvd_three_weight, hcore.minWeight_ge,
    hA6, hA9, hA12⟩

end TernaryGolaySteiner

end Cslib.Code.TietavainenGolay
