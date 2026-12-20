/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TietavainenPerfectCodesAndGolay.Basic

import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Foundations.LinearAlgebra.Matrix.DotProductSpan
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Totient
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
  change LinearMap.range golay12Map = Submodule.span (ZMod 3) (Set.range paleyGen)
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨u, rfl⟩
    change ∑ r : Fin 6, u r • paleyGen r ∈ _
    refine Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span (show paleyGen r ∈ Set.range paleyGen from ⟨r, rfl⟩)
  · rintro _ ⟨r, rfl⟩
    exact ⟨Pi.single r 1, by simp [golay12Map, Pi.single_apply]⟩

private lemma golay12Map_left (u : Fin 6 → ZMod 3) (i : Fin 6) :
    golay12Map u ⟨i.val, by omega⟩ = u i := by
  simp [golay12Map, paleyGen, i.isLt, ← Fin.ext_iff]

private lemma golay12Map_injective : Function.Injective golay12Map := by
  intro u v h
  funext i
  rw [← golay12Map_left u i, ← golay12Map_left v i, h]

private lemma paley5Entry_dot (r c : Fin 6) :
    ∑ k : Fin 6, paley5Entry r k * paley5Entry c k = if r = c then 2 else 0 := by
  fin_cases r <;> fin_cases c <;> decide

private lemma paley5Entry_eq_zero_iff (r c : Fin 6) : paley5Entry r c = 0 ↔ r = c := by
  fin_cases r <;> fin_cases c <;> decide

private lemma sum_fin12_split {M : Type*} [AddCommMonoid M] (f : Fin 12 → M) :
    (∑ i : Fin 12, f i) =
      (∑ i : Fin 6, f ⟨i.val, by omega⟩) + (∑ i : Fin 6, f ⟨6 + i.val, by omega⟩) := by
  simpa [Fin.natAdd, Fin.castAdd, Nat.add_comm] using
    Fin.sum_univ_add (f := fun i : Fin (6 + 6) => f ⟨i.val, by omega⟩)

/-- The weight of `golay12Map u` splits into the weight of `u` plus the weight of `u · A_5`. -/
private lemma golay12Map_weight_split (u : Fin 6 → ZMod 3) :
    codeWordWeight (golay12Map u) =
      codeWordWeight u +
      codeWordWeight (fun k : Fin 6 => ∑ r : Fin 6, u r * paley5Entry r k) := by
  have hR : ∀ k : Fin 6, golay12Map u ⟨6 + k.val, by omega⟩ =
      ∑ r : Fin 6, u r * paley5Entry r k := fun k => by
    simp [golay12Map, paleyGen, show ¬ 6 + k.val < 6 by omega]
  simp [codeWordWeight, Finset.card_filter, sum_fin12_split, golay12Map_left, hR]

/-- Every weight-`1` message vector encodes to a weight-`6` ternary Golay codeword. -/
private lemma golay12Map_weight_of_weight_one (u : Fin 6 → ZMod 3) (hu1 : codeWordWeight u = 1) :
    codeWordWeight (golay12Map u) = 6 := by
  obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hu1
  have hu_iff : ∀ r, u r ≠ 0 ↔ r = r₀ := by simpa [Finset.ext_iff] using hr₀
  have hsum : ∀ k, (∑ r : Fin 6, u r * paley5Entry r k) = u r₀ * paley5Entry r₀ k := fun k =>
    Finset.sum_eq_single r₀ (fun r _ hne => by simp [not_not.mp ((hu_iff r).not.mpr hne)]) (by simp)
  have hfilt : (univ.filter fun k : Fin 6 => (∑ r : Fin 6, u r * paley5Entry r k) ≠ 0) =
      univ.erase r₀ := by
    ext k
    simp [hsum, (hu_iff r₀).mpr rfl, paley5Entry_eq_zero_iff, ne_comm]
  rw [golay12Map_weight_split, hu1, codeWordWeight, hfilt, Finset.card_erase_of_mem (mem_univ r₀)]
  decide

/-- Applying `A_5` twice scales a vector by `2 = -1` over `ZMod 3`. -/
private lemma paley5_sq_mul (u : Fin 6 → ZMod 3) :
    (fun i : Fin 6 => ∑ k : Fin 6, (∑ r : Fin 6, u r * paley5Entry r k) * paley5Entry k i) =
      fun i => 2 * u i := by
  have hsymm : ∀ r c : Fin 6, paley5Entry r c = paley5Entry c r := by
    intro r c
    fin_cases r <;> fin_cases c <;> decide
  funext i
  simp_rw [Finset.sum_mul, mul_assoc, hsymm _ i]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, paley5Entry_dot, mul_comm]

/-- Core structural invariants of the extended ternary Golay code `extTernaryGolay12`. -/
private structure ExtTernaryGolayCore : Prop where
  finrank_eq : Module.finrank (ZMod 3) extTernaryGolay12 = 6
  selfDual : ∀ y : Fin 12 → ZMod 3,
    (∀ c ∈ extTernaryGolay12, dotProduct c y = 0) ↔ y ∈ extTernaryGolay12
  dvd_three_weight : ∀ c ∈ extTernaryGolay12, 3 ∣ codeWordWeight c
  minWeight_ge : ∀ c ∈ extTernaryGolay12, c ≠ 0 → 6 ≤ codeWordWeight c

private lemma extTernaryGolay12_core : ExtTernaryGolayCore := by
  have hsq : ∀ x : ZMod 3, x * x = if x ≠ 0 then 1 else 0 := by decide
  have hmul2 : ∀ a : ZMod 3, (2 : ZMod 3) * a ≠ 0 ↔ a ≠ 0 := by decide
  have hgen_orth : ∀ r c : Fin 6, dotProduct (paleyGen r) (paleyGen c) = 0 := fun r c => by
    rw [dotProduct, sum_fin12_split]
    have hL : (∑ i : Fin 6, paleyGen r ⟨i.val, by omega⟩ * paleyGen c ⟨i.val, by omega⟩) =
        if r = c then 1 else 0 := by
      simp [paleyGen, ← Fin.ext_iff, eq_comm]
    have hR : (∑ i : Fin 6, paleyGen r ⟨6 + i.val, by omega⟩ * paleyGen c ⟨6 + i.val, by omega⟩) =
        if r = c then 2 else 0 := by
      simpa [paleyGen, show ∀ i : Fin 6, ¬ 6 + i.val < 6 by omega] using paley5Entry_dot r c
    rw [hL, hR]
    split_ifs <;> decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfr : Module.finrank (ZMod 3) extTernaryGolay12 = 6 := by
    rw [← range_golay12Map, LinearMap.finrank_range_of_inj golay12Map_injective,
      Module.finrank_fin_fun]
  have horth : ∀ u v : Fin 6 → ZMod 3, dotProduct (golay12Map u) (golay12Map v) = 0 :=
    fun u v => ForMathlib.dotProduct_eq_zero_of_mem_span
      (Set.forall_mem_range.2 fun r => Set.forall_mem_range.2 (hgen_orth r))
      (range_golay12Map.le ⟨u, rfl⟩) (range_golay12Map.le ⟨v, rfl⟩)
  have hdual : ∀ y : Fin 12 → ZMod 3,
      (∀ c ∈ extTernaryGolay12, dotProduct c y = 0) ↔ y ∈ extTernaryGolay12 :=
    range_golay12Map ▸ selfDual_of_range_injective golay12Map golay12Map_injective rfl horth
  have hwt3 : ∀ c ∈ extTernaryGolay12, 3 ∣ codeWordWeight c := by
    intro c hc
    have h0 : dotProduct c c = 0 := (hdual c).mpr hc c hc
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [dotProduct, codeWordWeight, Finset.card_filter, hsq] using h0
  have hmin6 : ∀ c ∈ extTernaryGolay12, c ≠ 0 → 6 ≤ codeWordWeight c := by
    intro c hc hne
    have h3 := hwt3 c hc
    have hpos : 0 < codeWordWeight c := Nat.pos_of_ne_zero (mt codeWordWeight_eq_zero.mp hne)
    by_contra hlt
    obtain ⟨u, rfl⟩ := range_golay12Map.symm ▸ hc
    have hwc3 : codeWordWeight (golay12Map u) = 3 := by omega
    rw [golay12Map_weight_split u] at hwc3
    set v : Fin 6 → ZMod 3 := fun k => ∑ r : Fin 6, u r * paley5Entry r k
    have hu_ne : u ≠ 0 := fun h0 => hne (by simp [h0])
    have hv_ne : v ≠ 0 := fun h0 => hu_ne <| funext fun i => by
      have h : (∑ k : Fin 6, v k * paley5Entry k i) = 2 * u i := congr_fun (paley5_sq_mul u) i
      rw [h0] at h
      by_contra hnz
      exact (hmul2 (u i)).mpr hnz (by simpa using h.symm)
    have hwu : 0 < codeWordWeight u := Nat.pos_of_ne_zero (mt codeWordWeight_eq_zero.mp hu_ne)
    have hwv : 0 < codeWordWeight v := Nat.pos_of_ne_zero (mt codeWordWeight_eq_zero.mp hv_ne)
    rcases (by omega : codeWordWeight u = 1 ∨ codeWordWeight v = 1) with hu1 | hv1
    · have := golay12Map_weight_of_weight_one u hu1
      omega
    · have hv6 := golay12Map_weight_of_weight_one v hv1
      have hwt2 : codeWordWeight (fun i => (2 : ZMod 3) * u i) = codeWordWeight u := by
        simp [codeWordWeight, hmul2]
      rw [golay12Map_weight_split, paley5_sq_mul, hwt2] at hv6
      omega
  exact ⟨hfr, hdual, hwt3, hmin6⟩

end Paley5

/-! ### Punctured `G_{11}`, Witt Hexads `S(5, 6, 12)`, and Weight Distribution -/

section TernaryGolaySteiner

private lemma ternaryGolay11_at (p : Fin 12) :
    IsLinearPerfectCode 3 11 6 5 2 (extTernaryGolay12.map (punctureLin (ZMod 3) p)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact puncture_perfectCode_at (e := 2) extTernaryGolay12 extTernaryGolay12_core.finrank_eq
    extTernaryGolay12_core.minWeight_ge (by decide) p

/-- Perfect ternary Golay `[11, 6, 5]_3` code obtained by puncturing `extTernaryGolay12`. -/
theorem exists_ternaryGolay11_perfect :
    ∃ (C : Submodule (ZMod 3) (Fin 11 → ZMod 3)) (Cfin : Finset (Fin 11 → ZMod 3)),
      (∀ x : Fin 11 → ZMod 3, x ∈ Cfin ↔ x ∈ C) ∧
      Module.finrank (ZMod 3) C = 6 ∧
      (∀ c ∈ C, c ≠ 0 → 5 ≤ codeWordWeight c) ∧
      Cfin.card = 3 ^ 6 ∧
      IsPerfectCode 2 Cfin :=
  exists_linear_perfectCode_of_at (ternaryGolay11_at (Fin.last 11))

private lemma codeWordWeight_add_mismatch {α : Type u} [Zero α] [DecidableEq α]
    {m : ℕ} (z w : Fin m → α) :
    codeWordWeight w + (univ.filter fun i => z i ≠ 0 ∧ z i ≠ w i).card ≤
      codeWordWeight z + codeWordDist z w ∧
    codeWordWeight w + 2 * (univ.filter fun i => z i ≠ 0 ∧ w i = 0).card ≤
      codeWordWeight z + codeWordDist z w := by
  simp only [codeWordWeight, codeWordDist, Finset.card_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine ⟨Finset.sum_le_sum fun i _ => ?_, Finset.sum_le_sum fun i _ => ?_⟩ <;>
    (by_cases hz : z i = 0 <;> by_cases hw : w i = 0 <;> by_cases hzw : z i = w i <;> simp_all)

private def supp12 (c : Fin 12 → ZMod 3) : Finset (Fin 12) :=
  univ.filter fun i => c i ≠ 0

private def ternaryGolayW6 [DecidablePred (· ∈ extTernaryGolay12)] : Finset (Fin 12 → ZMod 3) :=
  univ.filter fun c : Fin 12 → ZMod 3 => c ∈ extTernaryGolay12 ∧ codeWordWeight c = 6

private def ternaryGolayHexads [DecidablePred (· ∈ extTernaryGolay12)] :
    Finset (Finset (Fin 12)) :=
  ternaryGolayW6.image supp12

private lemma ternaryGolay12_uniq5 {T : Finset (Fin 12)} (hTcard : T.card = 5)
    {c₁ c₂ : Fin 12 → ZMod 3}
    (h1G : c₁ ∈ extTernaryGolay12) (hw1 : codeWordWeight c₁ = 6)
    (h2G : c₂ ∈ extTernaryGolay12) (hw2 : codeWordWeight c₂ = 6)
    (hT1 : T ⊆ supp12 c₁) (hT2 : T ⊆ supp12 c₂) :
    c₁ = c₂ ∨ c₁ = -c₂ := by
  have hpm : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a = 1 * b ∨ a = (-1) * b := by decide
  have hsum := Finset.card_filter_add_card_filter_not (s := T) (p := fun i => c₁ i = 1 * c₂ i)
  have hcompl : (T.filter fun i => ¬ c₁ i = 1 * c₂ i) ⊆ T.filter fun i => c₁ i = (-1) * c₂ i := by
    intro i hi
    simp only [mem_filter] at hi ⊢
    exact ⟨hi.1, (hpm _ _ (Finset.mem_filter.mp (hT1 hi.1)).2
      (Finset.mem_filter.mp (hT2 hi.1)).2).resolve_left hi.2⟩
  obtain ⟨s, hs, hTs3⟩ : ∃ s : ZMod 3, (s = 1 ∨ s = -1) ∧
      3 ≤ (T.filter fun i => c₁ i = s * c₂ i).card := by
    by_cases h3 : 3 ≤ (T.filter fun i => c₁ i = 1 * c₂ i).card
    · exact ⟨1, Or.inl rfl, h3⟩
    · have := Finset.card_le_card hcompl
      exact ⟨-1, Or.inr rfl, by omega⟩
  set Ts : Finset (Fin 12) := T.filter fun i => c₁ i = s * c₂ i
  have hdiff_sub : supp12 (c₁ - s • c₂) ⊆ (supp12 c₁ ∪ supp12 c₂) \ Ts := by
    intro i hi
    simp only [supp12, Ts, mem_sdiff, mem_union, mem_filter, mem_univ, true_and,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_ne_zero] at hi ⊢
    grind
  have hwt_le4 : codeWordWeight (c₁ - s • c₂) ≤ 4 := by
    have hc1 : (supp12 c₁).card = 6 := hw1
    have hc2 : (supp12 c₂).card = 6 := hw2
    have hTsT : Ts ⊆ T := Finset.filter_subset _ _
    have hsub_u : Ts ⊆ supp12 c₁ ∪ supp12 c₂ := hTsT.trans (hT1.trans Finset.subset_union_left)
    have hun : (supp12 c₁ ∪ supp12 c₂).card ≤ 7 := by finset_card
    have hle := Finset.card_le_card hdiff_sub
    rw [Finset.card_sdiff_of_subset hsub_u] at hle
    change (supp12 (c₁ - s • c₂)).card ≤ 4
    omega
  have hdiff0 : c₁ - s • c₂ = 0 := by
    by_contra hne0
    have := extTernaryGolay12_core.minWeight_ge _
      (extTernaryGolay12.sub_mem h1G (extTernaryGolay12.smul_mem s h2G)) hne0
    omega
  rcases hs with rfl | rfl <;> simp [sub_eq_zero.mp hdiff0]

/-- Each hexad carries exactly two weight-`6` codewords, `c₀` and `-c₀`. -/
private lemma card_w6_fiber [DecidablePred (· ∈ extTernaryGolay12)]
    {B : Finset (Fin 12)} (hB : B ∈ ternaryGolayHexads) :
    (ternaryGolayW6.filter fun c => supp12 c = B).card = 2 := by
  obtain ⟨c₀, hc₀W, rfl⟩ := Finset.mem_image.mp hB
  rcases (Finset.mem_filter.mp hc₀W).2 with ⟨h0G, hw0⟩
  have hc₀ne : c₀ ≠ -c₀ := fun hneg => by
    have h0 : c₀ = 0 := funext fun i =>
      (by decide : ∀ a : ZMod 3, a = -a → a = 0) _ (congr_fun hneg i)
    rw [h0, codeWordWeight_zero] at hw0
    omega
  have hpair : (ternaryGolayW6.filter fun c => supp12 c = supp12 c₀) = {c₀, -c₀} := by
    ext c
    simp only [ternaryGolayW6, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun ⟨⟨hG, hw⟩, hs⟩ => ?_, ?_⟩
    · have hc0 : (supp12 c₀).card = 6 := hw0
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (show 0 < (supp12 c₀).card by omega)
      have hT5 : ((supp12 c₀).erase i₀).card = 5 := by
        rw [Finset.card_erase_of_mem hi₀, hc0]
      exact ternaryGolay12_uniq5 hT5 hG hw h0G hw0
        (hs ▸ Finset.erase_subset i₀ _) (Finset.erase_subset i₀ _)
    · rintro (rfl | rfl)
      · exact ⟨⟨h0G, hw0⟩, rfl⟩
      · exact ⟨⟨extTernaryGolay12.neg_mem h0G, by simpa [codeWordWeight] using hw0⟩,
          by simp [supp12]⟩
  rw [hpair, Finset.card_pair hc₀ne]

/-- At most `3` hexads of `extTernaryGolay12` contain `T \ {p}` while avoiding `p`, because their
`2`-element remainders are pairwise disjoint inside the `7`-element set `univ \ T`. -/
private lemma card_hexads_avoiding_le_three [DecidablePred (· ∈ extTernaryGolay12)]
    {T : Finset (Fin 12)} (hTcard : T.card = 5) {p : Fin 12} (hpT : p ∈ T) :
    (ternaryGolayHexads.filter fun B => T.erase p ⊆ B ∧ p ∉ B).card ≤ 3 := by
  let T' : Finset (Fin 12) := T.erase p
  have hT'card : T'.card = 4 := by rw [Finset.card_erase_of_mem hpT, hTcard]
  set ℋ : Finset (Finset (Fin 12)) := ternaryGolayHexads.filter fun B => T' ⊆ B ∧ p ∉ B
  have hdisj : Set.PairwiseDisjoint (ℋ : Set (Finset (Fin 12))) (fun B => B \ T') := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_sdiff.mp hx₁ with ⟨hxB₁, hxT'⟩
    rcases Finset.mem_sdiff.mp hx₂ with ⟨hxB₂, _⟩
    obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB₁).1
    obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB₂).1
    rcases (Finset.mem_filter.mp hc₁).2 with ⟨h1G, hw1⟩
    rcases (Finset.mem_filter.mp hc₂).2 with ⟨h2G, hw2⟩
    have hT5 : (insert x T').card = 5 := by rw [Finset.card_insert_of_notMem hxT', hT'card]
    rcases ternaryGolay12_uniq5 hT5 h1G hw1 h2G hw2
        (Finset.insert_subset hxB₁ (Finset.mem_filter.mp hB₁).2.1)
        (Finset.insert_subset hxB₂ (Finset.mem_filter.mp hB₂).2.1) with rfl | rfl
    · exact hne rfl
    · exact hne (by simp [supp12])
  have hsub : (ℋ.biUnion fun B => B \ T') ⊆ univ \ T := by
    intro x hx
    simp only [mem_biUnion, ℋ, mem_filter, mem_sdiff, T', mem_erase, mem_univ, true_and] at hx ⊢
    grind
  have hterm : ∀ B ∈ ℋ, (B \ T').card = 2 := fun B hB => by
    rcases Finset.mem_filter.mp hB with ⟨hBℬ, hT'B, _⟩
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hBℬ
    have hw6 : (supp12 c).card = 6 := (Finset.mem_filter.mp hc).2.2
    rw [Finset.card_sdiff_of_subset hT'B, hw6, hT'card]
  have hle : (ℋ.biUnion fun B => B \ T').card ≤ (univ \ T).card := Finset.card_le_card hsub
  have hcard_u : (univ \ T).card = 7 := by finset_card
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul] at hle
  omega

/-- There are exactly `2 ^ 4 = 16` ternary words of length `11` whose support matches a `4`-subset
`T'` not containing `p`. -/
private lemma card_ternaryWords_supported_on {T' : Finset (Fin 12)} (hT'card : T'.card = 4)
    {p : Fin 12} (hpT' : p ∉ T') :
    (univ.filter fun z : Fin 11 → ZMod 3 =>
      ∀ i : Fin 11, (z i ≠ 0 ↔ p.succAbove i ∈ T')).card = 16 := by
  let S' : Finset (Fin 11) := univ.filter fun i : Fin 11 => p.succAbove i ∈ T'
  have hS'card : S'.card = 4 := by rw [card_filter_succAbove_mem p T' hpT', hT'card]
  have heq : (univ.filter fun z : Fin 11 → ZMod 3 =>
      ∀ i : Fin 11, (z i ≠ 0 ↔ p.succAbove i ∈ T')) =
      (univ.filter fun z : Fin 11 → ZMod 3 =>
        (univ.filter fun i => z i ≠ (0 : Fin 11 → ZMod 3) i) = S') := by
    ext z
    simp [S', Finset.ext_iff]
  rw [heq, ← Fintype.card_coe, Fintype.card_congr (sphereFiberEquiv (0 : Fin 11 → ZMod 3) S'),
    Fintype.card_pi]
  simp [hS'card]

/-- Each hexad carries at most `2` weight-`6` codewords (`±c₀`), so `≤ 3` hexads yield `≤ 6`
codewords. -/
private lemma card_bad_hexad_codewords_le_six [DecidablePred (· ∈ extTernaryGolay12)]
    {ℋ : Finset (Finset (Fin 12))} (hℋ_sub : ℋ ⊆ ternaryGolayHexads) (hℋ : ℋ.card ≤ 3) :
    (ternaryGolayW6.filter fun c => supp12 c ∈ ℋ).card ≤ 6 := by
  rw [Finset.card_eq_sum_card_fiberwise (s := ternaryGolayW6.filter fun c => supp12 c ∈ ℋ)
    (f := supp12) (t := ℋ) fun c hc => (Finset.mem_filter.mp hc).2]
  have hterm : ∀ B ∈ ℋ, ((ternaryGolayW6.filter fun c => supp12 c ∈ ℋ).filter
      fun c => supp12 c = B).card = 2 := fun B hB => by
    have heq : ((ternaryGolayW6.filter fun c => supp12 c ∈ ℋ).filter fun c => supp12 c = B) =
        ternaryGolayW6.filter fun c => supp12 c = B := by
      ext c
      simp only [mem_filter]
      grind
    rw [heq, card_w6_fiber (hℋ_sub hB)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  omega

private lemma ternaryGolay12_exists5
    {T : Finset (Fin 12)} (hTcard : T.card = 5) :
    ∃ c : Fin 12 → ZMod 3, c ∈ extTernaryGolay12 ∧ codeWordWeight c = 6 ∧ T ⊆ supp12 c := by
  classical
  have hcore := extTernaryGolay12_core
  obtain ⟨p, hpT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let T' : Finset (Fin 12) := T.erase p
  have hT'card : T'.card = 4 := by rw [Finset.card_erase_of_mem hpT, hTcard]
  set ℋ : Finset (Finset (Fin 12)) := ternaryGolayHexads.filter fun B => T' ⊆ B ∧ p ∉ B
  let Z : Finset (Fin 11 → ZMod 3) :=
    univ.filter fun z : Fin 11 → ZMod 3 => ∀ i : Fin 11, (z i ≠ 0 ↔ p.succAbove i ∈ T')
  have hZcard : Z.card = 16 := card_ternaryWords_supported_on hT'card (Finset.notMem_erase p T)
  let badC : Finset (Fin 12 → ZMod 3) := ternaryGolayW6.filter fun c => supp12 c ∈ ℋ
  let restrictT' : (Fin 12 → ZMod 3) → (Fin 11 → ZMod 3) :=
    fun c i => if p.succAbove i ∈ T' then c (p.succAbove i) else 0
  have hbadImg : (badC.image restrictT').card ≤ 6 := Finset.card_image_le.trans
    (card_bad_hexad_codewords_le_six (Finset.filter_subset _ _)
      (card_hexads_avoiding_le_three hTcard hpT))
  obtain ⟨z, hzZ, hz_notbad⟩ : ∃ z ∈ Z, z ∉ badC.image restrictT' := by
    by_contra hall
    push Not at hall
    have := Finset.card_le_card hall
    omega
  have hz_iff : ∀ i : Fin 11, z i ≠ 0 ↔ p.succAbove i ∈ T' := (Finset.mem_filter.mp hzZ).2
  have hwt_z : codeWordWeight z = 4 := by
    simp [codeWordWeight, hz_iff, card_filter_succAbove_mem p T' (Finset.notMem_erase p T), hT'card]
  obtain ⟨c, hcG, hdist, hc_ne, hfc_le6, hwp⟩ := exists_puncture_closest_codeword
    extTernaryGolay12 p (ternaryGolay11_at p).isPerfectCode (by omega : 2 < codeWordWeight z)
  have hc_ge6 := hcore.minWeight_ge c hcG hc_ne
  have h3 := hcore.dvd_three_weight c hcG
  have hwc6 : codeWordWeight c = 6 := by split_ifs at hwp <;> omega
  obtain ⟨h_mis1, h_mis2⟩ := codeWordWeight_add_mismatch z (punctureLin (ZMod 3) p c)
  have hcp : c p ≠ 0 := by
    intro hcp0
    simp only [hcp0, ne_eq, not_true_eq_false, ite_false, add_zero] at hwp
    have hzero : (univ.filter fun i : Fin 11 => z i ≠ 0 ∧ z i ≠ punctureLin (ZMod 3) p c i) = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    have hmatch : ∀ i : Fin 11, z i ≠ 0 → z i = c (p.succAbove i) := fun i hzi =>
      by_contra fun hne => Finset.filter_eq_empty_iff.mp hzero (mem_univ i) ⟨hzi, hne⟩
    have hcW6 : c ∈ ternaryGolayW6 := Finset.mem_filter.mpr ⟨mem_univ c, hcG, hwc6⟩
    have hT'sub : T' ⊆ supp12 c := fun q hq => by
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hq).1
      exact Finset.mem_filter.mpr ⟨mem_univ _, hmatch i ((hz_iff i).mpr hq) ▸ (hz_iff i).mpr hq⟩
    have hres : restrictT' c = z := funext fun i => by
      by_cases hi : p.succAbove i ∈ T'
      · simp [restrictT', hi, (hmatch i ((hz_iff i).mpr hi)).symm]
      · simp [restrictT', hi, not_not.mp ((hz_iff i).not.mpr hi)]
    exact hz_notbad (Finset.mem_image.mpr ⟨c, Finset.mem_filter.mpr ⟨hcW6,
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem supp12 hcW6, hT'sub,
        by simp [supp12, hcp0]⟩⟩, hres⟩)
  simp only [hcp, ne_eq, not_false_eq_true, ite_true] at hwp
  have hzero : (univ.filter fun i : Fin 11 => z i ≠ 0 ∧ punctureLin (ZMod 3) p c i = 0) = ∅ :=
    Finset.card_eq_zero.mp (by omega)
  refine ⟨c, hcG, hwc6, fun q hqT => ?_⟩
  simp only [supp12, mem_filter, mem_univ, true_and]
  by_cases hqp : q = p
  · exact hqp ▸ hcp
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hqp
    exact fun hc0 => Finset.filter_eq_empty_iff.mp hzero (mem_univ i)
      ⟨(hz_iff i).mpr (Finset.mem_erase.mpr ⟨hqp, hqT⟩), hc0⟩

private lemma hexads_isSteinerSystem [DecidablePred (· ∈ extTernaryGolay12)] :
    ternaryGolayHexads.card = 132 ∧
    ternaryGolayW6.card = 264 ∧
    IsSteinerSystem 5 6 12 ternaryGolayHexads := by
  have hS : IsSteinerSystem 5 6 12 ternaryGolayHexads :=
    isSteinerSystem_codeword_supports extTernaryGolay12
      (fun _ hT => ternaryGolay12_exists5 hT)
      fun _ hT _ _ h1G hw1 h2G hw2 hT1 hT2 => by
        rcases ternaryGolay12_uniq5 hT h1G hw1 h2G hw2 hT1 hT2 with rfl | rfl
        · rfl
        · simp
  have hℬcard : ternaryGolayHexads.card = 132 :=
    card_of_isSteinerSystem_eq hS (by decide) (by decide)
  have hW6card : ternaryGolayW6.card = 264 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := supp12) (t := ternaryGolayHexads)
        fun c hc => Finset.mem_image_of_mem supp12 hc,
      Finset.sum_congr rfl fun B hB => card_w6_fiber hB, Finset.sum_const, smul_eq_mul, hℬcard]
  exact ⟨hℬcard, hW6card, hS⟩

/-- Witt–Golay Steiner system `S(5, 6, 12)` formed by the `132` hexads of `extTernaryGolay12`. -/
theorem exists_steinerSystem_5_6_12 :
    ∃ ℬ : Finset (Finset (Fin 12)), ℬ.card = 132 ∧ IsSteinerSystem 5 6 12 ℬ := by
  classical
  have h := hexads_isSteinerSystem
  exact ⟨ternaryGolayHexads, h.left, h.right.right⟩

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
    hexads_isSteinerSystem.2.1
  have hA0 := card_submodule_weight_zero extTernaryGolay12
  let Gfin : Finset (Fin 12 → ZMod 3) := univ.filter fun c => c ∈ extTernaryGolay12
  have hGcard : Gfin.card = 729 := by
    simpa [Gfin, hcore.finrank_eq] using card_finset_of_submodule extTernaryGolay12
  have hcoord : ∀ i : Fin 12, (Gfin.filter fun c => c i ≠ 0).card = 486 := fun i => by
    classical
    let ev := (LinearMap.proj (R := ZMod 3) i).domRestrict extTernaryGolay12
    have hsurj : Function.Surjective ev := fun y => by
      obtain ⟨r, hr⟩ : ∃ r : Fin 6, paleyGen r i ≠ 0 := by
        by_cases hi : i.val < 6
        · exact ⟨⟨i.val, hi⟩, by simp [paleyGen, hi]⟩
        · refine ⟨⟨(i.val - 5) % 6, by omega⟩, ?_⟩
          simp only [paleyGen, hi, dite_false, ne_eq, paley5Entry_eq_zero_iff, Fin.ext_iff]
          omega
      refine ⟨(y * (paleyGen r i)⁻¹) • ⟨paleyGen r, Submodule.subset_span
        (show paleyGen r ∈ Set.range paleyGen from ⟨r, rfl⟩)⟩, ?_⟩
      change y * (paleyGen r i)⁻¹ * paleyGen r i = y
      rw [mul_assoc, inv_mul_cancel₀ hr, mul_one]
    have hker_fr : Module.finrank (ZMod 3) (LinearMap.ker ev) = 5 := by
      have hs := LinearMap.finrank_range_add_finrank_ker ev
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        hcore.finrank_eq] at hs
      omega
    have hker_card : (Gfin.filter fun c => c i = 0).card = 243 := by
      have hK : (Gfin.filter fun c => c i = 0) =
          univ.filter (· ∈ (LinearMap.ker ev).map extTernaryGolay12.subtype) := by
        ext c
        simp [Gfin, ev, Submodule.mem_map, and_comm]
      simpa [hK, Submodule.finrank_map_subtype_eq, hker_fr] using
        card_finset_of_submodule ((LinearMap.ker ev).map extTernaryGolay12.subtype)
    have hcomp := Finset.card_filter_add_card_filter_not (s := Gfin) (p := fun c => c i = 0)
    change (Gfin.filter fun c => c i = 0).card + (Gfin.filter fun c => c i ≠ 0).card = Gfin.card
      at hcomp
    omega
  have hsum_wt : ∑ c ∈ Gfin, codeWordWeight c = 5832 := by
    simp_rw [codeWordWeight, Finset.card_filter]
    rw [Finset.sum_comm]
    simp_rw [← Finset.card_filter, hcoord]
    decide
  have hws : ∀ c ∈ extTernaryGolay12, codeWordWeight c ∈ ({0, 6, 9, 12} : Finset ℕ) :=
    fun c hc => by
    have := hcore.dvd_three_weight c hc
    have := codeWordDist_le_length c 0
    have := weight_zero_or_ge_of_minWeight (hcore.minWeight_ge c hc)
    simp only [codeWordDist_zero, mem_insert, mem_singleton] at *
    omega
  have hsum4 : ∀ f : ℕ → ℕ, ∑ w ∈ ({0, 6, 9, 12} : Finset ℕ), f w = f 0 + f 6 + f 9 + f 12 :=
    fun _ => by simp [add_assoc]
  have hcard_eq : Gfin.card = _ :=
    card_filter_mem_eq_sum_weightCount extTernaryGolay12 {0, 6, 9, 12} hws
  have hwt_eq : ∑ c ∈ Gfin, codeWordWeight c = _ :=
    sum_codeWordWeight_eq_sum_mul_weightCount extTernaryGolay12 {0, 6, 9, 12} hws
  rw [hGcard, hsum4, hA0, hA6] at hcard_eq
  rw [hsum_wt, hsum4, hA0, hA6] at hwt_eq
  exact ⟨hcore.finrank_eq, hcore.selfDual, hcore.dvd_three_weight, hcore.minWeight_ge,
    hA6, by omega, by omega⟩

end TernaryGolaySteiner

end Cslib.Code.TietavainenGolay
