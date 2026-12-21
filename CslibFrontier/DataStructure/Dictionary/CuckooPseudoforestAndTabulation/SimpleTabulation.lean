/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount

/-!
# Simple Tabulation Exact `3`-Wise Independence and `4`-Tuple Dichotomy

Zero-`Real` finite counting characterizations of simple tabulation hashing ([PatrascuThorup2012])
over any finite additive commutative group `G`:

1. **Exact `k`-wise independence for `k ≤ 3`** (`isExactKWiseSimpleTab_of_le_three`): for `c ≥ 1`
   characters, every injective `j`-tuple (`j ≤ k`) of keys has exact uniform table fiber
   `|Tables| / |G| ^ j`.
2. **`4`-tuple `IsEvenQuad` dichotomy** (`simpleTab_fourTuple_dichotomy`): over any finite
   elementary abelian `2`-group, an injective `4`-tuple is uniformly `4`-wise independent when
   `¬ IsEvenQuad x` and collapses onto zero-sum outputs with uniform fiber `|Tables| / |G| ^ 3`
   when `IsEvenQuad x`.
3. **General `4`-wise classification** (`isExactFourWiseSimpleTab_iff`): over any finite
   `AddCommGroup G` with `|G| ≥ 2`, simple tabulation is `4`-wise independent iff
   `1 ≤ c ∧ (c = 1 ∨ Fintype.card α ≤ 1)`.

## Main definitions

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.simpleTabEvalGroup`: additive-group simple
  tabulation evaluation `∑ i : Fin c, T i (x i)`.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.IsExactKWiseSimpleTab`: zero-`Real` exact
  `k`-wise uniformity predicate via fiber cardinalities.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.IsEvenQuad`: even-multiplicity
  (`XOR`-rectangle) predicate on `4`-tuples of keys.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.SimpleTabFourTupleDichotomy`: named `Prop`
  structure bundling the uniform non-even-quad branch and the zero-sum / `|G| ^ 3` even-quad branch.

## Main results

* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isExactKWiseSimpleTab_of_le_three`: exact
  `k`-wise independence for `k ≤ 3` and `1 ≤ c`.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.simpleTab_fourTuple_dichotomy`: exact
  `IsEvenQuad` `4`-tuple dichotomy over elementary abelian `2`-groups.
* `Cslib.DataStructure.Dictionary.CuckooAndTabulation.isExactFourWiseSimpleTab_iff`: exact `4`-wise
  classification `1 ≤ c ∧ (c = 1 ∨ Fintype.card α ≤ 1)`.

## Implementation notes

* Evaluation on a fixed `k`-tuple `x` is an additive homomorphism `simpleTabHom x : (Fin c → α → G)
  →+ (Fin k → G)`, so uniform fiber cardinality follows immediately from surjectivity via
  `AddMonoidHom.card_filter_eq_mul_card_of_surjective`.
* Surjectivity is established uniformly via peeling (`exists_simpleTab_of_peeling`): whenever every
  nonempty subset of keys contains a key with a unique character in some coordinate, table entries
  can be adjusted inductively to hit any target `y : Fin k → G`.

## References

* [PatrascuThorup2012]
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.DataStructure.Dictionary.CuckooAndTabulation

/-- Simple tabulation evaluation summing character-table lookups across `Fin c` in `G`. -/
@[expose] def simpleTabEvalGroup {c : ℕ} {α G : Type*} [AddCommGroup G]
    (T : Fin c → α → G) (x : Fin c → α) : G :=
  ∑ i : Fin c, T i (x i)

/-- Exact uniform `k`-wise independence expressed via zero-`Real` fiber cardinalities across all
tuple sizes `j ≤ k` (downward-closed so small key spaces cannot satisfy `k`-wise independence
vacuously when a smaller arity fails, e.g., the constant-`0` hash at `c = 0`). -/
@[expose] def IsExactKWiseSimpleTab (k c : ℕ) (α G : Type*)
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G] : Prop :=
  ∀ j ≤ k, ∀ (x : Fin j → (Fin c → α)), Function.Injective x → ∀ y : Fin j → G,
    (Finset.univ.filter fun T : Fin c → α → G =>
      ∀ r : Fin j, simpleTabEvalGroup T (x r) = y r).card * Fintype.card G ^ j =
      Fintype.card (Fin c → α → G)

/-- Even-multiplicity (`XOR`-rectangle) predicate on four keys `x : Fin 4 → (Fin c → α)`. -/
@[expose] def IsEvenQuad {c : ℕ} {α : Type*} [DecidableEq α] (x : Fin 4 → (Fin c → α)) : Prop :=
  ∀ (i : Fin c) (a : α), Even (Finset.univ.filter fun r : Fin 4 => x r i = a).card

/-- Exact `4`-tuple independence dichotomy for simple tabulation over an elementary abelian
`2`-group: non-even quads are uniformly `4`-wise independent, while even quads satisfy the
zero-sum identity and are uniformly `3`-wise independent on zero-sum targets. -/
structure SimpleTabFourTupleDichotomy {c : ℕ} {α G : Type*}
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x : Fin 4 → (Fin c → α)) : Prop where
  /-- Non-even quads have exact uniform fiber `|Tables| / |G| ^ 4`. -/
  uniform_of_not_even :
    ¬ IsEvenQuad x → ∀ y : Fin 4 → G,
      (Finset.univ.filter fun T : Fin c → α → G =>
        ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r).card * Fintype.card G ^ 4 =
        Fintype.card (Fin c → α → G)
  /-- On an even quad, every table's evaluations sum to `0`. -/
  sum_eq_zero_of_even :
    IsEvenQuad x → ∀ T : Fin c → α → G, ∑ r : Fin 4, simpleTabEvalGroup T (x r) = 0
  /-- On an even quad, fiber size is `|Tables| / |G| ^ 3` on zero-sum targets and `0` otherwise. -/
  fiber_of_even :
    IsEvenQuad x → ∀ y : Fin 4 → G,
      (Finset.univ.filter fun T : Fin c → α → G =>
        ∀ r : Fin 4, simpleTabEvalGroup T (x r) = y r).card * Fintype.card G ^ 3 =
        if ∑ r : Fin 4, y r = 0 then Fintype.card (Fin c → α → G) else 0

section Peeling

variable {k c : ℕ} {α G : Type*}

private def simpleTabHom [AddCommGroup G]
    (x : Fin k → (Fin c → α)) : (Fin c → α → G) →+ (Fin k → G) where
  toFun T r := simpleTabEvalGroup T (x r)
  map_zero' := funext fun _ => by simp [simpleTabEvalGroup]
  map_add' _ _ := funext fun _ => by simp [simpleTabEvalGroup, Finset.sum_add_distrib]

private theorem exists_simpleTab_of_peeling [AddCommGroup G]
    (x : Fin k → (Fin c → α)) (S : Finset (Fin k))
    (hpeel : ∀ R ⊆ S, R.Nonempty →
      ∃ r₀ ∈ R, ∃ i₀ : Fin c, ∀ r ∈ R, r ≠ r₀ → x r i₀ ≠ x r₀ i₀)
    (y : Fin k → G) :
    ∃ T : Fin c → α → G, ∀ r ∈ S, simpleTabEvalGroup T (x r) = y r := by
  classical
  induction S using Finset.strongInduction with | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨r₀, hr₀, i₀, huniq⟩ := hpeel S Finset.Subset.rfl hne
  obtain ⟨T', hT'⟩ := ih (S.erase r₀) (Finset.erase_ssubset hr₀)
    (fun R hR => hpeel R (hR.trans (Finset.erase_subset r₀ S)))
  refine ⟨T' + fun i a =>
      if i = i₀ ∧ a = x r₀ i₀ then y r₀ - simpleTabEvalGroup T' (x r₀) else 0,
    fun r hr => ?_⟩
  rcases eq_or_ne r r₀ with rfl | hrr
  · simp [simpleTabEvalGroup, Finset.sum_add_distrib, ite_and]
  · simpa [simpleTabEvalGroup, Finset.sum_add_distrib, ite_and, huniq r hr hrr] using
      hT' r (Finset.mem_erase.mpr ⟨hrr, hr⟩)

private theorem card_filter_simpleTabEvalGroup_of_peeling
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (x : Fin k → (Fin c → α))
    (hpeel : ∀ R : Finset (Fin k), R.Nonempty →
      ∃ r₀ ∈ R, ∃ i₀ : Fin c, ∀ r ∈ R, r ≠ r₀ → x r i₀ ≠ x r₀ i₀)
    (y : Fin k → G) :
    (Finset.univ.filter fun T : Fin c → α → G =>
      ∀ r : Fin k, simpleTabEvalGroup T (x r) = y r).card * Fintype.card G ^ k =
      Fintype.card (Fin c → α → G) := by
  simpa only [simpleTabHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, funext_iff,
    Fintype.card_fun, Fintype.card_fin] using
    AddMonoidHom.card_filter_eq_mul_card_of_surjective (simpleTabHom (G := G) x) (fun target =>
      let ⟨T, hT⟩ := exists_simpleTab_of_peeling x Finset.univ (fun R _ => hpeel R) target
      ⟨T, funext fun r => hT r (Finset.mem_univ r)⟩) y

private theorem exists_unique_coord_of_card_le_three
    (hc : 1 ≤ c) {x : Fin k → (Fin c → α)} (hinj : Function.Injective x)
    {R : Finset (Fin k)} (hne : R.Nonempty) (hcard : R.card ≤ 3) :
    ∃ r₀ ∈ R, ∃ i₀ : Fin c, ∀ r ∈ R, r ≠ r₀ → x r i₀ ≠ x r₀ i₀ := by
  by_cases h1 : R.card ≤ 1
  · obtain ⟨r₀, hr₀⟩ := hne
    exact ⟨r₀, hr₀, ⟨0, hc⟩, fun r hr hne' => (hne' (Finset.card_le_one_iff.mp h1 hr hr₀)).elim⟩
  obtain ⟨r₀, hr₀, r₁, hr₁, h01⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (hinj.ne h01)
  by_contra! h
  obtain ⟨a, ha, ha0, hxa⟩ := h r₀ hr₀ i₀
  obtain ⟨b, hb, hb1, hxb⟩ := h r₁ hr₁ i₀
  have hle := Finset.card_le_card (show ({r₀, r₁, a, b} : Finset (Fin k)) ⊆ R by grind)
  simp (disch := grind) only [Finset.card_insert_of_notMem, Finset.card_singleton] at hle
  omega

end Peeling

/-- **Exact `k`-Wise Independence of Simple Tabulation for `k ≤ 3` and `1 ≤ c`**
([PatrascuThorup2012]) over every finite additive commutative group `G` (`hc : 1 ≤ c` excludes the
empty-sum failure at `k = 1, c = 0`). -/
theorem isExactKWiseSimpleTab_of_le_three {k c : ℕ} (hk : k ≤ 3) (hc : 1 ≤ c) (α G : Type*)
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G] :
    IsExactKWiseSimpleTab k c α G := fun j hj x hinj =>
  card_filter_simpleTabEvalGroup_of_peeling x fun R hne =>
    exists_unique_coord_of_card_le_three hc hinj hne
      ((Finset.card_le_univ R).trans ((Fintype.card_fin j).trans_le (hj.trans hk)))

section FourTuple

variable {c : ℕ} {α G : Type*}

/-- A non-even `4`-tuple has some coordinate value of odd multiplicity (`1` or `3`), yielding a
key whose character in that coordinate is unique among all four keys. -/
private theorem exists_unique_coord_of_not_isEvenQuad [DecidableEq α]
    {x : Fin 4 → (Fin c → α)} (hnotEven : ¬ IsEvenQuad x) :
    ∃ r₀ : Fin 4, ∃ i₀ : Fin c, ∀ r : Fin 4, r ≠ r₀ → x r i₀ ≠ x r₀ i₀ := by
  rw [IsEvenQuad] at hnotEven
  obtain ⟨i₀, a, m, hm⟩ := by
    simpa only [not_forall, Nat.not_even_iff_odd] using hnotEven
  set F := Finset.univ.filter fun r : Fin 4 => x r i₀ = a
  have hcompl : Fᶜ.card + F.card = 4 := (Finset.card_compl_add_card F).trans (Fintype.card_fin 4)
  rcases (by omega : F.card = 1 ∨ Fᶜ.card = 1) with h1 | h1 <;>
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp h1
  · exact ⟨r₀, i₀, fun r _ => by grind [Finset.ext_iff.mp hr₀ r, Finset.ext_iff.mp hr₀ r₀]⟩
  · exact ⟨r₀, i₀, fun r _ => by
      grind [Finset.ext_iff.mp hr₀ r, Finset.ext_iff.mp hr₀ r₀, Finset.mem_compl]⟩

/-- On an even quad over an elementary abelian `2`-group, every table evaluates to a zero-sum
`4`-tuple because each character lookup occurs an even number of times. -/
private theorem sum_simpleTabEvalGroup_eq_zero_of_isEvenQuad
    [DecidableEq α] [AddCommGroup G]
    (hchar2 : ∀ g : G, g + g = 0) {x : Fin 4 → (Fin c → α)} (heven : IsEvenQuad x)
    (T : Fin c → α → G) :
    ∑ r : Fin 4, simpleTabEvalGroup T (x r) = 0 :=
  Finset.sum_comm.trans <| Finset.sum_eq_zero fun i _ =>
    (Finset.sum_fiberwise_of_maps_to (f := fun r => T i (x r i)) (g := fun r => x r i)
        (t := Finset.univ.image fun r => x r i)
        fun r _ => Finset.mem_image_of_mem _ (Finset.mem_univ r)).symm.trans <|
      Finset.sum_eq_zero fun a _ =>
        let ⟨_, hm⟩ := heven i a
        (Finset.sum_eq_card_nsmul fun r hr => congrArg (T i) (Finset.mem_filter.mp hr).2).trans
          (by rw [hm, add_nsmul, hchar2])

/-- **Exact `4`-Tuple Independence Dichotomy for Simple Tabulation** ([PatrascuThorup2012]):
over any finite elementary abelian `2`-group `G`, an injective `4`-tuple `x` has exact uniform
fiber `|Tables| / |G| ^ 4` when `¬ IsEvenQuad x`, and collapses onto `∑ r, y r = 0` with exact
fiber `|Tables| / |G| ^ 3` when `IsEvenQuad x`. -/
theorem simpleTab_fourTuple_dichotomy
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hchar2 : ∀ g : G, g + g = 0)
    {x : Fin 4 → (Fin c → α)} (hinj : Function.Injective x) :
    SimpleTabFourTupleDichotomy (G := G) x := by
  have hc : 1 ≤ c := Nat.pos_of_ne_zero fun h0 =>
    (by decide : (0 : Fin 4) ≠ 1) (hinj (funext fun i => absurd i.isLt (by omega)))
  refine ⟨fun hnotEven => card_filter_simpleTabEvalGroup_of_peeling x fun R hne => ?_,
    sum_simpleTabEvalGroup_eq_zero_of_isEvenQuad hchar2, fun heven y => ?_⟩
  · by_cases hle3 : R.card ≤ 3
    · exact exists_unique_coord_of_card_le_three hc hinj hne hle3
    obtain rfl : R = Finset.univ := Finset.eq_univ_of_card R
      (le_antisymm (Finset.card_le_univ R) ((Fintype.card_fin 4).trans_le (by omega)))
    obtain ⟨r₀, i₀, huniq⟩ := exists_unique_coord_of_not_isEvenQuad hnotEven
    exact ⟨r₀, Finset.mem_univ r₀, i₀, fun r _ => huniq r⟩
  · have hsumZero := sum_simpleTabEvalGroup_eq_zero_of_isEvenQuad (G := G) hchar2 heven
    split_ifs with hsumy
    · convert isExactKWiseSimpleTab_of_le_three le_rfl hc α G 3 le_rfl (fun r => x r.castSucc)
        (hinj.comp (Fin.castSucc_injective 3)) (fun r => y r.castSucc) using 3
      ext T
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h r => h r.castSucc, fun h r => Fin.lastCases ?_ h r⟩
      have hT := (Fin.sum_univ_castSucc _).symm.trans ((hsumZero T).trans hsumy.symm)
      exact add_left_cancel (by simpa only [Fin.sum_univ_castSucc, h] using hT)
    · rw [Finset.filter_eq_empty_iff.mpr fun T _ hT =>
        hsumy ((Finset.sum_congr rfl fun r _ => (hT r).symm).trans (hsumZero T))]
      simp

/-- When `2 ≤ c` and `a₀ ≠ a₁`, the `2 × 2` rectangle in coordinates `0` and `1` forms an
injective `4`-tuple whose simple-tabulation outputs always satisfy the parallelogram identity. -/
private theorem exists_fourTuple_rect_relation [AddCommGroup G]
    (hc : 2 ≤ c) {a₀ a₁ : α} (hne_a : a₀ ≠ a₁) :
    ∃ x : Fin 4 → (Fin c → α),
      Function.Injective x ∧
      ∀ T : Fin c → α → G,
        simpleTabEvalGroup T (x 0) + simpleTabEvalGroup T (x 3) =
          simpleTabEvalGroup T (x 1) + simpleTabEvalGroup T (x 2) := by
  let x : Fin 4 → (Fin c → α) := fun r i =>
    if (i.val = 0 ∧ r.val % 2 = 1) ∨ (i.val = 1 ∧ 2 ≤ r.val) then a₁ else a₀
  refine ⟨x, fun r s hrs => by
      grind [congrFun hrs ⟨0, by omega⟩, congrFun hrs ⟨1, by omega⟩], fun T => ?_⟩
  simp only [simpleTabEvalGroup, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by grind [add_comm]

/-- **Exact `4`-Wise Classification** ([PatrascuThorup2012]): for any finite additive commutative
group `G` with `2 ≤ Fintype.card G`, simple tabulation on `Fin c → α` is `4`-wise independent iff
`1 ≤ c ∧ (c = 1 ∨ Fintype.card α ≤ 1)`. In particular, `c = 0` fails (`1`-wise independence fails
since the empty sum is constantly `0`). -/
theorem isExactFourWiseSimpleTab_iff
    [Fintype α] [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hG : 2 ≤ Fintype.card G) :
    IsExactKWiseSimpleTab 4 c α G ↔ 1 ≤ c ∧ (c = 1 ∨ Fintype.card α ≤ 1) := by
  refine ⟨fun h4 => ?_, fun ⟨hc, h⟩ j hj x hinj y => ?_⟩
  · obtain ⟨g₁, g₂, hne_g⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card G)
    have hhit : ∀ j ≤ 4, ∀ (x : Fin j → (Fin c → α)), Function.Injective x →
        ∀ y : Fin j → G, ∃ T, ∀ r, simpleTabEvalGroup T (x r) = y r := fun j hj x hinj y => by
      have hpos : 0 < (Finset.univ.filter fun T => ∀ r, simpleTabEvalGroup T (x r) = y r).card :=
        Nat.pos_of_ne_zero fun h0 => (Nat.pow_pos (Nat.pow_pos (by omega : 0 < Fintype.card G))).ne
          (by simpa only [h0, Nat.zero_mul, Fintype.card_fun] using h4 j hj x hinj y)
      simpa [Finset.Nonempty] using Finset.card_pos.mp hpos
    have hc1 : 1 ≤ c := Nat.pos_of_ne_zero fun hc0 => by
      subst hc0
      obtain ⟨T, hT⟩ := hhit 1 (by decide) (fun _ => Fin.elim0) (fun _ _ _ => Subsingleton.elim _ _)
        (fun _ => g₁ - g₂)
      exact sub_ne_zero.mpr hne_g (by simpa [simpleTabEvalGroup] using (hT 0).symm)
    refine ⟨hc1, or_iff_not_imp_left.mpr fun hc_ne1 => Nat.le_of_not_lt fun hα2 => ?_⟩
    obtain ⟨a₀, a₁, hne_a⟩ := Fintype.one_lt_card_iff.mp hα2
    obtain ⟨x, hinj, hrect⟩ := exists_fourTuple_rect_relation (c := c) (G := G) (by omega) hne_a
    obtain ⟨T, hT⟩ := hhit 4 le_rfl x hinj (fun r => if r = 0 then g₁ - g₂ else 0)
    exact sub_ne_zero.mpr hne_g (by simpa [hT] using hrect T)
  · rcases h with rfl | hα1
    · exact card_filter_simpleTabEvalGroup_of_peeling x
        (fun R ⟨r₀, hr₀⟩ => ⟨r₀, hr₀, 0, fun r _ hne hEq =>
          hne (hinj (funext fun i => Subsingleton.elim i 0 ▸ hEq))⟩) y
    · refine isExactKWiseSimpleTab_of_le_three (k := 1) (by decide) hc α G j ?_ x hinj y
      have hle : j ≤ Fintype.card α ^ c := by
        simpa only [Fintype.card_fin, Fintype.card_fun] using Fintype.card_le_of_injective x hinj
      exact hle.trans ((Nat.pow_le_pow_left hα1 c).trans_eq (one_pow c))

end FourTuple

end Cslib.DataStructure.Dictionary.CuckooAndTabulation
