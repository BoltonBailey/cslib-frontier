/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Powerset
import CslibFrontier.Foundations.Data.BitString.Agree
import CslibFrontier.Foundations.Data.Nat.Choose
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith -- shake: keep
import Mathlib.Tactic.Ring
import CslibFrontier.Foundations.Algebra.BigOperators.IteMem

/-!
# Counting partial assignments and random restrictions

Over a finite index type `ι`, the partial assignments extending `ρ₀` with exactly `ℓ` free
coordinates number `(m choose ℓ) 2 ^ (m - ℓ)` for the `m` free coordinates of `ρ₀`
(`PartialAssignment.card_extensions`), so `(|ι| choose ℓ) 2 ^ (|ι| - ℓ)` partial assignments leave
exactly `ℓ` coordinates free (`PartialAssignment.card_withFree`). Drawing such a partial assignment
uniformly is drawing a set of `ℓ` free coordinates and a word for the others
(`PartialAssignment.sum_card_filter_outside`), and double counting relates partial assignments
with different numbers of free coordinates (`PartialAssignment.sum_card_filter_extensions`,
`PartialAssignment.sum_extensions_update`); these are the random restrictions of Subbotovskaya's
method and Håstad's switching lemma.

## Main definitions

* `Cslib.BitString.PartialAssignment.extensions`: the extensions of `ρ₀` leaving `ℓ` coordinates
  free.
* `Cslib.BitString.PartialAssignment.withFree`: the partial assignments leaving `ℓ` coordinates
  free.

## Main results

* `Cslib.BitString.PartialAssignment.card_filter_card_support_le`: at most `(2 n + 1) ^ w`
  partial assignments fix at most `w` coordinates.
* `Cslib.BitString.PartialAssignment.card_extensions`,
  `Cslib.BitString.PartialAssignment.card_withFree`,
  `Cslib.BitString.PartialAssignment.card_filter_extensions_free_subset`,
  `Cslib.BitString.PartialAssignment.card_filter_extensions_subset_free`,
  `Cslib.BitString.PartialAssignment.card_filter_extensions_mem_free`,
  `Cslib.BitString.PartialAssignment.card_extensions_le_two_mul_card_filter_forall_nonempty`:
  counting partial assignments by their free coordinates and union-bounding block survival.
* `Cslib.BitString.PartialAssignment.two_pow_mul_le_card_extensions`: the counting bound of the
  switching lemma is a small fraction of the restrictions.
* `Cslib.BitString.PartialAssignment.sum_card_filter_outside`,
  `Cslib.BitString.PartialAssignment.sum_card_filter_extensions`,
  `Cslib.BitString.PartialAssignment.sum_extensions_update`,
  `Cslib.BitString.PartialAssignment.mul_card_extensions_sub_one`: drawing random restrictions and
  double counting extensions.
* `Cslib.BitString.PartialAssignment.mul_card_filter_withFree_le`: two stages of restrictions,
  counted.

## References

* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [J. Håstad, *Almost optimal lower bounds for small depth circuits*][Hastad1986]
-/

public section

namespace Cslib.BitString.PartialAssignment

open Function Finset

variable {ι : Type*} {ρ : PartialAssignment ι} [Fintype ι] [DecidableEq ι]

/-! ### Counting extensions -/

/-- The extensions of `ρ₀` leaving exactly `ℓ` coordinates free. -/
def extensions (ρ₀ : PartialAssignment ι) (ℓ : ℕ) : Finset (PartialAssignment ι) :=
  {ρ | ρ.Extends ρ₀ ∧ #ρ.free = ℓ}

/-- `ρ` is in `ρ₀.extensions ℓ` exactly when it extends `ρ₀` and leaves exactly `ℓ` coordinates
free. -/
@[simp] theorem mem_extensions {ρ₀ : PartialAssignment ι} {ℓ : ℕ} :
    ρ ∈ ρ₀.extensions ℓ ↔ ρ.Extends ρ₀ ∧ #ρ.free = ℓ := by
  simp only [extensions, mem_filter, mem_univ, true_and]

/-- For a fixed subset `S ∈ powersetCard ℓ ρ₀.free`, there are `2 ^ (#ρ₀.free - ℓ)` extensions in
`ρ₀.extensions ℓ` whose free set is `S`. -/
theorem card_filter_extensions_free_eq (ρ₀ : PartialAssignment ι) (ℓ : ℕ)
    {S : Finset ι} (hS : S ∈ powersetCard ℓ ρ₀.free) :
    #{ρ ∈ ρ₀.extensions ℓ | ρ.free = S} = 2 ^ (#ρ₀.free - ℓ) := by
  obtain ⟨hSsub, hScard⟩ := mem_powersetCard.1 hS
  have heq : {ρ ∈ ρ₀.extensions ℓ | ρ.free = S} = Fintype.piFinset fun i =>
      if i ∈ S then {none} else if i ∈ ρ₀.free then {some false, some true} else {ρ₀ i} :=
    Finset.ext fun ρ => by
      simp only [mem_filter, mem_extensions, Fintype.mem_piFinset]
      rw [show ((ρ.Extends ρ₀ ∧ #ρ.free = ℓ) ∧ ρ.free = S) ↔ ρ.Extends ρ₀ ∧ ρ.free = S by grind,
        Extends, Finset.ext_iff, ← forall_and]
      exact forall_congr' fun i => by
        rcases hρ : ρ i with _ | (_ | _) <;> rcases hρ₀ : ρ₀ i with _ | _ <;> grind
  simp [heq, apply_ite card, card_pair (Bool.false_ne_true ∘ Option.some.inj), prod_ite, -mem_free,
    ← sdiff_eq_filter, sdiff_inter_right_comm, card_sdiff_of_subset hSsub, hScard]

private theorem card_filter_extensions_free_mem (ρ₀ : PartialAssignment ι) (ℓ : ℕ)
    {T : Finset (Finset ι)} (hT : T ⊆ powersetCard ℓ ρ₀.free) :
    #{ρ ∈ ρ₀.extensions ℓ | ρ.free ∈ T} = #T * 2 ^ (#ρ₀.free - ℓ) := by
  rw [card_eq_sum_card_fiberwise (s := {ρ ∈ ρ₀.extensions ℓ | ρ.free ∈ T}) (f := free) (t := T)
      fun _ h => (mem_filter.1 h).2,
    sum_const_nat fun S hS => by
      rw [filter_filter, filter_congr fun _ _ => and_iff_right_of_imp fun h => h ▸ hS]
      exact card_filter_extensions_free_eq ρ₀ ℓ (hT hS)]

/-- There are `(m choose ℓ) 2 ^ (m - ℓ)` extensions of `ρ₀` leaving `ℓ` of the `m` free
coordinates of `ρ₀` free. -/
theorem card_extensions (ρ₀ : PartialAssignment ι) (ℓ : ℕ) :
    #(ρ₀.extensions ℓ) = (#ρ₀.free).choose ℓ * 2 ^ (#ρ₀.free - ℓ) := by
  rw [← card_powersetCard, ← card_filter_extensions_free_mem ρ₀ ℓ Subset.rfl]
  exact congrArg card (filter_true_of_mem fun ρ hρ =>
    mem_powersetCard.2 ⟨(mem_extensions.1 hρ).1.free_subset, (mem_extensions.1 hρ).2⟩).symm

/-- A count of at most `#E(ℓ - s) (4 k) ^ s`, where `E(m)` are the extensions of `ρ` leaving `m`
coordinates free, is at most a `2 ^ (-s)` fraction of `#E(ℓ)`, when `s ≤ ℓ` and `ℓ` is at most a
`1 / (16 k + 1)` fraction of the free coordinates of `ρ`. This turns the counting bound of the
switching lemma into a fraction of the restrictions. -/
theorem two_pow_mul_le_card_extensions {X k s ℓ : ℕ}
    (hX : X ≤ #(ρ.extensions (ℓ - s)) * (4 * k) ^ s) (hsℓ : s ≤ ℓ)
    (hℓ : (16 * k + 1) * ℓ ≤ #ρ.free) : 2 ^ s * X ≤ #(ρ.extensions ℓ) := by
  have hℓm : ℓ ≤ #ρ.free := (Nat.le_mul_of_pos_left ℓ (by omega)).trans hℓ
  refine (Nat.mul_le_mul_left _ hX).trans ?_
  rw [card_extensions, card_extensions, show #ρ.free - (ℓ - s) = #ρ.free - ℓ + s by omega, pow_add]
  exact (show _ = (16 * k) ^ s * (#ρ.free).choose (ℓ - s) * 2 ^ (#ρ.free - ℓ) by
    simp only [show 16 * k = 2 * (2 * (4 * k)) by ring, mul_pow]
    ring).trans_le <| Nat.mul_le_mul_right _ (Nat.pow_mul_choose_sub_le_choose_of_mul_le hsℓ hℓ)

/-- The number of extensions in `ρ₀.extensions ℓ` whose free coordinates lie inside `U ⊆ ρ₀.free` is
`C(|U|, ℓ) * 2 ^ (#ρ₀.free - ℓ)`. -/
theorem card_filter_extensions_free_subset (ρ₀ : PartialAssignment ι) (ℓ : ℕ)
    {U : Finset ι} (hU : U ⊆ ρ₀.free) :
    #{ρ ∈ ρ₀.extensions ℓ | ρ.free ⊆ U} = (#U).choose ℓ * 2 ^ (#ρ₀.free - ℓ) := by
  rw [← card_powersetCard, ← card_filter_extensions_free_mem ρ₀ ℓ (powersetCard_mono hU)]
  exact congrArg card <| filter_congr fun ρ hρ => by
    simp [mem_powersetCard, (mem_extensions.1 hρ).2]

/-- The number of extensions in `ρ₀.extensions ℓ` that fix every coordinate of `B ⊆ ρ₀.free` is
`C(#ρ₀.free - |B|, ℓ) * 2 ^ (#ρ₀.free - ℓ)`. -/
theorem card_filter_extensions_not_nonempty_inter (ρ₀ : PartialAssignment ι) (ℓ : ℕ)
    {B : Finset ι} (hB : B ⊆ ρ₀.free) :
    #{ρ ∈ ρ₀.extensions ℓ | ¬(ρ.free ∩ B).Nonempty} =
      (#ρ₀.free - #B).choose ℓ * 2 ^ (#ρ₀.free - ℓ) := by
  rw [← card_sdiff_of_subset hB, ← card_filter_extensions_free_subset ρ₀ ℓ sdiff_subset]
  exact congrArg card <| filter_congr fun ρ hρ => by
    simp [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty, subset_sdiff,
      (mem_extensions.1 hρ).1.free_subset]

/-- The number of extensions in `ρ₀.extensions ℓ` leaving every coordinate of `S ⊆ ρ₀.free` free is
`C(#ρ₀.free - |S|, ℓ - |S|) * 2 ^ (#ρ₀.free - ℓ)` when `|S| ≤ ℓ`. -/
theorem card_filter_extensions_subset_free (ρ₀ : PartialAssignment ι) (ℓ : ℕ)
    {S : Finset ι} (hS : S ⊆ ρ₀.free) (hSℓ : #S ≤ ℓ) :
    #{ρ ∈ ρ₀.extensions ℓ | S ⊆ ρ.free} =
      (#ρ₀.free - #S).choose (ℓ - #S) * 2 ^ (#ρ₀.free - ℓ) := by
  rw [← card_filter_powersetCard_subset S ρ₀.free ℓ hS hSℓ,
    ← card_filter_extensions_free_mem ρ₀ ℓ (filter_subset _ _)]
  exact congrArg card <| filter_congr fun ρ hρ => by
    simp [mem_powersetCard, (mem_extensions.1 hρ).1.free_subset, (mem_extensions.1 hρ).2]

/-- Among `ρ₀.extensions ℓ`, the fraction of extensions leaving a given `i ∈ ρ₀.free` free is
`ℓ / #ρ₀.free` (cleared of denominators). -/
theorem card_filter_extensions_mem_free (ρ₀ : PartialAssignment ι) (ℓ : ℕ)
    {i : ι} (hi : i ∈ ρ₀.free) :
    #{ρ ∈ ρ₀.extensions ℓ | i ∈ ρ.free} * #ρ₀.free = ℓ * #(ρ₀.extensions ℓ) := by
  cases ℓ with
  | zero =>
    simp only [zero_mul, mul_eq_zero, card_eq_zero, filter_eq_empty_iff, mem_extensions]
    exact .inl fun ρ hρ => by simp [hρ.2]
  | succ k =>
    simp only [← singleton_subset_iff]
    rw [card_filter_extensions_subset_free ρ₀ (k + 1) (singleton_subset_iff.2 hi) (by simp),
      card_extensions, card_singleton, Nat.add_sub_cancel]
    have hchoose := Nat.add_one_mul_choose_eq (#ρ₀.free - 1) k
    rw [Nat.sub_add_cancel (card_pos.2 ⟨i, hi⟩)] at hchoose
    rw [mul_right_comm, mul_comm _ #ρ₀.free, hchoose, mul_right_comm, mul_comm _ (k + 1)]

variable (ι) in
/-- The partial assignments leaving exactly `ℓ` coordinates free: the extensions of the one fixing
nothing. -/
abbrev withFree (ℓ : ℕ) : Finset (PartialAssignment ι) :=
  extensions empty ℓ

/-- `ρ` is in `withFree ι ℓ` exactly when it leaves exactly `ℓ` coordinates free. -/
theorem mem_withFree {ℓ : ℕ} : ρ ∈ withFree ι ℓ ↔ #ρ.free = ℓ := by
  simp only [withFree, mem_extensions, extends_empty, true_and]

/-- There are `(|ι| choose ℓ) 2 ^ (|ι| - ℓ)` partial assignments leaving exactly `ℓ` coordinates
free. -/
theorem card_withFree (ℓ : ℕ) :
    #(withFree ι ℓ) = (Fintype.card ι).choose ℓ * 2 ^ (Fintype.card ι - ℓ) := by
  rw [card_extensions, free_empty, card_univ]

/-- A partial assignment with `ℓ'` free coordinates extends `C(|ι| - ℓ', ℓ - ℓ')` of the ones
with `ℓ ≥ ℓ'` free coordinates: those that free `ℓ - ℓ'` of its fixed coordinates. -/
theorem card_filter_extends_withFree {ρ' : PartialAssignment ι} {ℓ : ℕ}
    (hℓ : #ρ'.free ≤ ℓ) :
    #((withFree ι ℓ).filter fun ρ => ρ'.Extends ρ) =
      (Fintype.card ι - #ρ'.free).choose (ℓ - #ρ'.free) := by
  rw [← card_univ, ← card_filter_powersetCard_subset ρ'.free univ ℓ (subset_univ _) hℓ]
  have hfree {F : Finset ι} (h : ρ'.free ⊆ F) : (ρ'.unassign F).free = F :=
    Finset.ext fun i => by grind
  refine card_nbij' free ρ'.unassign
    (fun _ hρ => by simp_all [mem_powersetCard, Extends.free_subset])
    (fun F hF => mem_filter.2 ⟨mem_withFree.2 <|
      (congrArg card (hfree (mem_filter.1 hF).2)).trans (mem_powersetCard.1 (mem_filter.1 hF).1).2,
      fun i b hb => by grind⟩)
    (fun ρ hρ => funext fun i => by cases h : ρ i <;> grind [(mem_filter.1 hρ).2, Extends])
    (fun F hF => hfree (mem_filter.1 hF).2)

/-! ### Drawing random restrictions -/

/-- The words agreeing with a partial assignment outside its free coordinates: `2 ^ ℓ` of them for
`ℓ` free coordinates. -/
theorem card_filter_outside_eq (ρ : PartialAssignment ι) :
    #{z : ι → Bool | outside ρ.free z = ρ} = 2 ^ #ρ.free := by
  rw [← card_filter_forall_notMem_eq ρ.free (ρ.fill fun _ => false)]
  exact congrArg card <| filter_congr fun z _ =>
    funext_iff.trans <| forall_congr' fun i => by cases hρ : ρ i <;> simp [outside, hρ, fill]

/-- **Drawing a free set and a word**: fixing the coordinates outside a set `J` of `ℓ`
coordinates to a word `z` draws every partial assignment with `ℓ` free coordinates `2 ^ ℓ`
times. -/
theorem sum_card_filter_outside (Q : PartialAssignment ι → Prop) [DecidablePred Q] (ℓ : ℕ) :
    ∑ J ∈ (univ : Finset ι).powersetCard ℓ, #{z : ι → Bool | Q (outside J z)} =
      2 ^ ℓ * #{ρ ∈ withFree ι ℓ | Q ρ} := by
  rw [← card_sigma, card_eq_sum_card_fiberwise (f := fun p => outside p.1 p.2)
    (t := (withFree ι ℓ).filter Q) fun p hp => by simp_all [mem_powersetCard],
    mul_comm, sum_const_nat fun ρ hρ => ?_]
  rw [← mem_withFree.1 (mem_filter.1 hρ).1, ← card_filter_outside_eq ρ]
  refine card_nbij' (·.2) (⟨ρ.free, ·⟩) (fun p hp => by simp [← (mem_filter.1 hp).2])
    (fun z hz => by simp [mem_powersetCard, (mem_filter.1 hz).2, (mem_filter.1 hρ).2])
    (fun p hp => Sigma.ext ((mem_filter.1 hp).2 ▸ free_outside p.1 p.2) HEq.rfl) (fun _ _ => rfl)

/-- **Double counting extensions.** Summed over the partial assignments with `ℓ` free coordinates,
the extensions with `ℓ' ≤ ℓ` free coordinates satisfying `P` count each partial assignment with `ℓ'`
free coordinates satisfying `P` once for each of the `C(|ι| - ℓ', ℓ - ℓ')` ones it extends. -/
theorem sum_card_filter_extensions (P : PartialAssignment ι → Prop) [DecidablePred P] {ℓ ℓ' : ℕ}
    (hℓ : ℓ' ≤ ℓ) :
    ∑ ρ ∈ withFree ι ℓ, #{ρ' ∈ ρ.extensions ℓ' | P ρ'} =
      #{ρ' ∈ withFree ι ℓ' | P ρ'} * (Fintype.card ι - ℓ').choose (ℓ - ℓ') := by
  rw [sum_congr rfl fun ρ _ => congrArg card (Finset.ext fun _ => by
      grind [mem_extensions, mem_bipartiteAbove, mem_withFree] :
      (ρ.extensions ℓ').filter P =
        ((withFree ι ℓ').filter P).bipartiteAbove (fun ρ ρ' => ρ'.Extends ρ) ρ),
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow,
    sum_const_nat (m := (Fintype.card ι - ℓ').choose (ℓ - ℓ')) fun ρ' hρ' => by
      rw [bipartiteBelow, ← mem_withFree.1 (mem_filter.1 hρ').1,
        card_filter_extends_withFree ((mem_withFree.1 (mem_filter.1 hρ').1).trans_le hℓ)]]

/-- **Double counting one-step extensions.** Summing `g (update ρ i (some b))` over all extensions
`ρ ∈ ρ₀.extensions t`, free coordinates `i ∈ ρ.free`, and constants `b : Bool` counts each
extension `ρ' ∈ ρ₀.extensions (t - 1)` once for each of the `#ρ₀.free - (t - 1)` coordinates of
`ρ₀.free` fixed by `ρ'`. -/
theorem sum_extensions_update (ρ₀ : PartialAssignment ι) {t : ℕ} (ht1 : 1 ≤ t)
    (g : PartialAssignment ι → ℕ) :
    ∑ ρ ∈ ρ₀.extensions t, ∑ i ∈ ρ.free,
        (g (update ρ i (some false)) + g (update ρ i (some true))) =
      (#ρ₀.free - (t - 1)) * ∑ ρ' ∈ ρ₀.extensions (t - 1), g ρ' := by
  simp_rw [show ∀ (ρ : PartialAssignment ι) i,
    g (update ρ i (some false)) + g (update ρ i (some true)) = ∑ b : Bool, g (update ρ i (some b))
    from fun ρ i => (add_comm _ _).trans (Fintype.sum_bool fun b => g (update ρ i (some b))).symm]
  rw [sum_sigma', ← sum_product', mul_sum, sum_congr rfl fun ρ' hρ' =>
    show (#ρ₀.free - (t - 1)) * g ρ' = ∑ _ ∈ ρ₀.free \ ρ'.free, g ρ' by
      simp [card_sdiff_of_subset (mem_extensions.1 hρ').1.free_subset, (mem_extensions.1 hρ').2],
    sum_sigma']
  refine sum_nbij' (fun x => ⟨update x.1.1 x.1.2 (some x.2), x.1.2⟩)
    (fun y => ⟨⟨update y.1 y.2 none, y.2⟩, (y.1 y.2).getD false⟩)
    (fun x hx => by
      have ⟨⟨hext, hfree⟩, hi⟩ := (mem_sigma.1 (mem_product.1 hx).1).imp_left mem_extensions.1
      have hsub := hext.free_subset hi
      simp [hext.update_some hsub, card_erase_of_mem hi, hfree, hsub])
    (fun y hy => by
      have ⟨⟨hext, hfree⟩, hi₀, hi'⟩ := (mem_sigma.1 hy).imp mem_extensions.1 mem_sdiff.1
      simp [hext.update_none hi₀, card_insert_of_notMem hi', hfree, Nat.sub_add_cancel ht1])
    (fun x hx => Prod.ext (Sigma.ext (by
      simp only [update_idem, update_eq_self_iff,
        mem_free.1 (mem_sigma.1 (mem_product.1 hx).1).2]) HEq.rfl) (by simp))
    (fun y hy => Sigma.ext (by cases hc : y.1 y.2 <;> simp_all [update_eq_self_iff]) HEq.rfl)
    (fun _ _ => rfl)

/-- Relating the number of extensions with `t - 1` and `t` free coordinates:
`(#ρ₀.free - (t - 1)) * #(ρ₀.extensions (t - 1)) = 2 * t * #(ρ₀.extensions t)`. -/
theorem mul_card_extensions_sub_one (ρ₀ : PartialAssignment ι) {t : ℕ} (ht1 : 1 ≤ t) :
    (#ρ₀.free - (t - 1)) * #(ρ₀.extensions (t - 1)) = 2 * t * #(ρ₀.extensions t) := by
  have h := (sum_extensions_update ρ₀ ht1 (fun _ => 1)).symm
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [h, sum_const_nat (m := 2 * t) fun ρ hρ => by simp [(mem_extensions.1 hρ).2, mul_comm],
    mul_comm]

/-- **Union bound for block survival**: if `ρ₀` has `b * m` free coordinates and `B 0, …, B (b - 1)`
are `b` subsets of `ρ₀.free` of size `m`, then for `1 ≤ b` and `2 * b ≤ 2 ^ r`, at least half of
all extensions in `ρ₀.extensions (b * r)` leave at least one free coordinate in every block
`B j`. -/
theorem card_extensions_le_two_mul_card_filter_forall_nonempty
    (ρ₀ : PartialAssignment ι) {b m : ℕ} (hb : 1 ≤ b) (hfree : #ρ₀.free = b * m)
    {B : Fin b → Finset ι} (hBsub : ∀ j, B j ⊆ ρ₀.free) (hBcard : ∀ j, #(B j) = m)
    {r : ℕ} (hbr : 2 * b ≤ 2 ^ r) :
    #(ρ₀.extensions (b * r)) ≤
      2 * #{ρ ∈ ρ₀.extensions (b * r) | ∀ j : Fin b, (ρ.free ∩ B j).Nonempty} := by
  set E := ρ₀.extensions (b * r)
  have hle : #{ρ ∈ E | ¬∀ j : Fin b, (ρ.free ∩ B j).Nonempty} ≤
      ∑ j : Fin b, #{ρ ∈ E | ¬(ρ.free ∩ B j).Nonempty} := (card_le_card fun ρ hρ =>
    let ⟨j, hj⟩ := not_forall.1 (mem_filter.1 hρ).2
    mem_biUnion.2 ⟨j, mem_univ j, mem_filter.2 ⟨(mem_filter.1 hρ).1, hj⟩⟩).trans card_biUnion_le
  simp only [E, card_filter_extensions_not_nonempty_inter ρ₀ _ (hBsub _), hfree, hBcard,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hE : #E = (b * m).choose (b * r) * 2 ^ (b * m - b * r) := by rw [card_extensions, hfree]
  have h2 := Nat.mul_le_mul_right (2 ^ (b * m - b * r))
    ((Nat.mul_le_mul_right _ hbr).trans (Nat.two_pow_mul_choose_sub_le (m := m) hb r))
  have hpart := card_filter_add_card_filter_not (s := E) fun ρ => ∀ j, (ρ.free ∩ B j).Nonempty
  nlinarith

/-- **Two stages of restrictions, counted.** Drawing a restriction with `ℓ'` free bits by first
drawing one with `ℓ ≥ ℓ'` free bits and then an extension of it: if at most a `G / c` fraction of
the restrictions with `ℓ` free bits satisfy `B`, and for each other one at most an `H / c` fraction
of its extensions with `ℓ'` free bits satisfy `B'`, then at most a `(G + H) / c` fraction of the
restrictions with `ℓ'` free bits satisfy `B'`. -/
theorem mul_card_filter_withFree_le {n c G H G' ℓ ℓ' : ℕ} (hℓ'ℓ : ℓ' ≤ ℓ) (hℓn : ℓ ≤ n)
    {B B' : PartialAssignment (Fin n) → Prop} [DecidablePred B] [DecidablePred B']
    (h₁ : c * #{ρ ∈ withFree (Fin n) ℓ | B ρ} ≤ G * #(withFree (Fin n) ℓ))
    (h₂ : ∀ ρ ∈ withFree (Fin n) ℓ, ¬ B ρ →
      c * #{ρ' ∈ ρ.extensions ℓ' | B' ρ'} ≤ H * #(ρ.extensions ℓ'))
    (hG : G + H ≤ G') :
    c * #{ρ ∈ withFree (Fin n) ℓ' | B' ρ} ≤ G' * #(withFree (Fin n) ℓ') := by
  set W := withFree (Fin n) ℓ
  set T := ℓ.choose ℓ' * 2 ^ (ℓ - ℓ')
  have hT {ρ} (hρ : ρ ∈ W) : #(ρ.extensions ℓ') = T := by rw [card_extensions, mem_withFree.1 hρ]
  have hdc := sum_card_filter_extensions B' hℓ'ℓ
  have hall := sum_card_filter_extensions (ι := Fin n) (fun _ => True) hℓ'ℓ
  simp only [filter_true, Fintype.card_fin] at hdc hall
  rw [sum_const_nat (m := T) fun _ hρ => hT hρ] at hall
  refine Nat.le_of_mul_le_mul_right (c := (n - ℓ').choose (ℓ - ℓ')) ?_ (Nat.choose_pos (by omega))
  have hsum := sum_le_sum (s := W) (f := fun ρ => c * #{ρ' ∈ ρ.extensions ℓ' | B' ρ'})
    (g := fun ρ => (if B ρ then c else 0) * T + H * T) fun ρ hρ => hT hρ ▸ if hb : B ρ then
      by simpa [hb] using (Nat.mul_le_mul_left c (card_filter_le _ _)).trans (Nat.le_add_right _ _)
    else by simpa [hb] using h₂ ρ hρ hb
  simp only [← mul_sum, sum_add_distrib, ← sum_mul, sum_ite_const_zero, sum_const,
    smul_eq_mul] at hsum
  nlinarith [Nat.mul_le_mul_right T h₁, Nat.mul_le_mul_right (#W * T) hG]

/-- At most `(2 n + 1) ^ w` partial assignments of `n` coordinates fix at most `w` of them: list
the fixed coordinates with their values. -/
theorem card_filter_card_support_le (w : ℕ) :
    #{ρ : PartialAssignment ι | #ρ.support ≤ w} ≤ (2 * Fintype.card ι + 1) ^ w := by
  classical
  let f (ρ : PartialAssignment ι) (j : Fin w) : Option (ι × Bool) :=
    if hj : j.val < #ρ.support then (ρ.support.equivFin.symm ⟨j.val, hj⟩).val |> fun i =>
      (ρ i).map (i, ·) else none
  have hf {ρ : PartialAssignment ι} (hρ : #ρ.support ≤ w) {i b} :
      ρ i = some b ↔ ∃ j, f ρ j = some (i, b) :=
    ⟨fun hi => let k := ρ.support.equivFin ⟨i, mem_support.2 (by simp [hi])⟩
      ⟨⟨k.val, k.isLt.trans_le hρ⟩, by simp [f, k, hi]⟩,
     fun ⟨j, hj⟩ => by grind [Option.map_eq_some_iff]⟩
  exact (card_le_card_of_injOn f (fun _ _ => mem_univ _) fun ρ₁ h₁ ρ₂ h₂ heq =>
    funext fun i => Option.ext fun b => by
      rw [hf (mem_filter.1 h₁).2, hf (mem_filter.1 h₂).2, heq]).trans_eq (by simp [Nat.mul_comm])

end Cslib.BitString.PartialAssignment
