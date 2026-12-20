/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Languages.SyntacticMonoid
public import CslibFrontier.Foundations.Algebra.AperiodicMonoid
public import CslibFrontier.Logics.SecondOrder.WordMSO.McNaughtonPapert
import Cslib.Computability.Languages.Language
import CslibFrontier.Computability.Languages.SyntacticMonoid
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Foundations.Combinatorics.Words.Power
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Schützenberger's theorem: star-free languages are exactly the aperiodic ones

Over a finite alphabet, a language is star-free if and only if it is recognized by a finite
aperiodic monoid, if and only if it is regular and its syntactic monoid is aperiodic
[Schützenberger 1965][Schutzenberger1965]. With the McNaughton–Papert theorem
(`Cslib.Logic.WordMSO.foDefinable_iff_isStarFree`) this gives the classical trinity
`FO[<] = star-free = aperiodic` [Diekert–Gastin][DiekertGastin2008].

Aperiodicity is the shared predicate `Cslib.IsAperiodicMonoid` from
`CslibFrontier.Foundations.Algebra.AperiodicMonoid` (every element satisfies `m ^ (t + 1) = m ^ t`
for some `t`), and the syntactic monoid is `Language.SyntacticMonoid` from cslib.

## Proof

* **Star-free ⇒ aperiodic.** A language is `n`-aperiodic (`IsAperiodicOfIndex n L`) when
  `u xⁿ v ∈ L ↔ u xⁿ⁺¹ v ∈ L` for all words `u, x, v`. By induction on star-free expressions,
  every star-free language is `n`-aperiodic for some `n`: letters are `2`-aperiodic, Boolean
  operations preserve the index, and if `K` and `L` are `n`-aperiodic then `K · L` is
  `(2n + 1)`-aperiodic, because a factorization of `u x^k v` with `k ≥ 2n + 1` leaves at least `n`
  copies of `x` entirely on one side of the cut. An `n`-aperiodic language has an aperiodic
  syntactic monoid.
* **Aperiodic ⇒ star-free.** Following Kufleitner's local-divisor proof [Kufleitner2014]
  (with local divisors as in [DiekertGastin2008]), for a finite aperiodic monoid `M` and a letter
  map `f : A → M`, every language `{w | (w.map f).prod = m}` is star-free, by induction on
  `(|M|, |A|)` lexicographically. If every letter maps to `1` the language is empty or everything.
  Otherwise pick a letter `c` with `f c ≠ 1`; aperiodicity makes `f c` a non-unit, so the local
  divisor `f c · M ∩ M · f c` (with product `(x · f c) ∘ (f c · y) = x · f c · y`) is a smaller
  aperiodic monoid. Every word factors uniquely as `w₀ c (u₁ c ⋯ uₖ c) wₖ₊₁` with `c`-free blocks.
  The `c`-free parts are handled by induction on the alphabet, the middle part by induction on the
  monoid applied to the local divisor over the alphabet `M` of block values, and a substitution
  lemma (`c`-free blocks followed by `c` form a code) transports star-freeness back.
* **Decision procedure.** For a DFA with state set `Q`, every transition map of a word is the
  transition map of a word of length at most `N = |Q → Q|` (pigeonhole), and the syntactic monoid
  of its language has at most `N` elements, so the language is star-free if and only if it is
  `N`-aperiodic. `starFreeTest` checks `N`-aperiodicity on the finitely many transition maps.

## Main definitions

* `Cslib.Language.IsAperiodicOfIndex`: `u xⁿ v ∈ L ↔ u xⁿ⁺¹ v ∈ L` for all words `u, x, v`.
* `Cslib.Language.transitionMaps`: the transition maps of the words of length at most `k` of a DFA.
* `Cslib.Language.starFreeTest`: a computable star-freeness test for DFA languages.

## Main results

* `Cslib.Language.IsStarFree.exists_isAperiodicOfIndex`: star-free languages are `n`-aperiodic
  for some `n`.
* `Cslib.Language.IsAperiodicOfIndex.isAperiodicMonoid_syntacticMonoid`: an `n`-aperiodic language
  has an aperiodic syntactic monoid.
* `Cslib.Language.isStarFree_preimage_of_isAperiodicMonoid`: every language recognized by a finite
  aperiodic monoid is star-free.
* `Cslib.Language.isStarFree_iff_exists_isAperiodicMonoid`,
  `Cslib.Language.isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid`,
  `Cslib.Language.isStarFree_iff_isRegular_and_exists_isAperiodicOfIndex`: **Schützenberger's
  theorem**.
* `Cslib.Logic.WordMSO.foDefinable_iff_exists_isAperiodicMonoid`,
  `Cslib.Logic.WordMSO.foDefinable_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid`: the trinity
  `FO[<] = star-free = aperiodic`.
* `Cslib.Language.starFreeTest_eq_true_iff`: `starFreeTest` is sound and complete, and
  `Cslib.Language.decidableIsStarFreeLanguage` makes star-freeness of DFA languages decidable.

## References

* [M. P. Schützenberger, *On finite monoids having only trivial subgroups*][Schutzenberger1965]
* [V. Diekert and P. Gastin, *First-order definable languages*][DiekertGastin2008]
* [M. Kufleitner, *Star-free languages and local divisors*][Kufleitner2014]
* [R. McNaughton and S. Papert, *Counter-Free Automata*][McNaughtonPapert1971]
-/

public section

namespace Cslib.Language

open FreeMonoid Cslib.Combinatorics.Words

/-! ### Powers of words and aperiodicity thresholds -/

section Threshold

variable {α : Type*}

/-- A language `L` is `n`-aperiodic when one more copy of a factor that is already repeated `n`
times never changes membership: `u xⁿ v ∈ L ↔ u xⁿ⁺¹ v ∈ L` for all words `u`, `x` and `v`. -/
@[expose] def IsAperiodicOfIndex (n : ℕ) (L : _root_.Language α) : Prop :=
  ∀ u x v : List α, u ++ (List.replicate n x).flatten ++ v ∈ L ↔
    u ++ (List.replicate (n + 1) x).flatten ++ v ∈ L

/-- `xⁱ x xʲ` has `i + 1 + j` copies of `x`. -/
private theorem wordPow_append_append_wordPow (i j : ℕ) (x : List α) :
    wordPow x i ++ x ++ wordPow x j = wordPow x (i + 1 + j) := by
  rw [wordPow_add, wordPow_add, wordPow_one]

private theorem isAperiodicOfIndex_iff {n : ℕ} {L : _root_.Language α} :
    IsAperiodicOfIndex n L ↔
      ∀ u x v : List α, u ++ wordPow x n ++ v ∈ L ↔ u ++ wordPow x (n + 1) ++ v ∈ L :=
  Iff.rfl

theorem IsAperiodicOfIndex.succ {n : ℕ} {L : _root_.Language α} (h : IsAperiodicOfIndex n L) :
    IsAperiodicOfIndex (n + 1) L := by
  rw [isAperiodicOfIndex_iff] at h ⊢
  intro u x v
  rw [wordPow_succ' _ n, wordPow_succ' _ (n + 1)]
  simpa only [List.append_assoc] using h (u ++ x) x v

theorem IsAperiodicOfIndex.mono {n m : ℕ} {L : _root_.Language α} (h : IsAperiodicOfIndex n L)
    (hnm : n ≤ m) : IsAperiodicOfIndex m L := by
  induction hnm with
  | refl => exact h
  | step _ ih => exact ih.succ

/-- Above the threshold, one more copy never changes membership. -/
private theorem IsAperiodicOfIndex.iff_of_le {n i : ℕ} {L : _root_.Language α}
    (h : IsAperiodicOfIndex n L) (hi : n ≤ i) (u x v : List α) :
    u ++ wordPow x i ++ v ∈ L ↔ u ++ wordPow x (i + 1) ++ v ∈ L :=
  (h.mono hi) u x v

theorem IsAperiodicOfIndex.compl {n : ℕ} {L : _root_.Language α} (h : IsAperiodicOfIndex n L) :
    IsAperiodicOfIndex n Lᶜ := fun u x v => not_congr (h u x v)

theorem IsAperiodicOfIndex.add {n : ℕ} {K L : _root_.Language α} (hK : IsAperiodicOfIndex n K)
    (hL : IsAperiodicOfIndex n L) : IsAperiodicOfIndex n (K + L) := fun u x v => by
  simp only [Language.mem_add]
  exact or_congr (hK u x v) (hL u x v)

theorem isAperiodicOfIndex_zero_language (n : ℕ) :
    IsAperiodicOfIndex n (0 : _root_.Language α) :=
  fun _ _ _ => iff_of_false (Language.notMem_zero _) (Language.notMem_zero _)

theorem isAperiodicOfIndex_singleton (a : α) :
    IsAperiodicOfIndex 2 ({[a]} : _root_.Language α) := by
  rw [isAperiodicOfIndex_iff]
  intro u x v
  by_cases hx : x = []
  · rw [hx, wordPow_nil, wordPow_nil]
  · have hlen : 1 ≤ x.length := List.length_pos_iff.2 hx
    refine iff_of_false (fun h => ?_) (fun h => ?_)
    · have := congrArg List.length (Set.mem_singleton_iff.1 h)
      simp only [List.length_append, wordPow_length, List.length_singleton] at this
      omega
    · have := congrArg List.length (Set.mem_singleton_iff.1 h)
      simp only [List.length_append, wordPow_length, List.length_singleton] at this
      omega

/-- **Cutting a power.** A factorization `y · z` of `u xᵏ v` cuts inside `u`, inside one copy of
`x`, or inside `v`. -/
private theorem cut_wordPow {x : List α} :
    ∀ (k : ℕ) {u v y z : List α}, u ++ wordPow x k ++ v = y ++ z →
      (∃ y', u = y ++ y' ∧ z = y' ++ wordPow x k ++ v) ∨
      (∃ i j x₁ x₂, i + 1 + j = k ∧ x = x₁ ++ x₂ ∧ y = u ++ wordPow x i ++ x₁ ∧
        z = x₂ ++ wordPow x j ++ v) ∨
      (∃ v₁ v₂, v = v₁ ++ v₂ ∧ y = u ++ wordPow x k ++ v₁ ∧ z = v₂)
  | 0, u, v, y, z, h => by
    rw [wordPow_zero, List.append_nil] at h
    rcases List.append_eq_append_iff.1 h with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
    · exact .inr (.inr ⟨a, z, rfl, by rw [wordPow_zero, List.append_nil], rfl⟩)
    · exact .inl ⟨b, rfl, by rw [wordPow_zero, List.append_nil]⟩
  | k + 1, u, v, y, z, h => by
    have h' : (u ++ x) ++ wordPow x k ++ v = y ++ z := by
      rw [← h, wordPow_succ']; simp only [List.append_assoc]
    rcases cut_wordPow k h' with ⟨y', hy', rfl⟩ | ⟨i, j, x₁, x₂, hij, hx, rfl, rfl⟩ |
        ⟨v₁, v₂, rfl, rfl, rfl⟩
    · rcases List.append_eq_append_iff.1 hy' with ⟨a, rfl, rfl⟩ | ⟨b, rfl, rfl⟩
      · refine .inr (.inl ⟨0, k, a, y', by omega, rfl, ?_, rfl⟩)
        rw [wordPow_zero, List.append_nil]
      · refine .inl ⟨b, rfl, ?_⟩
        rw [wordPow_succ']; simp only [List.append_assoc]
    · refine .inr (.inl ⟨i + 1, j, x₁, x₂, by omega, hx, ?_, rfl⟩)
      rw [wordPow_succ']; simp only [List.append_assoc]
    · refine .inr (.inr ⟨v₁, z, rfl, ?_, rfl⟩)
      rw [wordPow_succ']; simp only [List.append_assoc]

/-- Above the threshold `2n + 1`, adding a copy preserves membership in `K · L`. -/
private theorem mul_step_up {n : ℕ} {K L : _root_.Language α} (hK : IsAperiodicOfIndex n K)
    (hL : IsAperiodicOfIndex n L) {k : ℕ} (hk : 2 * n + 1 ≤ k) {u x v : List α}
    (h : u ++ wordPow x k ++ v ∈ K * L) : u ++ wordPow x (k + 1) ++ v ∈ K * L := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Language.mem_mul.1 h
  rcases cut_wordPow k hyz.symm with ⟨y', rfl, rfl⟩ | ⟨i, j, x₁, x₂, hij, rfl, rfl, rfl⟩ |
      ⟨v₁, v₂, rfl, rfl, rfl⟩
  · refine Language.mem_mul.2 ⟨y, hy, y' ++ wordPow x (k + 1) ++ v, ?_, by simp⟩
    exact (hL.iff_of_le (by omega) y' x v).1 hz
  · by_cases hi : n ≤ i
    · refine Language.mem_mul.2 ⟨u ++ wordPow (x₁ ++ x₂) (i + 1) ++ x₁,
        (hK.iff_of_le hi u (x₁ ++ x₂) x₁).1 hy, _, hz, ?_⟩
      have := wordPow_append_append_wordPow (i + 1) j (x₁ ++ x₂)
      rw [show k + 1 = i + 1 + 1 + j by omega, ← this]
      simp only [List.append_assoc]
    · refine Language.mem_mul.2 ⟨_, hy, x₂ ++ wordPow (x₁ ++ x₂) (j + 1) ++ v,
        (hL.iff_of_le (by omega) x₂ (x₁ ++ x₂) v).1 hz, ?_⟩
      have := wordPow_append_append_wordPow i (j + 1) (x₁ ++ x₂)
      rw [show k + 1 = i + 1 + (j + 1) by omega, ← this]
      simp only [List.append_assoc]
  · refine Language.mem_mul.2 ⟨u ++ wordPow x (k + 1) ++ v₁, ?_, z, hz, by simp⟩
    exact (hK.iff_of_le (by omega) u x v₁).1 hy

/-- Above the threshold `2n + 1`, removing a copy preserves membership in `K · L`. -/
private theorem mul_step_down {n : ℕ} {K L : _root_.Language α} (hK : IsAperiodicOfIndex n K)
    (hL : IsAperiodicOfIndex n L) {k : ℕ} (hk : 2 * n + 1 ≤ k) {u x v : List α}
    (h : u ++ wordPow x (k + 1) ++ v ∈ K * L) : u ++ wordPow x k ++ v ∈ K * L := by
  obtain ⟨y, hy, z, hz, hyz⟩ := Language.mem_mul.1 h
  rcases cut_wordPow (k + 1) hyz.symm with ⟨y', rfl, rfl⟩ | ⟨i, j, x₁, x₂, hij, rfl, rfl, rfl⟩ |
      ⟨v₁, v₂, rfl, rfl, rfl⟩
  · refine Language.mem_mul.2 ⟨y, hy, y' ++ wordPow x k ++ v, ?_, by simp⟩
    exact (hL.iff_of_le (by omega) y' x v).2 hz
  · by_cases hi : n + 1 ≤ i
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
      refine Language.mem_mul.2 ⟨u ++ wordPow (x₁ ++ x₂) (n + i) ++ x₁,
        (hK.iff_of_le (by omega) u (x₁ ++ x₂) x₁).2 (by simpa only [Nat.add_right_comm] using hy),
        _, hz, ?_⟩
      have := wordPow_append_append_wordPow (n + i) j (x₁ ++ x₂)
      rw [show k = n + i + 1 + j by omega, ← this]
      simp only [List.append_assoc]
    · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      refine Language.mem_mul.2 ⟨_, hy, x₂ ++ wordPow (x₁ ++ x₂) j ++ v,
        (hL.iff_of_le (by omega) x₂ (x₁ ++ x₂) v).2 hz, ?_⟩
      have := wordPow_append_append_wordPow i j (x₁ ++ x₂)
      rw [show k = i + 1 + j by omega, ← this]
      simp only [List.append_assoc]
  · refine Language.mem_mul.2 ⟨u ++ wordPow x k ++ v₁, ?_, z, hz, by simp⟩
    exact (hK.iff_of_le (by omega) u x v₁).2 hy

theorem IsAperiodicOfIndex.mul {n : ℕ} {K L : _root_.Language α} (hK : IsAperiodicOfIndex n K)
    (hL : IsAperiodicOfIndex n L) : IsAperiodicOfIndex (2 * n + 1) (K * L) := by
  rw [isAperiodicOfIndex_iff]
  exact fun u x v => ⟨mul_step_up hK hL le_rfl, mul_step_down hK hL le_rfl⟩

/-- Every star-free expression denotes an `n`-aperiodic language for some `n`. -/
theorem StarFreeExpression.exists_isAperiodicOfIndex :
    ∀ e : StarFreeExpression α, ∃ n, IsAperiodicOfIndex n e.matches'
  | .zero => ⟨0, isAperiodicOfIndex_zero_language 0⟩
  | .char a => ⟨2, isAperiodicOfIndex_singleton a⟩
  | .plus e f => by
    obtain ⟨n, hn⟩ := exists_isAperiodicOfIndex e
    obtain ⟨m, hm⟩ := exists_isAperiodicOfIndex f
    exact ⟨max n m, (hn.mono (le_max_left n m)).add (hm.mono (le_max_right n m))⟩
  | .compl e => by
    obtain ⟨n, hn⟩ := exists_isAperiodicOfIndex e
    exact ⟨n, hn.compl⟩
  | .comp e f => by
    obtain ⟨n, hn⟩ := exists_isAperiodicOfIndex e
    obtain ⟨m, hm⟩ := exists_isAperiodicOfIndex f
    exact ⟨2 * max n m + 1, (hn.mono (le_max_left n m)).mul (hm.mono (le_max_right n m))⟩

/-- **Star-free languages are aperiodic**: every star-free language is `n`-aperiodic for some
`n`. -/
theorem IsStarFree.exists_isAperiodicOfIndex {L : _root_.Language α} (h : IsStarFree L) :
    ∃ n, IsAperiodicOfIndex n L := by
  obtain ⟨e, rfl⟩ := h
  exact e.exists_isAperiodicOfIndex

end Threshold

/-! ### Syntactic monoids -/

section Syntactic

variable {α : Type}

private theorem ofList_wordPow (k : ℕ) (x : List α) :
    FreeMonoid.ofList (wordPow x k) = FreeMonoid.ofList x ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPow_succ', FreeMonoid.ofList_append, ih, pow_succ']

/-- An `n`-aperiodic language has an aperiodic syntactic monoid. -/
theorem IsAperiodicOfIndex.isAperiodicMonoid_syntacticMonoid {n : ℕ} {L : _root_.Language α}
    (h : IsAperiodicOfIndex n L) : IsAperiodicMonoid L.SyntacticMonoid := by
  intro m
  obtain ⟨x, rfl⟩ := L.MyhillCongruence.toCon.mk'_surjective m
  refine ⟨n, ?_⟩
  rw [← map_pow, ← map_pow, ← FreeMonoid.ofList_toList x, ← ofList_wordPow, ← ofList_wordPow]
  exact Language.homSyntacticMonoid_iff_myhillCongruence.2 fun w z =>
    (h w (FreeMonoid.toList x) z).symm

end Syntactic

/-! ### Aperiodic monoids recognize star-free languages -/

section Aperiodic

variable {A M : Type} [Monoid M]

/-- The image of a concatenation of blocks `u ++ [c]`. -/
private theorem prod_map_flatten_blocks (f : A → M) (c : A) (us : List (List A)) :
    (((us.map (· ++ [c])).flatten).map f).prod =
      ((us.map fun u => (u.map f).prod).map (· * f c)).prod := by
  induction us with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, List.prod_append, ih,
      List.prod_cons, List.map_nil, List.prod_nil, mul_one, mul_assoc]

/-! #### The local divisor -/

/-- The carrier `c M ∩ M c` of the local divisor of `M` at `c`. -/
private def LocDiv (c : M) : Type := {p : M // (∃ x, p = x * c) ∧ ∃ y, p = c * y}

namespace LocDiv

variable {c : M}

private theorem mul_right_wd {p : M} (hp : ∃ x, p = x * c) {y y' : M} (h : c * y = c * y') :
    p * y = p * y' := by
  obtain ⟨x, rfl⟩ := hp
  rw [mul_assoc, h, ← mul_assoc]

/-- The local-divisor product `(x c) ∘ (c y) = x c y`. -/
private noncomputable def mul' (p q : LocDiv c) : LocDiv c :=
  ⟨p.val * q.property.2.choose, by
    obtain ⟨xp, hxp⟩ := p.property.1
    obtain ⟨xq, hxq⟩ := q.property.1
    obtain ⟨yp, hyp⟩ := p.property.2
    refine ⟨⟨xp * xq, ?_⟩, ⟨yp * q.property.2.choose, ?_⟩⟩
    · rw [hxp, mul_assoc, ← q.property.2.choose_spec, hxq, mul_assoc]
    · rw [hyp, mul_assoc]⟩

private theorem val_mul' (p q : LocDiv c) {y : M} (hy : q.val = c * y) : (mul' p q).val =
    p.val * y :=
  mul_right_wd p.property.1 (q.property.2.choose_spec.symm.trans hy)

/-- The identity `c` of the local divisor. -/
private def one' : LocDiv c := ⟨c, ⟨1, (one_mul c).symm⟩, ⟨1, (mul_one c).symm⟩⟩

private noncomputable instance : Monoid (LocDiv c) where
  one := one'
  mul := mul'
  mul_assoc p q r := by
    obtain ⟨yq, hyq⟩ := q.property.2
    obtain ⟨yr, hyr⟩ := r.property.2
    apply Subtype.ext
    change (mul' (mul' p q) r).val = (mul' p (mul' q r)).val
    have hqr : (mul' q r).val = c * (yq * yr) := by rw [val_mul' q r hyr, hyq, mul_assoc]
    rw [val_mul' _ r hyr, val_mul' p q hyq, val_mul' p (mul' q r) hqr, mul_assoc]
  one_mul q := by
    obtain ⟨y, hy⟩ := q.property.2
    apply Subtype.ext
    change (mul' one' q).val = q.val
    rw [val_mul' _ q hy, hy]
    rfl
  mul_one p := by
    apply Subtype.ext
    change (mul' p one').val = p.val
    rw [val_mul' p _ (y := 1) (mul_one c).symm, mul_one]

private theorem val_one : (1 : LocDiv c).val = c := rfl

private theorem val_mul (p q : LocDiv c) {y : M} (hy : q.val = c * y) : (p * q).val = p.val * y :=
  val_mul' p q hy

private instance [Finite M] : Finite (LocDiv c) :=
  inferInstanceAs (Finite {p : M // (∃ x, p = x * c) ∧ ∃ y, p = c * y})

private theorem card_lt [Finite M] (hc : ¬ ((∃ x, (1 : M) = x * c) ∧ ∃ y, (1 : M) = c * y)) :
    Nat.card (LocDiv c) < Nat.card M :=
  Finite.card_subtype_lt (p := fun p : M => (∃ x, p = x * c) ∧ ∃ y, p = c * y) hc

private theorem isAperiodicMonoid (hM : IsAperiodicMonoid M) : IsAperiodicMonoid (LocDiv c) := by
  intro p
  obtain ⟨y, hy⟩ := p.property.2
  have hpow : ∀ k : ℕ, (p ^ (k + 1)).val = c * y ^ (k + 1) := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one, pow_one, hy]
    | succ k ih => rw [pow_succ, val_mul _ p hy, ih, pow_succ y (k + 1), mul_assoc]
  obtain ⟨t, ht⟩ := hM y
  refine ⟨t + 1, Subtype.ext ?_⟩
  rw [hpow (t + 1), hpow t, pow_succ y (t + 1), ht, ← pow_succ, ht]

/-- The letter `t ↦ c t c` of the local divisor. -/
private def gen (c t : M) : LocDiv c := ⟨c * t * c, ⟨c * t, rfl⟩, ⟨t * c, mul_assoc c t c⟩⟩

private theorem val_prod_map_gen (ts : List M) :
    ((ts.map (gen c)).prod).val = c * (ts.map (· * c)).prod := by
  induction ts with
  | nil => simp [val_one]
  | cons t ts ih =>
    rw [List.map_cons, List.prod_cons, val_mul _ _ ih, List.map_cons, List.prod_cons]
    simp only [gen, mul_assoc]

end LocDiv

/-! #### Star-free languages over sub-alphabets -/

private theorem exists_map_val_eq {p : A → Prop} :
    ∀ w : List A, (∀ a ∈ w, p a) → ∃ v : List {a // p a}, v.map Subtype.val = w
  | [], _ => ⟨[], rfl⟩
  | a :: w, h => by
    obtain ⟨v, hv⟩ := exists_map_val_eq w fun b hb => h b (List.mem_cons_of_mem a hb)
    exact ⟨⟨a, h a List.mem_cons_self⟩ :: v, by rw [List.map_cons, hv]⟩

/-- The words over `A` using only letters satisfying `p`. -/
private def allMem (p : A → Prop) : _root_.Language A := {w | ∀ a ∈ w, p a}

private theorem mem_allMem {p : A → Prop} {w : List A} : w ∈ allMem p ↔ ∀ a ∈ w, p a := Iff.rfl

/-- The image in `A` of a language over the sub-alphabet `{a // p a}`. -/
private def liftLang {p : A → Prop} (K : _root_.Language {a // p a}) : _root_.Language A :=
  {w | ∃ v ∈ K, v.map Subtype.val = w}

private theorem mem_liftLang {p : A → Prop} {K : _root_.Language {a // p a}} {w : List A} :
    w ∈ liftLang K ↔ ∃ v ∈ K, v.map Subtype.val = w := Iff.rfl

private theorem mem_compl_language {β : Type*} {L : _root_.Language β} {w : List β} :
    w ∈ Lᶜ ↔ w ∉ L := Iff.rfl

private theorem mem_top_language {β : Type*} (w : List β) : w ∈ (⊤ : _root_.Language β) :=
  trivial

/-- Over a finite alphabet, a star-free language over a sub-alphabet is star-free over the
alphabet. -/
private theorem isStarFree_liftLang [Finite A] {p : A → Prop} :
    ∀ e : StarFreeExpression {a // p a}, IsStarFree (liftLang e.matches')
  | .zero => by
    have h : liftLang (StarFreeExpression.zero : StarFreeExpression {a // p a}).matches' =
        (0 : _root_.Language A) := by
      refine Set.ext fun w => iff_of_false ?_ (Language.notMem_zero w)
      rintro ⟨v, hv, -⟩
      exact Language.notMem_zero v hv
    rw [h]
    exact IsStarFree.zero
  | .char b => by
    have h : liftLang (StarFreeExpression.char b).matches' = ({[b.val]} : _root_.Language A) := by
      refine Set.ext fun w => ?_
      change w ∈ liftLang _ ↔ w ∈ ({[b.val]} : _root_.Language A)
      rw [mem_liftLang, _root_.Language.mem_singleton]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [(_root_.Language.mem_singleton _ _).1 hv]
        rfl
      · rintro rfl
        exact ⟨[b], rfl, rfl⟩
    rw [h]
    exact IsStarFree.char b.val
  | .plus e f => by
    have h : liftLang (e.plus f).matches' = liftLang e.matches' + liftLang f.matches' := by
      refine Set.ext fun w => ?_
      change w ∈ liftLang _ ↔ w ∈ liftLang e.matches' + liftLang f.matches'
      rw [Language.mem_add, mem_liftLang, mem_liftLang, mem_liftLang]
      constructor
      · rintro ⟨v, hv, rfl⟩
        rcases (Language.mem_add _ _ _).1 hv with hv | hv
        exacts [.inl ⟨v, hv, rfl⟩, .inr ⟨v, hv, rfl⟩]
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        exacts [⟨v, (Language.mem_add _ _ _).2 (.inl hv), rfl⟩,
          ⟨v, (Language.mem_add _ _ _).2 (.inr hv), rfl⟩]
    rw [h]
    exact (isStarFree_liftLang e).add (isStarFree_liftLang f)
  | .comp e f => by
    have h : liftLang (e.comp f).matches' = liftLang e.matches' * liftLang f.matches' := by
      refine Set.ext fun w => ?_
      change w ∈ liftLang _ ↔ w ∈ liftLang e.matches' * liftLang f.matches'
      rw [mem_liftLang]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := Language.mem_mul.1 hv
        exact Language.mem_mul.2 ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩,
          (List.map_append ..).symm⟩
      · intro hw
        obtain ⟨_, ⟨v₁, hv₁, rfl⟩, _, ⟨v₂, hv₂, rfl⟩, rfl⟩ := Language.mem_mul.1 hw
        exact ⟨v₁ ++ v₂, Language.mem_mul.2 ⟨v₁, hv₁, v₂, hv₂, rfl⟩, List.map_append ..⟩
    rw [h]
    exact (isStarFree_liftLang e).mul (isStarFree_liftLang f)
  | .compl e => by
    have h : liftLang e.compl.matches' = allMem p ⊓ (liftLang e.matches')ᶜ := by
      refine Set.ext fun w => ?_
      change w ∈ liftLang _ ↔ w ∈ allMem p ⊓ (liftLang e.matches')ᶜ
      rw [Language.mem_inf, mem_compl_language, mem_liftLang, mem_allMem, mem_liftLang]
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ⟨fun a ha => ?_, ?_⟩
        · obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
          exact b.property
        · rintro ⟨v', hv', heq⟩
          exact hv (List.map_injective_iff.2 Subtype.val_injective heq ▸ hv')
      · rintro ⟨hw, hne⟩
        obtain ⟨v, rfl⟩ := exists_map_val_eq w hw
        exact ⟨v, fun hv => hne ⟨v, hv, rfl⟩, rfl⟩
    rw [h]
    exact (IsStarFree.setOf_forall_mem p).inf (isStarFree_liftLang e).compl

/-! #### Blocks ending in a marker letter -/

/-- Factorizations into `c`-free blocks each followed by `c` are unique. -/
private theorem blocks_inj {c : A} :
    ∀ {us vs : List (List A)}, (∀ u ∈ us, c ∉ u) → (∀ v ∈ vs, c ∉ v) →
      (us.map (· ++ [c])).flatten = (vs.map (· ++ [c])).flatten → us = vs
  | [], [], _, _, _ => rfl
  | [], v :: vs, _, _, h => by simp at h
  | u :: us, [], _, _, h => by simp at h
  | u :: us, v :: vs, hus, hvs, h => by
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.singleton_append] at h
    obtain ⟨rfl, h'⟩ :=
      (List.append_cons_inj_of_notMem_prefix (hus u List.mem_cons_self)
        (hvs v List.mem_cons_self)).1 h
    rw [blocks_inj (fun u hu => hus u (List.mem_cons_of_mem _ hu))
      (fun v hv => hvs v (List.mem_cons_of_mem _ hv)) h']

/-- Every word is a concatenation of `c`-free blocks each followed by `c`, then a `c`-free tail. -/
private theorem exists_blocks_append (c : A) :
    ∀ w : List A, ∃ us : List (List A), ∃ r : List A, (∀ u ∈ us, c ∉ u) ∧ c ∉ r ∧
      w = (us.map (· ++ [c])).flatten ++ r
  | [] => ⟨[], [], by simp, by simp, rfl⟩
  | a :: w => by
    obtain ⟨us, r, hus, hr, rfl⟩ := exists_blocks_append c w
    by_cases ha : a = c
    · subst ha
      exact ⟨[] :: us, r, by simpa using hus, hr, by simp⟩
    · cases us with
      | nil => exact ⟨[], a :: r, by simp, by simp [Ne.symm ha, hr], by simp⟩
      | cons u us =>
        refine ⟨(a :: u) :: us, r, ?_, hr, by simp⟩
        simp only [List.mem_cons, forall_eq_or_imp] at hus ⊢
        exact ⟨by simp [Ne.symm ha, hus.1], hus.2⟩

/-- The words whose `c`-free blocks, each followed by `c`, have images spelling a word of `K`. -/
private def blocks (c : A) (f : A → M) (K : _root_.Language M) : _root_.Language A :=
  {w | ∃ us : List (List A), (∀ u ∈ us, c ∉ u) ∧ (us.map (· ++ [c])).flatten = w ∧
    us.map (fun u => (u.map f).prod) ∈ K}

private theorem mem_blocks {c : A} {f : A → M} {K : _root_.Language M} {w : List A} :
    w ∈ blocks c f K ↔ ∃ us : List (List A), (∀ u ∈ us, c ∉ u) ∧
      (us.map (· ++ [c])).flatten = w ∧ us.map (fun u => (u.map f).prod) ∈ K := Iff.rfl

/-- The `c`-free words with image `t`. -/
private def cfree (c : A) (f : A → M) (t : M) : _root_.Language A :=
  {w | c ∉ w ∧ (w.map f).prod = t}

private theorem mem_cfree {c : A} {f : A → M} {t : M} {w : List A} :
    w ∈ cfree c f t ↔ c ∉ w ∧ (w.map f).prod = t := Iff.rfl

private theorem blocks_top_eq (c : A) (f : A → M) :
    blocks c f ⊤ = 1 + ⊤ * {[c]} := by
  refine Set.ext fun w => ?_
  change w ∈ blocks c f ⊤ ↔ w ∈ (1 + ⊤ * {[c]} : _root_.Language A)
  rw [mem_blocks, Language.mem_add, Language.mem_one]
  constructor
  · rintro ⟨us, -, rfl, -⟩
    induction us with
    | nil => exact .inl rfl
    | cons u us ih =>
      refine .inr (Language.mem_mul.2 ?_)
      rcases ih with h | h
      · exact ⟨u, mem_top_language u, [c], rfl, by simp [List.flatten_cons, h]⟩
      · obtain ⟨p, -, q, hq, hpq⟩ := Language.mem_mul.1 h
        refine ⟨u ++ [c] ++ p, mem_top_language _, q, hq, ?_⟩
        rw [List.map_cons, List.flatten_cons, ← hpq, List.append_assoc]
  · rintro (rfl | h)
    · exact ⟨[], by simp, rfl, mem_top_language _⟩
    · obtain ⟨p, -, q, hq, rfl⟩ := Language.mem_mul.1 h
      rw [(_root_.Language.mem_singleton _ _).1 hq]
      obtain ⟨us, r, hus, hr, rfl⟩ := exists_blocks_append c p
      refine ⟨us ++ [r], ?_, by simp, mem_top_language _⟩
      simp only [List.mem_append, List.mem_singleton]
      rintro u (hu | rfl)
      exacts [hus u hu, hr]

private theorem isStarFree_blocks [Finite A] (c : A) (f : A → M)
    (hcf : ∀ t : M, IsStarFree (cfree c f t)) :
    ∀ e : StarFreeExpression M, IsStarFree (blocks c f e.matches')
  | .zero => by
    have h : blocks c f (StarFreeExpression.zero : StarFreeExpression M).matches' =
        (0 : _root_.Language A) := by
      refine Set.ext fun w => iff_of_false ?_ (Language.notMem_zero w)
      rintro ⟨us, -, -, h⟩
      exact Language.notMem_zero _ h
    rw [h]
    exact IsStarFree.zero
  | .char t => by
    have h : blocks c f (StarFreeExpression.char t).matches' = cfree c f t * {[c]} := by
      refine Set.ext fun w => ?_
      change w ∈ blocks c f _ ↔ w ∈ cfree c f t * {[c]}
      rw [mem_blocks]
      constructor
      · rintro ⟨us, hus, rfl, hts⟩
        obtain ⟨u, rfl, hu⟩ :=
          List.map_eq_singleton_iff.1 ((_root_.Language.mem_singleton _ _).1 hts)
        exact Language.mem_mul.2 ⟨u, mem_cfree.2 ⟨hus u (by simp), hu⟩, [c], rfl, by simp⟩
      · intro hw
        obtain ⟨u, hu, _, hc, rfl⟩ := Language.mem_mul.1 hw
        obtain ⟨hcu, hu⟩ := mem_cfree.1 hu
        rw [(_root_.Language.mem_singleton _ _).1 hc]
        exact ⟨[u], by simpa using hcu, by simp, by simp [hu]⟩
    rw [h]
    exact (hcf t).mul (IsStarFree.char c)
  | .plus e g => by
    have h : blocks c f (e.plus g).matches' = blocks c f e.matches' + blocks c f g.matches' := by
      refine Set.ext fun w => ?_
      change w ∈ blocks c f _ ↔ w ∈ blocks c f e.matches' + blocks c f g.matches'
      rw [Language.mem_add, mem_blocks, mem_blocks, mem_blocks]
      constructor
      · rintro ⟨us, hus, hw, h⟩
        rcases (Language.mem_add _ _ _).1 h with h | h
        exacts [.inl ⟨us, hus, hw, h⟩, .inr ⟨us, hus, hw, h⟩]
      · rintro (⟨us, hus, hw, h⟩ | ⟨us, hus, hw, h⟩)
        exacts [⟨us, hus, hw, (Language.mem_add _ _ _).2 (.inl h)⟩,
          ⟨us, hus, hw, (Language.mem_add _ _ _).2 (.inr h)⟩]
    rw [h]
    exact (isStarFree_blocks c f hcf e).add (isStarFree_blocks c f hcf g)
  | .comp e g => by
    have h : blocks c f (e.comp g).matches' = blocks c f e.matches' * blocks c f g.matches' := by
      refine Set.ext fun w => ?_
      change w ∈ blocks c f _ ↔ w ∈ blocks c f e.matches' * blocks c f g.matches'
      rw [mem_blocks]
      constructor
      · rintro ⟨us, hus, rfl, h⟩
        obtain ⟨ts₁, hts₁, ts₂, hts₂, hts⟩ := Language.mem_mul.1 h
        obtain ⟨us₁, us₂, rfl, rfl, rfl⟩ := List.map_eq_append_iff.1 hts.symm
        refine Language.mem_mul.2 ⟨_, ⟨us₁, fun u hu => hus u (by simp [hu]), rfl, hts₁⟩, _,
          ⟨us₂, fun u hu => hus u (by simp [hu]), rfl, hts₂⟩, by simp⟩
      · intro hw
        obtain ⟨_, ⟨us₁, hus₁, rfl, h₁⟩, _, ⟨us₂, hus₂, rfl, h₂⟩, rfl⟩ := Language.mem_mul.1 hw
        refine ⟨us₁ ++ us₂, ?_, by simp, ?_⟩
        · simp only [List.mem_append]
          rintro u (hu | hu)
          exacts [hus₁ u hu, hus₂ u hu]
        · rw [List.map_append]
          exact Language.mem_mul.2 ⟨_, h₁, _, h₂, rfl⟩
    rw [h]
    exact (isStarFree_blocks c f hcf e).mul (isStarFree_blocks c f hcf g)
  | .compl e => by
    have htop : IsStarFree (blocks c f ⊤) := by
      rw [blocks_top_eq]
      exact IsStarFree.one.add (IsStarFree.top.mul (IsStarFree.char c))
    have h : blocks c f e.compl.matches' = blocks c f ⊤ ⊓ (blocks c f e.matches')ᶜ := by
      refine Set.ext fun w => ?_
      change w ∈ blocks c f _ ↔ w ∈ blocks c f ⊤ ⊓ (blocks c f e.matches')ᶜ
      rw [Language.mem_inf, mem_compl_language, mem_blocks, mem_blocks, mem_blocks]
      constructor
      · rintro ⟨us, hus, rfl, h⟩
        refine ⟨⟨us, hus, rfl, mem_top_language _⟩, ?_⟩
        rintro ⟨vs, hvs, heq, h'⟩
        exact h (blocks_inj hvs hus heq ▸ h')
      · rintro ⟨⟨us, hus, rfl, -⟩, hne⟩
        exact ⟨us, hus, rfl, fun h => hne ⟨us, hus, rfl, h⟩⟩
    rw [h]
    exact htop.inf (isStarFree_blocks c f hcf e).compl

/-! #### The induction -/

/-- The words whose image under `f` is `m`. -/
private def prodEq (f : A → M) (m : M) : _root_.Language A := {w | (w.map f).prod = m}

private theorem mem_prodEq {f : A → M} {m : M} {w : List A} :
    w ∈ prodEq f m ↔ (w.map f).prod = m := Iff.rfl

/-- If every letter maps to `1`, the language `prodEq f m` is empty or everything. -/
private theorem isStarFree_prodEq_of_forall_eq_one (f : A → M) (hf : ∀ a, f a = 1) (m : M) :
    IsStarFree (prodEq f m) := by
  have hw : ∀ w : List A, (w.map f).prod = 1 := fun w =>
    List.prod_eq_one fun x hx => by
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      exact hf a
  by_cases hm : m = 1
  · have h : prodEq f m = (⊤ : _root_.Language A) :=
      Set.ext fun w => iff_of_true (mem_prodEq.2 (by rw [hw, hm])) (mem_top_language w)
    rw [h]
    exact IsStarFree.top
  · have h : prodEq f m = (0 : _root_.Language A) :=
      Set.ext fun w => iff_of_false (fun h => hm ((mem_prodEq.1 h).symm.trans (hw w)))
        (Language.notMem_zero w)
    rw [h]
    exact IsStarFree.zero

/-- **Unique factorization around a marker letter `c`.** -/
private theorem prodEq_eq (c : A) (f : A → M) (m : M) :
    prodEq f m =
      cfree c f m + ⨆ i : {i : M × LocDiv (f c) × M // i.1 * i.2.1.val * i.2.2 = m},
        cfree c f i.val.1 * {[c]} *
          blocks c f {ts : List M | (ts.map (LocDiv.gen (f c))).prod = i.val.2.1} *
          cfree c f i.val.2.2 := by
  refine Set.ext fun w => ?_
  change w ∈ prodEq f m ↔ w ∈ (_ : _root_.Language A)
  rw [mem_prodEq, Language.mem_add, Language.mem_iSup]
  constructor
  · intro hw
    by_cases hcw : c ∈ w
    · right
      obtain ⟨us, r, hus, hr, rfl⟩ := exists_blocks_append c w
      cases us with
      | nil => simp [hr] at hcw
      | cons u us =>
        have hu : c ∉ u := hus u List.mem_cons_self
        have hus' : ∀ v ∈ us, c ∉ v := fun v hv => hus v (List.mem_cons_of_mem u hv)
        let x : LocDiv (f c) :=
          ((us.map fun v => (v.map f).prod).map (LocDiv.gen (f c))).prod
        have hx : x.val = f c * ((us.map fun v => (v.map f).prod).map (· * f c)).prod :=
          LocDiv.val_prod_map_gen _
        refine ⟨⟨((u.map f).prod, x, (r.map f).prod), ?_⟩, ?_⟩
        · rw [← hw, hx]
          simp only [List.map_cons, List.flatten_cons, List.map_append, List.prod_append,
            prod_map_flatten_blocks, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
            mul_assoc]
        · refine Language.mem_mul.2 ⟨u ++ [c] ++ (us.map (· ++ [c])).flatten,
            Language.mem_mul.2 ⟨u ++ [c], Language.mem_mul.2 ⟨u, mem_cfree.2 ⟨hu, rfl⟩, [c],
              rfl, rfl⟩, _, mem_blocks.2 ⟨us, hus', rfl, rfl⟩, rfl⟩, r,
              mem_cfree.2 ⟨hr, rfl⟩, ?_⟩
          simp only [List.map_cons, List.flatten_cons, List.append_assoc]
    · exact .inl (mem_cfree.2 ⟨hcw, hw⟩)
  · rintro (h | ⟨⟨⟨m₀, x, m₁⟩, hi⟩, hw⟩)
    · exact (mem_cfree.1 h).2
    · obtain ⟨w', hw', w₁, hw₁, rfl⟩ := Language.mem_mul.1 hw
      obtain ⟨w'', hw'', _, hb, rfl⟩ := Language.mem_mul.1 hw'
      obtain ⟨us, -, rfl, hus⟩ := mem_blocks.1 hb
      obtain ⟨w₀, hw₀, _, hc, rfl⟩ := Language.mem_mul.1 hw''
      rw [(_root_.Language.mem_singleton _ _).1 hc]
      have hus : ((us.map fun u => (u.map f).prod).map (LocDiv.gen (f c))).prod = x := hus
      have hx : x.val = f c * ((us.map fun u => (u.map f).prod).map (· * f c)).prod := by
        rw [← hus, LocDiv.val_prod_map_gen]
      rw [← hi]
      simp only [List.map_append, List.prod_append, (mem_cfree.1 hw₀).2, (mem_cfree.1 hw₁).2,
        prod_map_flatten_blocks, hx, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one, mul_assoc]

private theorem isStarFree_prodEq_aux :
    ∀ (n : ℕ) (M : Type) [Monoid M] [Finite M], Nat.card M ≤ n → IsAperiodicMonoid M →
      ∀ (k : ℕ) (A : Type) [Finite A], Nat.card A ≤ k → ∀ (f : A → M) (m : M),
        IsStarFree (prodEq f m) := by
  intro n
  induction n with
  | zero =>
    intro M _ _ hM
    have : 0 < Nat.card M := Nat.card_pos (α := M)
    omega
  | succ n ihM =>
    intro M _ _ hcardM hM k
    induction k with
    | zero =>
      intro A _ hA f m
      refine isStarFree_prodEq_of_forall_eq_one f (fun a => ?_) m
      have : 0 < Nat.card A := Nat.card_pos_iff.2 ⟨⟨a⟩, inferInstance⟩
      omega
    | succ k ihA =>
      intro A _ hA f m
      classical
      by_cases hall : ∀ a, f a = 1
      · exact isStarFree_prodEq_of_forall_eq_one f hall m
      push Not at hall
      obtain ⟨c, hc⟩ := hall
      -- `f c` is not a unit.
      have hnu : ¬ ((∃ x, (1 : M) = x * f c) ∧ ∃ y, (1 : M) = f c * y) := by
        rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        have hxy : x = y := by
          calc x = x * (f c * y) := by rw [← hy, mul_one]
            _ = (x * f c) * y := (mul_assoc _ _ _).symm
            _ = y := by rw [← hx, one_mul]
        subst hxy
        obtain ⟨t, ht⟩ := hM (f c)
        have hpow : ∀ j : ℕ, f c ^ j * x ^ j = 1 := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (f c), ← hy, one_mul, ih]
        apply hc
        calc f c = f c * (f c ^ t * x ^ t) := by rw [hpow t, mul_one]
          _ = f c ^ (t + 1) * x ^ t := by rw [← mul_assoc, ← pow_succ']
          _ = 1 := by rw [ht, hpow t]
      -- The `c`-free parts: induction on the alphabet.
      have hcf : ∀ t : M, IsStarFree (cfree c f t) := fun t => by
        have hB : Nat.card {a : A // a ≠ c} ≤ k := by
          have := Finite.card_subtype_lt (p := fun a : A => a ≠ c) (x := c) (by simp)
          omega
        obtain ⟨e, he⟩ := ihA {a : A // a ≠ c} hB (fun b => f b.val) t
        have h : cfree c f t = liftLang e.matches' := by
          rw [he]
          refine Set.ext fun w => ?_
          change w ∈ cfree c f t ↔ w ∈ liftLang _
          rw [mem_cfree, mem_liftLang]
          constructor
          · rintro ⟨hcw, rfl⟩
            obtain ⟨v, rfl⟩ := exists_map_val_eq (p := fun a : A => a ≠ c) w
              fun a ha hac => hcw (hac ▸ ha)
            exact ⟨v, mem_prodEq.2 (by simp), rfl⟩
          · rintro ⟨v, hv, rfl⟩
            refine ⟨fun hmem => ?_, ?_⟩
            · obtain ⟨b, -, hb⟩ := List.mem_map.1 hmem
              exact b.property hb
            · simpa [List.map_map, Function.comp_def] using mem_prodEq.1 hv
        rw [h]
        exact isStarFree_liftLang e
      -- The middle part: induction on the monoid, through the local divisor.
      have hmid : ∀ x : LocDiv (f c),
          IsStarFree (blocks c f {ts : List M | (ts.map (LocDiv.gen (f c))).prod = x}) := by
        intro x
        obtain ⟨e, he⟩ := ihM (LocDiv (f c)) (by have := LocDiv.card_lt hnu; omega)
          (LocDiv.isAperiodicMonoid hM) (Nat.card M) M le_rfl (LocDiv.gen (f c)) x
        have h : blocks c f {ts : List M | (ts.map (LocDiv.gen (f c))).prod = x} =
            blocks c f e.matches' := by rw [he]; rfl
        rw [h]
        exact isStarFree_blocks c f hcf e
      rw [prodEq_eq c f m]
      exact (hcf m).add (IsStarFree.iSup fun i =>
        (((hcf _).mul (IsStarFree.char c)).mul (hmid _)).mul (hcf _))

/-- **Aperiodic ⇒ star-free** [Kufleitner2014]: for a finite aperiodic
monoid `M` and a letter map `f`, every language `{w | (w.map f).prod = m}` over a finite alphabet
is star-free. -/
theorem isStarFree_setOf_prod_map_eq [Finite A] [Finite M] (hM : IsAperiodicMonoid M)
    (f : A → M) (m : M) : IsStarFree {w : List A | (w.map f).prod = m} :=
  isStarFree_prodEq_aux _ M le_rfl hM _ A le_rfl f m

private theorem map_ofList_eq_prod (f : FreeMonoid A →* M) :
    ∀ w : List A, f (FreeMonoid.ofList w) = (w.map (f ∘ FreeMonoid.of)).prod
  | [] => by rw [FreeMonoid.ofList_nil, map_one, List.map_nil, List.prod_nil]
  | a :: w => by
    rw [FreeMonoid.ofList_cons, map_mul, map_ofList_eq_prod f w, List.map_cons, List.prod_cons]
    rfl

/-- **Languages recognized by finite aperiodic monoids are star-free.** -/
theorem isStarFree_preimage_of_isAperiodicMonoid [Finite A] [Finite M] (hM : IsAperiodicMonoid M)
    (f : FreeMonoid A →* M) (S : Set M) : IsStarFree ((f ∘ FreeMonoid.ofList) ⁻¹' S) := by
  have h : ((f ∘ FreeMonoid.ofList) ⁻¹' S : _root_.Language A) =
      ⨆ m : S, prodEq (f ∘ FreeMonoid.of) m.val := by
    refine Set.ext fun w => ?_
    change f (FreeMonoid.ofList w) ∈ S ↔ w ∈ ⨆ m : S, prodEq (f ∘ FreeMonoid.of) m.val
    rw [Language.mem_iSup, map_ofList_eq_prod]
    exact ⟨fun hw => ⟨⟨_, hw⟩, rfl⟩, fun ⟨m, hm⟩ => (mem_prodEq.1 hm) ▸ m.property⟩
  rw [h]
  exact IsStarFree.iSup fun m => isStarFree_prodEq_aux _ M le_rfl hM _ A le_rfl _ m.val

end Aperiodic

/-! ### Schützenberger's theorem -/

section Main

variable {α : Type} [Finite α] {L : _root_.Language α}

/-- **Schützenberger's theorem** [Schützenberger 1965][Schutzenberger1965]: over a finite
alphabet, a language is star-free if and only if it is regular and its syntactic monoid is
aperiodic. -/
theorem isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid :
    IsStarFree L ↔ L.IsRegular ∧ IsAperiodicMonoid L.SyntacticMonoid := by
  refine ⟨fun h => ⟨h.isRegular, ?_⟩, fun ⟨hreg, hap⟩ => ?_⟩
  · obtain ⟨n, hn⟩ := h.exists_isAperiodicOfIndex
    exact hn.isAperiodicMonoid_syntacticMonoid
  · have : Finite L.SyntacticMonoid := (Language.IsRegular.iff_finite_syntacticMonoid L).1 hreg
    have := isStarFree_preimage_of_isAperiodicMonoid hap L.homSyntacticMonoid
      ((L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L)
    rwa [Cslib.ForMathlib.Language.preimage_image_homSyntacticMonoid] at this

/-- **Schützenberger's theorem**, monoid form: over a finite alphabet, a language is star-free if
and only if it is recognized by a finite aperiodic monoid. -/
theorem isStarFree_iff_exists_isAperiodicMonoid :
    IsStarFree L ↔ ∃ (M : Type) (_ : Monoid M) (_ : Finite M), IsAperiodicMonoid M ∧
      ∃ (f : FreeMonoid α →* M) (S : Set M), (f ∘ FreeMonoid.ofList) ⁻¹' S = L := by
  refine ⟨fun h => ?_, fun ⟨M, _, _, hM, f, S, hfS⟩ => ?_⟩
  · obtain ⟨hreg, hap⟩ := isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid.1 h
    exact ⟨L.SyntacticMonoid, inferInstance,
      (Language.IsRegular.iff_finite_syntacticMonoid L).1 hreg, hap, L.homSyntacticMonoid,
      (L.homSyntacticMonoid ∘ FreeMonoid.ofList) '' L,
      Cslib.ForMathlib.Language.preimage_image_homSyntacticMonoid L⟩
  · rw [← hfS]
    exact isStarFree_preimage_of_isAperiodicMonoid hM f S

/-- **Schützenberger's theorem**, combinatorial form: over a finite alphabet, a language is
star-free if and only if it is regular and `n`-aperiodic for some `n`. -/
theorem isStarFree_iff_isRegular_and_exists_isAperiodicOfIndex :
    IsStarFree L ↔ L.IsRegular ∧ ∃ n, IsAperiodicOfIndex n L := by
  refine ⟨fun h => ⟨h.isRegular, h.exists_isAperiodicOfIndex⟩, fun ⟨hreg, n, hn⟩ => ?_⟩
  exact isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid.2
    ⟨hreg, hn.isAperiodicMonoid_syntacticMonoid⟩

end Main

/-! ### Deciding star-freeness of the language of a DFA -/

section Decide

open Cslib.Automata

/-- In a finite aperiodic monoid, every element satisfies `m ^ s = m ^ (s + 1)` as soon as `s` is
at least the cardinality of the monoid. -/
private theorem pow_eq_pow_succ_of_card_le {M : Type} [Monoid M] [Finite M]
    (hM : IsAperiodicMonoid M) {s : ℕ} (hs : Nat.card M ≤ s) (m : M) : m ^ s = m ^ (s + 1) := by
  classical
  have := Fintype.ofFinite M
  have hcard : Fintype.card M < Fintype.card (Fin (s + 1)) := by
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
    omega
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (s + 1) => m ^ (k : ℕ)) hcard
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  have heq : m ^ (i : ℕ) = m ^ (j : ℕ) := heq
  have hlt' : (i : ℕ) < j := hlt
  have hshift : ∀ r : ℕ, m ^ ((j : ℕ) + r) = m ^ ((i : ℕ) + r) := fun r => by
    rw [pow_add, pow_add, ← heq]
  have hper : ∀ p k : ℕ, m ^ ((i : ℕ) + k + p * ((j : ℕ) - i)) = m ^ ((i : ℕ) + k) := by
    intro p k
    induction p with
    | zero => rw [zero_mul, add_zero]
    | succ p ih =>
      rw [show (i : ℕ) + k + (p + 1) * ((j : ℕ) - i) = j + (k + p * ((j : ℕ) - i)) by
        rw [Nat.succ_mul]; omega, hshift, ← add_assoc, ih]
  obtain ⟨t, ht⟩ := hM m
  have hstab : ∀ k : ℕ, m ^ ((i : ℕ) + k) = m ^ t := fun k => by
    rw [← hper t k]
    refine pow_eq_of_pow_succ_eq ht _ ?_
    have : t ≤ t * ((j : ℕ) - i) := Nat.le_mul_of_pos_right t (by omega)
    omega
  have hi : m ^ ((i : ℕ) + 1) = m ^ (i : ℕ) := by rw [hstab 1, ← hstab 0, add_zero]
  have his : (i : ℕ) ≤ s := Nat.lt_succ_iff.1 i.isLt
  rw [pow_eq_of_pow_succ_eq hi s his, pow_eq_of_pow_succ_eq hi (s + 1) (by omega)]

/-- A syntactic monoid in which every element satisfies `m ^ n = m ^ (n + 1)` makes the language
`n`-aperiodic. -/
private theorem isAperiodicOfIndex_of_syntacticMonoid {α : Type} {L : _root_.Language α} {n : ℕ}
    (h : ∀ m : L.SyntacticMonoid, m ^ n = m ^ (n + 1)) : IsAperiodicOfIndex n L := by
  rw [isAperiodicOfIndex_iff]
  intro u x v
  have hx := h (L.homSyntacticMonoid (FreeMonoid.ofList x))
  rw [← map_pow, ← map_pow, ← ofList_wordPow, ← ofList_wordPow] at hx
  exact Language.homSyntacticMonoid_iff_myhillCongruence.1 hx u v

variable {α State : Type}

/-- The transition maps of the words of length at most `k` of a DFA, computed by closure. -/
@[expose] def transitionMaps [Fintype α] [Fintype State] [DecidableEq State]
    (dfa : DA.FinAcc State α) : ℕ → Finset (State → State)
  | 0 => {id}
  | k + 1 => transitionMaps dfa k ∪ (transitionMaps dfa k ×ˢ (Finset.univ : Finset α)).image
      fun p => fun s => dfa.tr (p.1 s) p.2

/-- **A sound and complete decision procedure for star-freeness of DFA languages.** With
`N = |State → State|`, it checks `σ (τ_x^N q) ∈ F ↔ σ (τ_x^(N + 1) q) ∈ F` for every reachable state
`q` and all transition maps `τ_x`, `σ` of words. -/
@[expose] def starFreeTest [Fintype α] [Fintype State] [DecidableEq State]
    (dfa : DA.FinAcc State α) [DecidablePred (· ∈ dfa.accept)] : Bool :=
  decide (∀ τ ∈ transitionMaps dfa (Fintype.card (State → State)),
    ∀ x ∈ transitionMaps dfa (Fintype.card (State → State)),
      ∀ σ ∈ transitionMaps dfa (Fintype.card (State → State)),
        (σ (x^[Fintype.card (State → State)] (τ dfa.start)) ∈ dfa.accept ↔
          σ (x^[Fintype.card (State → State) + 1] (τ dfa.start)) ∈ dfa.accept))

variable (dfa : DA.FinAcc State α)

/-- The transition map of a word. -/
private def trMap (w : List α) : State → State := fun s => dfa.mtr s w

private theorem trMap_append (w v : List α) : trMap dfa (w ++ v) = trMap dfa v ∘ trMap dfa w :=
  funext fun _ => FLTS.mtr_append_eq

private theorem trMap_concat (w : List α) (a : α) (s : State) :
    trMap dfa (w ++ [a]) s = dfa.tr (trMap dfa w s) a :=
  FLTS.mtr_concat_eq

private theorem trMap_wordPow (k : ℕ) (x : List α) :
    trMap dfa (wordPow x k) = (trMap dfa x)^[k] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPow_succ', trMap_append, ih, Function.iterate_succ]

private theorem mem_language_iff (w : List α) :
    w ∈ Acceptor.language dfa ↔ trMap dfa w dfa.start ∈ dfa.accept := Iff.rfl

section Finite

variable [Fintype State] [DecidableEq State]

/-- Every transition map is realized by a word of length at most `|State → State|`. -/
private theorem exists_short (w : List α) :
    ∃ w' : List α, w'.length ≤ Fintype.card (State → State) ∧ trMap dfa w' = trMap dfa w := by
  induction h : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases hn : n ≤ Fintype.card (State → State)
    · exact ⟨w, h ▸ hn, rfl⟩
    · have hcard : Fintype.card (State → State) < Fintype.card (Fin (w.length + 1)) := by
        rw [Fintype.card_fin]
        omega
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun i : Fin (w.length + 1) => trMap dfa (w.take i)) hcard
      wlog hlt : i < j generalizing i j
      · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
      have heq : trMap dfa (w.take i) = trMap dfa (w.take j) := heq
      have hlt' : (i : ℕ) < j := hlt
      have hj : (j : ℕ) ≤ w.length := Nat.lt_succ_iff.1 j.isLt
      have hlen : (w.take i ++ w.drop j).length < n := by
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      have htr : trMap dfa (w.take i ++ w.drop j) = trMap dfa w := by
        rw [trMap_append, heq, ← trMap_append, List.take_append_drop]
      obtain ⟨w', h₁, h₂⟩ := ih _ hlen (w.take i ++ w.drop j) rfl
      exact ⟨w', h₁, h₂.trans htr⟩

/-- The syntactic monoid of a DFA language has at most `|State → State|` elements. -/
private theorem card_syntacticMonoid_le :
    Nat.card (Acceptor.language dfa).SyntacticMonoid ≤ Fintype.card (State → State) := by
  classical
  let L := Acceptor.language dfa
  let g : {τ : State → State // ∃ w : List α, trMap dfa w = τ} → L.SyntacticMonoid :=
    fun τ => L.homSyntacticMonoid (FreeMonoid.ofList τ.property.choose)
  have hg : Function.Surjective g := by
    intro m
    obtain ⟨x, rfl⟩ := L.MyhillCongruence.toCon.mk'_surjective m
    refine ⟨⟨trMap dfa (FreeMonoid.toList x), _, rfl⟩, ?_⟩
    have hspec := (⟨_, rfl⟩ :
      ∃ w : List α, trMap dfa w = trMap dfa (FreeMonoid.toList x)).choose_spec
    change L.homSyntacticMonoid (FreeMonoid.ofList _) =
      L.homSyntacticMonoid (FreeMonoid.ofList (FreeMonoid.toList x))
    refine Language.homSyntacticMonoid_iff_myhillCongruence.2 fun u v => ?_
    change u ++ _ ++ v ∈ Acceptor.language dfa ↔ u ++ _ ++ v ∈ Acceptor.language dfa
    rw [mem_language_iff, mem_language_iff, trMap_append, trMap_append, trMap_append,
      trMap_append, hspec]
  calc Nat.card L.SyntacticMonoid
      ≤ Nat.card {τ : State → State // ∃ w : List α, trMap dfa w = τ} :=
        Nat.card_le_card_of_surjective g hg
    _ ≤ Nat.card (State → State) := Finite.card_subtype_le _
    _ = Fintype.card (State → State) := Nat.card_eq_fintype_card

variable [Fintype α]

private theorem mem_transitionMaps (k : ℕ) (τ : State → State) :
    τ ∈ transitionMaps dfa k ↔ ∃ w : List α, w.length ≤ k ∧ trMap dfa w = τ := by
  induction k generalizing τ with
  | zero =>
    simp only [transitionMaps, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    refine ⟨fun h => ⟨[], rfl, ?_⟩, fun ⟨w, hw, h⟩ => ?_⟩
    · exact h ▸ rfl
    · subst hw
      exact h.symm
  | succ k ih =>
    simp only [transitionMaps, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_univ, and_true, Prod.exists]
    constructor
    · rintro (h | ⟨τ', a, hτ', rfl⟩)
      · obtain ⟨w, hw, rfl⟩ := (ih τ).1 h
        exact ⟨w, by omega, rfl⟩
      · obtain ⟨w, hw, rfl⟩ := (ih τ').1 hτ'
        exact ⟨w ++ [a], by simp; omega, funext fun s => trMap_concat dfa w a s⟩
    · rintro ⟨w, hw, rfl⟩
      by_cases hwk : w.length ≤ k
      · exact .inl ((ih _).2 ⟨w, hwk, rfl⟩)
      · rcases w.eq_nil_or_concat with rfl | ⟨w', a, rfl⟩
        · exact .inl ((ih _).2 ⟨[], by simp, rfl⟩)
        · rw [List.concat_eq_append] at hw hwk ⊢
          refine .inr ⟨trMap dfa w', a, (ih _).2 ⟨w', by simp at hw; omega, rfl⟩, ?_⟩
          exact funext fun s => (trMap_concat dfa w' a s).symm

private theorem mem_transitionMaps_card (τ : State → State) :
    τ ∈ transitionMaps dfa (Fintype.card (State → State)) ↔ ∃ w : List α, trMap dfa w = τ := by
  rw [mem_transitionMaps]
  constructor
  · rintro ⟨w, -, h⟩
    exact ⟨w, h⟩
  · rintro ⟨w, rfl⟩
    exact exists_short dfa w

/-- **Correctness of `starFreeTest`**: it returns `true` exactly when the language of the DFA is
star-free (equivalently, by McNaughton–Papert, first-order definable). -/
theorem starFreeTest_eq_true_iff [DecidablePred (· ∈ dfa.accept)] :
    starFreeTest dfa = true ↔ IsStarFree (Acceptor.language dfa) := by
  set N := Fintype.card (State → State)
  have htest : starFreeTest dfa = true ↔ IsAperiodicOfIndex N (Acceptor.language dfa) := by
    unfold starFreeTest
    refine ⟨fun h => ?_, fun h => (@decide_eq_true_iff _ (id _)).2 ?_⟩
    · replace h := (@decide_eq_true_iff _ (id _)).1 h
      rw [isAperiodicOfIndex_iff]
      intro u x v
      have := h _ ((mem_transitionMaps_card dfa _).2 ⟨u, rfl⟩) _
        ((mem_transitionMaps_card dfa _).2 ⟨x, rfl⟩) _ ((mem_transitionMaps_card dfa _).2 ⟨v, rfl⟩)
      rw [mem_language_iff, mem_language_iff, trMap_append, trMap_append, trMap_append,
        trMap_append, trMap_wordPow, trMap_wordPow]
      exact this
    · rw [isAperiodicOfIndex_iff] at h
      intro τ hτ x hx σ hσ
      obtain ⟨u, rfl⟩ := (mem_transitionMaps_card dfa _).1 hτ
      obtain ⟨x, rfl⟩ := (mem_transitionMaps_card dfa _).1 hx
      obtain ⟨v, rfl⟩ := (mem_transitionMaps_card dfa _).1 hσ
      have := h u x v
      rw [mem_language_iff, mem_language_iff, trMap_append, trMap_append, trMap_append,
        trMap_append, trMap_wordPow, trMap_wordPow] at this
      exact this
  rw [htest]
  constructor
  · intro h
    refine isStarFree_iff_isRegular_and_exists_isAperiodicOfIndex.2 ⟨?_, N, h⟩
    exact Cslib.Language.IsRegular.iff_dfa.2 ⟨State, inferInstance, dfa, rfl⟩
  · intro h
    obtain ⟨hreg, hap⟩ := isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid.1 h
    have : Finite (Acceptor.language dfa).SyntacticMonoid :=
      (Language.IsRegular.iff_finite_syntacticMonoid _).1 hreg
    exact isAperiodicOfIndex_of_syntacticMonoid fun m =>
      pow_eq_pow_succ_of_card_le hap (card_syntacticMonoid_le dfa) m

/-- Star-freeness of DFA languages is decidable, through `starFreeTest`. -/
instance decidableIsStarFreeLanguage [DecidablePred (· ∈ dfa.accept)] :
    Decidable (IsStarFree (Acceptor.language dfa)) :=
  decidable_of_iff _ (starFreeTest_eq_true_iff dfa)

end Finite

end Decide

end Cslib.Language

namespace Cslib.Logic.WordMSO

open Cslib.Language

variable {α : Type} [Finite α] {L : _root_.Language α}

/-- **`FO[<] = aperiodic`**: over a finite alphabet, a language is first-order definable if and only
if it is recognized by a finite aperiodic monoid
([McNaughton–Papert][McNaughtonPapert1971] and [Schützenberger][Schutzenberger1965]). -/
theorem foDefinable_iff_exists_isAperiodicMonoid :
    FODefinable L ↔ ∃ (M : Type) (_ : Monoid M) (_ : Finite M), IsAperiodicMonoid M ∧
      ∃ (f : FreeMonoid α →* M) (S : Set M), (f ∘ FreeMonoid.ofList) ⁻¹' S = L :=
  foDefinable_iff_isStarFree.trans isStarFree_iff_exists_isAperiodicMonoid

/-- **`FO[<] = aperiodic`**, syntactic form: over a finite alphabet, a language is first-order
definable if and only if it is regular and its syntactic monoid is aperiodic. -/
theorem foDefinable_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid :
    FODefinable L ↔ L.IsRegular ∧ IsAperiodicMonoid L.SyntacticMonoid :=
  foDefinable_iff_isStarFree.trans isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid

end Cslib.Logic.WordMSO
