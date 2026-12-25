/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.SyntacticMonoid
import CslibFrontier.Computability.Languages.Code.SyntacticClass
import CslibFrontier.Computability.Languages.ContextFreeLanguage
import CslibFrontier.Computability.Languages.ContextFreePumping

/-!
# The syntactic monoid of `{0ⁿ1ⁿ2ⁿ}`

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §8, Example 8.1, p. 568] take
`X = {0, 1, 2}` and `L = {0ⁿ1ⁿ2ⁿ | n ∈ ℕ}`, where `ℕ` is the set of positive integers (p. 516).
They observe that `L` is an infix code that is not regular, so `syn L` is infinite; that the
residue `W_L` contains `021` and is the zero of `syn L`; that `{λ}` and `L` are syntactic
classes; and that `c = L/P_L` is a disjunctive annihilator distinct from `1` and `0` with
`c = x c y → x = y = 1`, lying in the core of `syn L`.

The structural part of the argument works for every infix code of nonempty words; it is
`IsInfixFree.syntacticMonoid_conditions`, which also gives `core(syn L) = {c, 0}`. Here `X` is
`Fin 3`.

## Main results

* `isInfixFree_zeroOneTwoBlocks`: `L` is an infix code.
* `not_isRegular_zeroOneTwoBlocks`, `infinite_syntacticMonoid_zeroOneTwoBlocks`: `L` is not
  regular (it is not even context-free), so `syn L` is infinite.
* `syntacticMonoid_zeroOneTwoBlocks`: the residue contains `021` and is the zero class, and the
  remaining claims of Example 8.1 about `{λ}`, `L` and `c`.

The remark after the example, that these properties characterize the syntactic monoids of infix
codes (ref. [101]), is not formalized here; Theorem 8.1 for infix codes is
`exists_mulEquiv_syntacticMonoid_isInfixFree_iff`.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open FreeMonoid

/-- The language `{0ⁿ1ⁿ2ⁿ | n ≥ 1}` over `{0, 1, 2}` of [JurgensenKonstantinidis1997,
Example 8.1]. -/
abbrev zeroOneTwoBlocks : Language (Fin 3) :=
  {w | ∃ n, w = List.replicate (n + 1) 0 ++ List.replicate (n + 1) 1 ++ List.replicate (n + 1) 2}

/-- The letters of `0ⁿ1ⁿ2ⁿ` by position. -/
private theorem getElem?_blocks (n i : ℕ) :
    (List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n (2 : Fin 3))[i]? =
      if i < n then some 0 else if i < 2 * n then some 1 else if i < 3 * n then some 2
        else none := by
  simp only [List.getElem?_append, List.getElem?_replicate, List.length_append,
    List.length_replicate]
  split_ifs <;> first | rfl | omega

/-- The letters of an infix `x` of `s ++ x ++ t`, read off at shifted positions. -/
private theorem getElem?_append_append {α : Type} (s x t : List α) {j : ℕ}
    (hj : j < x.length) : (s ++ x ++ t)[s.length + j]? = x[j]? := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

/-- The letter `k` occurs in `0ⁿ1ⁿ2ⁿ` exactly at the positions `k n, …, (k + 1) n - 1`. -/
private theorem getElem?_blocks_eq_some (n i : ℕ) (k : Fin 3) :
    (List.replicate n 0 ++ List.replicate n 1 ++ List.replicate n (2 : Fin 3))[i]? = some k ↔
      k.val * n ≤ i ∧ i < (k.val + 1) * n := by
  rw [getElem?_blocks]
  fin_cases k <;> split_ifs <;>
    simp only [Option.some.injEq, reduceCtorEq, Fin.ext_iff, Fin.val_zero,
      Fin.val_one, Fin.val_two, Fin.isValue, true_iff, false_iff] <;> omega

/-- **[JurgensenKonstantinidis1997, Example 8.1]**: `{0ⁿ1ⁿ2ⁿ | n ≥ 1}` is an infix code. -/
theorem isInfixFree_zeroOneTwoBlocks : IsInfixFree zeroOneTwoBlocks := by
  rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ ⟨s, t, h⟩
  have probe : ∀ j (k : Fin 3), k.val * (m + 1) ≤ j ∧ j < (k.val + 1) * (m + 1) →
      k.val * (n + 1) ≤ s.length + j ∧ s.length + j < (k.val + 1) * (n + 1) := fun j k hj => by
    have hl : j < (List.replicate (m + 1) 0 ++ List.replicate (m + 1) 1 ++
        List.replicate (m + 1) (2 : Fin 3)).length := by
      simp only [List.length_append, List.length_replicate]
      have : (k.val + 1) * (m + 1) ≤ 3 * (m + 1) := Nat.mul_le_mul_right _ k.isLt
      omega
    rw [← getElem?_blocks_eq_some, ← h, getElem?_append_append s _ t hl]
    exact (getElem?_blocks_eq_some _ _ k).mpr hj
  have e1 := probe m 0 (by simp only [Fin.isValue, Fin.val_zero]; omega)
  have e2 := probe (m + 1) 1 (by simp only [Fin.isValue, Fin.val_one]; omega)
  have e3 := probe (2 * m + 1) 1 (by simp only [Fin.isValue, Fin.val_one]; omega)
  have e4 := probe (2 * m + 2) 2 (by simp only [Fin.isValue, Fin.val_two]; omega)
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at e1 e2 e3 e4
  have hs : s = [] := List.eq_nil_of_length_eq_zero (by omega)
  have hmn : m = n := by omega
  subst hs hmn
  have := congrArg List.length h
  simp only [List.length_append, List.length_replicate, List.nil_append] at this h
  rw [← h, List.eq_nil_of_length_eq_zero (by omega : t.length = 0), List.append_nil]

/-- **[JurgensenKonstantinidis1997, Example 8.1]**: `{0ⁿ1ⁿ2ⁿ | n ≥ 1}` is not regular; it is not
even context-free (`not_isContextFree_anbncn`). -/
theorem not_isRegular_zeroOneTwoBlocks : ¬ zeroOneTwoBlocks.IsRegular := fun h =>
  not_isContextFree_anbncn (a := (0 : Fin 3)) (b := 1) (c := 2) (by decide) (by decide)
    (IsRegular.isContextFree h)

/-- **[JurgensenKonstantinidis1997, Example 8.1]**: the syntactic monoid of `{0ⁿ1ⁿ2ⁿ | n ≥ 1}` is
infinite. -/
theorem infinite_syntacticMonoid_zeroOneTwoBlocks :
    Infinite zeroOneTwoBlocks.SyntacticMonoid :=
  not_finite_iff_infinite.mp fun h => not_isRegular_zeroOneTwoBlocks
    ((_root_.Language.IsRegular.iff_finite_syntacticMonoid _).mpr h)

/-- The word `021` lies in the residue of `{0ⁿ1ⁿ2ⁿ | n ≥ 1}`: it has no context in the
language. -/
private theorem append_zeroTwoOne_append_notMem (a b : List (Fin 3)) :
    a ++ [0, 2, 1] ++ b ∉ zeroOneTwoBlocks := by
  rintro ⟨n, h⟩
  have e1 := getElem?_append_append a [0, 2, 1] b (j := 0) (by decide)
  have e2 := getElem?_append_append a [0, 2, 1] b (j := 1) (by decide)
  rw [h] at e1 e2
  have h1 := (getElem?_blocks_eq_some _ _ 0).mp e1
  have h2 := (getElem?_blocks_eq_some _ _ 2).mp e2
  simp only [Fin.isValue, Fin.val_zero, Fin.val_two] at h1 h2
  omega

/-- **[JurgensenKonstantinidis1997, Example 8.1]**: in the syntactic monoid of
`L = {0ⁿ1ⁿ2ⁿ | n ≥ 1}` with syntactic morphism `σ`, the word `021` lies in the residue `W_L`,
which is the class of `021` and the zero `0`; the class of the empty word is `{λ}`, so
`syn L \ {1}` is a subsemigroup; `L` is the class `c` of `012`; `c` is disjunctive, `1 ≠ c ≠ 0`,
`c = x c y` implies `x = y = 1`, `c` is an annihilator, and `core(syn L) = {c, 0}` (so every
ideal other than `{0}` contains `c`, as the source shows). -/
theorem syntacticMonoid_zeroOneTwoBlocks :
    (∀ a b, a ++ [0, 2, 1] ++ b ∉ zeroOneTwoBlocks) ∧
      (∀ w, zeroOneTwoBlocks.homSyntacticMonoid (ofList w) =
          zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 2, 1]) ↔
        ∀ a b, a ++ w ++ b ∉ zeroOneTwoBlocks) ∧
      IsZeroElem (zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 2, 1])) ∧
      (∀ w, zeroOneTwoBlocks.homSyntacticMonoid (ofList w) = 1 ↔ w = []) ∧
      (∀ x y : zeroOneTwoBlocks.SyntacticMonoid, x * y = 1 → x = 1 ∧ y = 1) ∧
      (∀ w, zeroOneTwoBlocks.homSyntacticMonoid (ofList w) =
          zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 1, 2]) ↔ w ∈ zeroOneTwoBlocks) ∧
      IsDisjunctiveElem (zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 1, 2])) ∧
      zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 1, 2]) ≠ 1 ∧
      zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 1, 2]) ≠
        zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 2, 1]) ∧
      (∀ x y, zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 1, 2]) =
          x * zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 1, 2]) * y → x = 1 ∧ y = 1) ∧
      IsAnnihilator (zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 2, 1]))
        (zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 1, 2])) ∧
      monoidCore (zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 2, 1])) =
        {zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 1, 2]),
          zeroOneTwoBlocks.homSyntacticMonoid (ofList [0, 2, 1])} := by
  have hz := isZeroElem_homSyntacticMonoid_of_forall_not_mem append_zeroTwoOne_append_notMem
  obtain ⟨hone, h1, hc, z, hz', hd, hc1, hcz, hcxy, hann, hcore⟩ :=
    isInfixFree_zeroOneTwoBlocks.syntacticMonoid_conditions (u := [0, 1, 2])
      (fun ⟨n, h⟩ => by simpa using congrArg List.length h) ⟨0, rfl⟩
  obtain rfl := hz'.eq hz
  exact ⟨append_zeroTwoOne_append_notMem,
    homSyntacticMonoid_eq_iff_forall_not_mem append_zeroTwoOne_append_notMem, hz, hone, h1, hc,
    hd, hc1, hcz, hcxy, hann, hcore⟩

end Cslib.Language
