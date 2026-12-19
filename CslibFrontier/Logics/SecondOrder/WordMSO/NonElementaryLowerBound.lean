/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.SecondOrder.WordMSO.NonElementaryLowerBound.CounterWord
public import CslibFrontier.Logics.SecondOrder.WordMSO.NonElementaryLowerBound.FirstOrder
public import CslibFrontier.Logics.SecondOrder.WordMSO.NonElementaryLowerBound.StarFree
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.SecondOrder.WordMSO.McNaughtonPapert

/-!
# Non-elementary `tower(k)` lower bound for `FO[<]` and star-free expressions

Translating first-order logic over finite words (`FO[<]`) or star-free expressions into
nondeterministic finite automata (`NA.FinAcc`) or deterministic finite automata (`DA.FinAcc`)
cannot be bounded by any elementary function of the formula or expression size
[Stockmeyer–Meyer][StockmeyerMeyer1973], [Reinhardt][Reinhardt2002],
[Frick–Grohe][FrickGrohe2004].

Over a fixed five-letter alphabet `CounterSym` (`0`, `1`, `|`, `a`, `#`), the submodules construct
explicit counter-tree encodings (`CounterWord`), an `O(k²)`-size star-free expression family
(`StarFree`), and an `O(k²)`-size `FO[<]` sentence family (`FirstOrder`) separating diagonal pairs
`encWord k u # encWord k u` from off-diagonal pairs `encWord k u # encWord k v` (`u ≠ v`), yielding
a `Nat.twoTower (k + 1)` state lower bound via the NFA fooling-set lemma
([Glaister–Shallit][GlaisterShallit1996]). This barrel re-exports all three layers and derives the
asymptotic non-elementary separation theorems (`not_isElementaryBounded_foCounter`,
`not_isElementaryBounded_sfCounter`).

## Main definitions

* `Cslib.Logic.WordMSO.Formula.size`: AST size of a `WordMSO` formula.
* `Cslib.Language.StarFreeExpression.size`: AST size of a star-free expression.
* `Cslib.Logic.WordMSO.CounterSym`: the fixed five-letter counter alphabet.
* `Cslib.Logic.WordMSO.encWord`, `Cslib.Logic.WordMSO.counterLeft`,
  `Cslib.Logic.WordMSO.counterRight`: canonical counter words of height `k`
  (`Nat.twoTower (k + 1)` distinct values) and fooling pairs.
* `Cslib.Logic.WordMSO.sfMismatch`, `Cslib.Logic.WordMSO.sfCounterExpr`: explicit `O(k²)`-size
  star-free expressions.
* `Cslib.Logic.WordMSO.foCounterSentence`: explicit `O(k²)`-size `FO[<]` sentences.
* `Cslib.Logic.WordMSO.IsElementaryBounded`: upper bound by a fixed-height iterated exponential of
  a polynomial.

## Main results

* `Cslib.Automata.NA.FinAcc.card_le_of_foolingSet`,
  `Cslib.Automata.εNA.FinAcc.card_le_of_foolingSet`,
  `Cslib.Automata.DA.FinAcc.card_le_of_foolingSet`, `Cslib.Automata.dfa_card_le_of_foolingSet`:
  general NFA/ε-NFA/DFA fooling-set state lower bounds ([Glaister–Shallit][GlaisterShallit1996]).
* `Cslib.Logic.WordMSO.sfCounterExpr_size_le`, `Cslib.Logic.WordMSO.mem_sfCounterExpr_iff`,
  `Cslib.Logic.WordMSO.sfCounterExpr_nfa_card_ge`,
  `Cslib.Logic.WordMSO.sfCounterExpr_dfa_card_ge`: `O(k²)` star-free expression with
  `Nat.twoTower (k + 1)` state lower bound.
* `Cslib.Logic.WordMSO.isFO_foCounterSentence`, `Cslib.Logic.WordMSO.foCounterSentence_size_le`,
  `Cslib.Logic.WordMSO.mem_foCounterSentence_iff`, `Cslib.Logic.WordMSO.foDefinable_foCounter`,
  `Cslib.Logic.WordMSO.wordFO_foCounter_language`,
  `Cslib.Logic.WordMSO.foCounterSentence_nfa_card_ge`,
  `Cslib.Logic.WordMSO.foCounterSentence_dfa_card_ge`:
  `O(k²)` `FO[<]` sentence with `Nat.twoTower (k + 1)` state lower bound and Mathlib `wordLanguage`
  bridge.
* `Cslib.Logic.WordMSO.not_isElementaryBounded_foCounter`,
  `Cslib.Logic.WordMSO.not_isElementaryBounded_sfCounter`: non-elementary state-complexity lower
  bounds for `FO[<]` and star-free expressions.

## References

* [L. J. Stockmeyer and A. R. Meyer, *Word Problems Requiring Exponential
  Time*][StockmeyerMeyer1973]
* [K. Reinhardt, *The Complexity of Translating Logic to Finite Automata*][Reinhardt2002]
* [M. Frick and M. Grohe, *The complexity of first-order and monadic second-order logic
  revisited*][FrickGrohe2004]
* [I. Glaister and J. Shallit, *A lower bound technique for the size of nondeterministic finite
  automata*][GlaisterShallit1996]
* [R. McNaughton and S. Papert, *Counter-Free Automata*][McNaughtonPapert1971]
* [L. Libkin, *Elements of Finite Model Theory*][Libkin2004]
-/

public section

namespace Cslib.Logic.WordMSO

/-! ### Non-elementary state-complexity separation -/

/-- A bounding function `f : ℕ → ℕ` is **elementary** (`IsElementaryBounded f`) if it is bounded
everywhere by a fixed-height iterated exponential `(2 ^ ·)^[H]` of a polynomial `C * (n + 1) ^ d`.
-/
@[expose] def IsElementaryBounded (f : ℕ → ℕ) : Prop :=
  ∃ H C d : ℕ, ∀ n : ℕ, f n ≤ (2 ^ ·)^[H] (C * (n + 1) ^ d)

private theorem exists_elem_lt_twoTower {f : ℕ → ℕ} (hf : IsElementaryBounded f)
    {size : ℕ → ℕ} {B : ℕ} (hsize : ∀ k, size k ≤ B * (k + 1) ^ 2) :
    ∃ k : ℕ, f (size k) < Nat.twoTower (k + 1) := by
  obtain ⟨H, C, d, hfH⟩ := hf
  let g : ℕ → ℕ := fun k => C * (B * (k + 1) ^ 2 + 1) ^ d
  have hpoly : Cslib.PolynomiallyBounded g :=
    Cslib.polynomiallyBounded_iff_le.mpr ⟨C * (B + 1) ^ d, 2 * d, fun k =>
      calc C * (B * (k + 1) ^ 2 + 1) ^ d
          ≤ C * ((B + 1) * (k + 1) ^ 2) ^ d :=
            Nat.mul_le_mul_left C
              (Nat.pow_le_pow_left (by nlinarith [Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)]) d)
        _ = C * (B + 1) ^ d * (k + 1) ^ (2 * d) := by rw [mul_pow, ← pow_mul, mul_assoc]⟩
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
    (Cslib.PolynomiallyBounded.eventually_lt_two_pow hpoly)
  let n : ℕ := H + K₀ + 1
  let k : ℕ := Nat.twoTower (n + 2)
  have hmono : StrictMono (2 ^ · : ℕ → ℕ)^[H] :=
    StrictMono.iterate (fun _ _ => Nat.pow_lt_pow_right one_lt_two) H
  have hgk : g k < 2 ^ k := hK₀ k (le_trans (by omega : K₀ ≤ n + 2) (Nat.lt_twoTower (n + 2)).le)
  have hlt1 : f (size k) < (2 ^ ·)^[H + 1] k :=
    calc f (size k)
        ≤ (2 ^ ·)^[H] (C * (size k + 1) ^ d) := hfH (size k)
      _ ≤ (2 ^ ·)^[H] (g k) :=
        hmono.monotone (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
          (Nat.add_le_add_right (hsize k) 1) d))
      _ < (2 ^ ·)^[H] (2 ^ k) := hmono hgk
      _ = (2 ^ ·)^[H + 1] k := (Function.iterate_succ_apply _ _ _).symm
  have hle : H + 1 + Nat.logStar k ≤ k := by
    rw [Nat.logStar_twoTower]
    have h1 : 2 ^ (n + 2) ≤ k := Nat.pow_le_pow_right Nat.two_pos (Nat.lt_twoTower (n + 1))
    have h2 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
    rw [pow_succ'] at h1
    omega
  exact ⟨k, hlt1.trans_le <| (Nat.iterate_two_pow_le_twoTower (H + 1) k).trans <|
    (Nat.twoTower_monotone hle).trans (Nat.twoTower_lt_twoTower_succ k).le⟩

/-- **Non-elementary `FO[<]`-to-automaton lower bound** ([Stockmeyer–Meyer][StockmeyerMeyer1973],
[Reinhardt][Reinhardt2002], [Frick–Grohe][FrickGrohe2004]): no elementary function of sentence size
bounds the minimum state count of NFAs (or DFAs) recognizing `FO[<]` sentences over `CounterSym`.
Both non-vacuity (a finite DFA recognizes `(foCounterSentence k).language`) and the lower bound for
every recognizing NFA hold unconditionally. -/
theorem not_isElementaryBounded_foCounter {f : ℕ → ℕ} (hf : IsElementaryBounded f) :
    ∃ k : ℕ, (foCounterSentence k).IsFO ∧
      (∃ (Q₀ : Type) (_ : Fintype Q₀) (d : Cslib.Automata.DA.FinAcc Q₀ CounterSym),
        Cslib.Automata.Acceptor.language d = (foCounterSentence k).language) ∧
      ∀ (Q : Type*) [Fintype Q] (na : Cslib.Automata.NA.FinAcc Q CounterSym),
        Cslib.Automata.Acceptor.language na = (foCounterSentence k).language →
          f (foCounterSentence k).size < Fintype.card Q := by
  obtain ⟨k, hk⟩ := exists_elem_lt_twoTower hf (B := 550) fun k =>
    (foCounterSentence_size_le k).trans (by nlinarith [Nat.one_le_pow 2 (k + 1) (Nat.succ_pos k)])
  obtain ⟨Q₀, _, d, hd⟩ :=
    Cslib.Language.IsRegular.iff_dfa.1 (foDefinable_foCounter k).isStarFree.isRegular
  exact ⟨k, isFO_foCounterSentence k, ⟨Q₀, Fintype.ofFinite Q₀, d, hd⟩, fun Q _ na hna =>
    lt_of_lt_of_le hk (foCounterSentence_nfa_card_ge na hna)⟩

/-- **Non-elementary star-free-to-automaton lower bound**: no elementary function of expression AST
size bounds the minimum state count of NFAs (or DFAs) recognizing star-free expressions over
`CounterSym`. -/
theorem not_isElementaryBounded_sfCounter {f : ℕ → ℕ} (hf : IsElementaryBounded f) :
    ∃ k : ℕ,
      (∃ (Q₀ : Type) (_ : Fintype Q₀) (d : Cslib.Automata.DA.FinAcc Q₀ CounterSym),
        Cslib.Automata.Acceptor.language d = (sfCounterExpr k).matches') ∧
      ∀ (Q : Type*) [Fintype Q] (na : Cslib.Automata.NA.FinAcc Q CounterSym),
        Cslib.Automata.Acceptor.language na = (sfCounterExpr k).matches' →
          f (sfCounterExpr k).size < Fintype.card Q := by
  obtain ⟨k, hk⟩ := exists_elem_lt_twoTower hf sfCounterExpr_size_le
  obtain ⟨Q₀, _, d, hd⟩ :=
    Cslib.Language.IsRegular.iff_dfa.1 (sfCounterExpr k).isRegular_matches'
  exact ⟨k, ⟨Q₀, Fintype.ofFinite Q₀, d, hd⟩, fun Q _ na hna =>
    lt_of_lt_of_le hk (sfCounterExpr_nfa_card_ge na hna)⟩

end Cslib.Logic.WordMSO
