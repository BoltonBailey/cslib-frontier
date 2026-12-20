/-
Copyright (c) 2026 Christian Reitwiessner, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Weighted.KleeneSchutzenberger
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.CompletePartialOrder

/-!
# ω-continuous semirings, full Kleene star, and normalized weighted automata at `ε`

Unregistered intermediate step (pending an independent primary-source check against [Kuich1997]
and [Schutzenberger1961] before results-inventory registration) extending `Cslib.Automata.Weighted`
with ω-continuous semirings, full Kleene star semantics (summing all powers including at the empty
word `ε`), rational closure under full star, finite weighted automata with `ε`-transitions
(`EpsRep`), and a normalized `ε`-automaton equivalence at `ε` developed after [Kuich1997] and
[Schutzenberger1961] (not yet a registered headline for those cited results).

## Main definitions

* `Cslib.Automata.Weighted.OmegaContinuousSemiring`: non-negative ordered semiring with ω-chain
  suprema distributing over addition and multiplication (instantiated for `ℕ∞`, `ℝ≥0∞`, and
  `BoolSemiring`).
* `Cslib.Automata.Weighted.ωSum`: countable sum `∑_{n=0}^∞ f n` via ω-supremum of partial sums.
* `Cslib.Automata.Weighted.scalarStar`: full Kleene star `∑_{n=0}^∞ a^n` on an ω-continuous
  semiring.
* `Cslib.Automata.Weighted.Series.fullStar`: full Kleene star `∑_{n=0}^∞ f^n` on formal power
  series.
* `Cslib.Automata.Weighted.Series.IsFullRational`, `RatExpr.fullEval`: rational closure and
  unrestricted rational expression evaluation using full star.
* `Cslib.Automata.Weighted.EpsRep`, `EpsRep.series`, `EpsRep.elimEps`, `EpsRep.IsNormalized`,
  `Rep.normalizeWithNil`: finite weighted automata with `ε`-transitions, matrix-star behavior,
  `ε`-elimination, and normalized `ε`-automaton construction including the empty word `ε`.

## Main results

* `Series.fullStar_eq_kstar`: full star agrees with proper star on proper series.
* `Series.fullStar_eq_mul_kstar`: reduction of full star to proper star via `scalarStar (f [])`.
* `Series.isFullRational_iff_isRational`, `Series.isFullRational_iff_isRecognizable`:
  equivalence of full-star rational closure, proper-star rational closure, and recognizability
  (unregistered step after [Kuich1997], [Schutzenberger1961]).
* `EpsRep.series_eq_elimEps`: `ε`-elimination preserves exact matrix-star behavior at every word.
* `Rep.normalizeWithNil_series`: normalized `ε`-automaton realization including at `ε`.
* `Series.isFullRational_iff_exists_normalized_epsRep`: equivalence between full-star rational
  closure and normalized `ε`-automaton recognizability (unregistered step after [Kuich1997]).

## References

Exact section, theorem, and page locators in the sources below have not yet undergone an
independent primary-source check, so results-inventory registration is deferred:

* [W. Kuich, *Semirings and Formal Power Series: Their Relevance to Formal Languages and Automata
  Theory*][Kuich1997] (locator unverified).
* [M.-P. Schützenberger, *On the definition of a family of automata*][Schutzenberger1961]
  (locator unverified).
-/

public section

namespace Cslib.Automata.Weighted

open Finset Matrix
open scoped ENNReal

section OmegaContinuousSemiring

/-- An ω-continuous semiring (after [Kuich1997]): an ordered semiring with `0 ≤ a` in which every
ω-chain has a supremum `ωSup` and both addition and multiplication are ω-Scott continuous in each
argument. -/
class OmegaContinuousSemiring (F : Type*) extends
    Semiring F, OmegaCompletePartialOrder F, IsOrderedRing F where
  /-- Every element is non-negative. -/
  zero_le : ∀ a : F, 0 ≤ a
  /-- Left addition preserves ω-chain suprema. -/
  add_ωScottContinuous : ∀ a : F, OmegaCompletePartialOrder.ωScottContinuous (a + ·)
  /-- Left multiplication preserves ω-chain suprema. -/
  mul_ωScottContinuous : ∀ a : F, OmegaCompletePartialOrder.ωScottContinuous (a * ·)
  /-- Right multiplication preserves ω-chain suprema. -/
  ωScottContinuous_mul : ∀ a : F, OmegaCompletePartialOrder.ωScottContinuous (· * a)

/-- Right addition preserves ω-chain suprema, derived from `add_ωScottContinuous` via
commutativity of addition. -/
theorem OmegaContinuousSemiring.ωScottContinuous_add {F : Type*} [OmegaContinuousSemiring F]
    (a : F) : OmegaCompletePartialOrder.ωScottContinuous (· + a) := by
  have h : (· + a) = (a + ·) := funext fun x => add_comm x a
  rw [h]
  exact OmegaContinuousSemiring.add_ωScottContinuous a

section OmegaSum

variable {F : Type*} [OmegaContinuousSemiring F]

/-- The monotone ω-chain of finite partial sums `∑ k ∈ Finset.range n, f k`. -/
private def partialSumChain (f : ℕ → F) : OmegaCompletePartialOrder.Chain F where
  toFun n := ∑ k ∈ Finset.range n, f k
  monotone' m n hmn := by
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih =>
      change ∑ j ∈ Finset.range m, f j ≤ ∑ j ∈ Finset.range (k + 1), f j
      rw [Finset.sum_range_succ]
      exact ih.trans (by
        simpa only [add_zero] using add_le_add_right (OmegaContinuousSemiring.zero_le (f k)) _)

/-- Countable infinite sum `∑_{n=0}^∞ f n` defined as the ω-supremum of partial sums. -/
noncomputable def ωSum (f : ℕ → F) : F :=
  OmegaCompletePartialOrder.ωSup (partialSumChain f)

theorem partialSum_le_ωSum (f : ℕ → F) (N : ℕ) :
    ∑ k ∈ Finset.range N, f k ≤ ωSum f :=
  OmegaCompletePartialOrder.le_ωSup (partialSumChain f) N

theorem ωSum_le (f : ℕ → F) {x : F} (hx : ∀ N, ∑ k ∈ Finset.range N, f k ≤ x) :
    ωSum f ≤ x :=
  OmegaCompletePartialOrder.ωSup_le (partialSumChain f) x hx

theorem ωSum_nonneg (f : ℕ → F) : 0 ≤ ωSum f := by
  simpa only [Finset.range_zero, Finset.sum_empty] using partialSum_le_ωSum f 0

theorem ωSum_mono {f g : ℕ → F} (h : ∀ n, f n ≤ g n) : ωSum f ≤ ωSum g :=
  ωSum_le f fun N => (Finset.sum_le_sum fun k _ => h k).trans (partialSum_le_ωSum g N)

theorem ωSum_zero : ωSum (fun _ : ℕ => (0 : F)) = 0 :=
  le_antisymm (ωSum_le _ fun N => by simp only [Finset.sum_const_zero, le_refl]) (ωSum_nonneg _)

theorem ωSum_eq_sum_of_vanish {f : ℕ → F} {N : ℕ} (h : ∀ n, N ≤ n → f n = 0) :
    ωSum f = ∑ k ∈ Finset.range N, f k := by
  have hconst (d : ℕ) : ∑ k ∈ Finset.range (N + d), f k = ∑ k ∈ Finset.range N, f k := by
    induction d with
    | zero => rw [add_zero]
    | succ d ih =>
      rw [← add_assoc, Finset.sum_range_succ, h (N + d) (Nat.le_add_right N d), add_zero, ih]
  refine le_antisymm (ωSum_le f fun M => ?_) (partialSum_le_ωSum f N)
  rcases le_total M N with hle | hle
  · exact (partialSumChain f).monotone hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    exact (hconst d).le

theorem mul_ωSum (a : F) (f : ℕ → F) : a * ωSum f = ωSum (fun n => a * f n) := by
  rw [ωSum, (OmegaContinuousSemiring.mul_ωScottContinuous a).map_ωSup]
  congr 1
  ext n
  exact Finset.mul_sum (Finset.range n) f a

theorem ωSum_mul (f : ℕ → F) (a : F) : ωSum f * a = ωSum (fun n => f n * a) := by
  rw [ωSum, (OmegaContinuousSemiring.ωScottContinuous_mul a).map_ωSup]
  congr 1
  ext n
  exact Finset.sum_mul (Finset.range n) f a

theorem ωSum_succ (f : ℕ → F) : ωSum f = f 0 + ωSum (fun n => f (n + 1)) := by
  refine le_antisymm (ωSum_le f fun N => ?_) ?_
  · cases N with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, ← add_zero (0 : F)]
      exact add_le_add (OmegaContinuousSemiring.zero_le (f 0)) (ωSum_nonneg (fun n => f (n + 1)))
    | succ n =>
      rw [Finset.sum_range_succ', add_comm]
      exact add_le_add_right (partialSum_le_ωSum (fun k => f (k + 1)) n) (f 0)
  · rw [ωSum, (OmegaContinuousSemiring.add_ωScottContinuous (f 0)).map_ωSup]
    refine OmegaCompletePartialOrder.ωSup_le _ _ fun n => ?_
    change f 0 + ∑ k ∈ Finset.range n, f (k + 1) ≤ ωSum f
    rw [add_comm, ← Finset.sum_range_succ']
    exact partialSum_le_ωSum f (n + 1)

theorem ωSum_add (f g : ℕ → F) : ωSum f + ωSum g = ωSum (fun n => f n + g n) := by
  refine le_antisymm ?_ (ωSum_le _ fun N => ?_)
  · rw [ωSum, (OmegaContinuousSemiring.ωScottContinuous_add (ωSum g)).map_ωSup]
    refine OmegaCompletePartialOrder.ωSup_le _ _ fun N => ?_
    change (∑ k ∈ Finset.range N, f k) + ωSum g ≤ ωSum (fun n => f n + g n)
    rw [ωSum, (OmegaContinuousSemiring.add_ωScottContinuous _).map_ωSup]
    refine OmegaCompletePartialOrder.ωSup_le _ _ fun M => ?_
    change (∑ k ∈ Finset.range N, f k) + (∑ k ∈ Finset.range M, g k) ≤ ωSum (fun n => f n + g n)
    have h1 : ∑ k ∈ Finset.range N, f k ≤ ∑ k ∈ Finset.range (max N M), f k :=
      (partialSumChain f).monotone (le_max_left N M)
    have h2 : ∑ k ∈ Finset.range M, g k ≤ ∑ k ∈ Finset.range (max N M), g k :=
      (partialSumChain g).monotone (le_max_right N M)
    calc (∑ k ∈ Finset.range N, f k) + ∑ k ∈ Finset.range M, g k
        ≤ (∑ k ∈ Finset.range (max N M), f k) + ∑ k ∈ Finset.range (max N M), g k :=
          add_le_add h1 h2
      _ = ∑ k ∈ Finset.range (max N M), (f k + g k) := (Finset.sum_add_distrib).symm
      _ ≤ ωSum (fun n => f n + g n) := partialSum_le_ωSum _ (max N M)
  · rw [Finset.sum_add_distrib]
    exact add_le_add (partialSum_le_ωSum f N) (partialSum_le_ωSum g N)

theorem sum_ωSum {ι : Type*} (s : Finset ι) (f : ι → ℕ → F) :
    (∑ i ∈ s, ωSum (f i)) = ωSum (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, ωSum_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ωSum_add]
    simp only [Finset.sum_insert ha]

end OmegaSum

section ScalarStar

variable {F : Type*} [OmegaContinuousSemiring F]

/-- Full Kleene star `∑_{n=0}^∞ a^n` of an element `a` in an ω-continuous semiring. -/
noncomputable def scalarStar (a : F) : F :=
  ωSum (fun n => a ^ n)

theorem scalarStar_eq_ωSum (a : F) : scalarStar a = ωSum (fun n => a ^ n) := by rfl

theorem scalarStar_nonneg (a : F) : 0 ≤ scalarStar a :=
  ωSum_nonneg _

theorem one_add_mul_scalarStar (a : F) : 1 + a * scalarStar a = scalarStar a := by
  conv_rhs => rw [scalarStar, ωSum_succ, pow_zero]
  rw [scalarStar, mul_ωSum]
  congr 1
  exact congrArg ωSum (funext fun n => (pow_succ' a n).symm)

theorem one_add_scalarStar_mul (a : F) : 1 + scalarStar a * a = scalarStar a := by
  conv_rhs => rw [scalarStar, ωSum_succ, pow_zero]
  rw [scalarStar, ωSum_mul]
  congr 1
  exact congrArg ωSum (funext fun n => (pow_succ a n).symm)

theorem scalarStar_mul_le_of_mul_add_le {a b x : F} (h : a * x + b ≤ x) :
    scalarStar a * b ≤ x := by
  have hN (N : ℕ) : (∑ n ∈ Finset.range N, a ^ n) * b ≤ x := by
    induction N with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty, zero_mul] using
        OmegaContinuousSemiring.zero_le x
    | succ N ih =>
      rw [Finset.sum_range_succ', pow_zero, add_mul, one_mul]
      have hpow : (∑ n ∈ Finset.range N, a ^ (n + 1)) * b =
          a * ((∑ n ∈ Finset.range N, a ^ n) * b) := by
        simp_rw [pow_succ', ← Finset.mul_sum, _root_.mul_assoc]
      rw [hpow]
      have hstep : a * ((∑ n ∈ Finset.range N, a ^ n) * b) ≤ a * x :=
        mul_le_mul_of_nonneg_left ih (OmegaContinuousSemiring.zero_le a)
      exact (add_le_add_left hstep b).trans h
  rw [scalarStar, ωSum_mul]
  refine ωSum_le _ fun N => ?_
  rw [← Finset.sum_mul]
  exact hN N

theorem mul_scalarStar_le_of_add_mul_le {a b x : F} (h : x * a + b ≤ x) :
    b * scalarStar a ≤ x := by
  have hN (N : ℕ) : b * (∑ n ∈ Finset.range N, a ^ n) ≤ x := by
    induction N with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty, mul_zero] using
        OmegaContinuousSemiring.zero_le x
    | succ N ih =>
      rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one]
      have hpow : b * (∑ n ∈ Finset.range N, a ^ (n + 1)) =
          (b * ∑ n ∈ Finset.range N, a ^ n) * a := by
        simp_rw [pow_succ, ← Finset.sum_mul, _root_.mul_assoc]
      rw [hpow]
      have hstep : (b * ∑ n ∈ Finset.range N, a ^ n) * a ≤ x * a :=
        mul_le_mul_of_nonneg_right ih (OmegaContinuousSemiring.zero_le a)
      exact (add_le_add_left hstep b).trans h
  rw [scalarStar, mul_ωSum]
  refine ωSum_le _ fun N => ?_
  rw [← Finset.mul_sum]
  exact hN N

theorem scalarStar_zero : scalarStar (0 : F) = 1 := by
  rw [scalarStar, ωSum_eq_sum_of_vanish (N := 1) fun n hn => zero_pow (by omega)]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero]

end ScalarStar

section Instances

/-- Construct an `OmegaContinuousSemiring` on a `CompleteLattice` ordered semiring from `iSup`
distributivity of addition and multiplication. -/
@[expose, instance_reducible] noncomputable def OmegaContinuousSemiring.ofCompleteLattice
    {F : Type*} [Semiring F] [CompleteLattice F] [IsOrderedRing F]
    (zero_le : ∀ a : F, 0 ≤ a)
    (add_iSup : ∀ (a : F) (f : ℕ → F), a + ⨆ n, f n = ⨆ n, a + f n)
    (mul_iSup : ∀ (a : F) (f : ℕ → F), a * ⨆ n, f n = ⨆ n, a * f n)
    (iSup_mul : ∀ (f : ℕ → F) (a : F), (⨆ n, f n) * a = ⨆ n, f n * a) :
    OmegaContinuousSemiring F where
  zero_le := zero_le
  add_ωScottContinuous a := OmegaCompletePartialOrder.ωScottContinuous.of_monotone_map_ωSup
    ⟨fun _ _ h => add_le_add_right h a, fun c => by
      change a + ⨆ n, c n = ⨆ n, a + c n
      exact add_iSup a c⟩
  mul_ωScottContinuous a := OmegaCompletePartialOrder.ωScottContinuous.of_monotone_map_ωSup
    ⟨fun _ _ h => mul_le_mul_of_nonneg_left h (zero_le a), fun c => by
      change a * ⨆ n, c n = ⨆ n, a * c n
      exact mul_iSup a c⟩
  ωScottContinuous_mul a := OmegaCompletePartialOrder.ωScottContinuous.of_monotone_map_ωSup
    ⟨fun _ _ h => mul_le_mul_of_nonneg_right h (zero_le a), fun c => by
      change (⨆ n, c n) * a = ⨆ n, c n * a
      exact iSup_mul c a⟩

noncomputable instance : OmegaContinuousSemiring ℕ∞ :=
  OmegaContinuousSemiring.ofCompleteLattice
    (fun _ => bot_le) (fun _ f => ENat.add_iSup f) ENat.mul_iSup ENat.iSup_mul

noncomputable instance : OmegaContinuousSemiring ℝ≥0∞ :=
  OmegaContinuousSemiring.ofCompleteLattice
    (fun _ => bot_le) (fun _ f => ENNReal.add_iSup f) ENNReal.mul_iSup ENNReal.iSup_mul

instance : IsOrderedRing BoolSemiring where
  zero_le_one := bot_le
  mul_le_mul_of_nonneg_left := fun {a} _ {b c} h => by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;>
      first | exact bot_le | exact le_rfl |
        exact absurd (le_bot_iff.1 h).symm BoolSemiring.zero_ne_one
  mul_le_mul_of_nonneg_right := fun {a} _ {b c} h => by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;>
      first | exact bot_le | exact le_rfl |
        exact absurd (le_bot_iff.1 h).symm BoolSemiring.zero_ne_one

noncomputable instance : OmegaCompletePartialOrder BoolSemiring where
  ωSup c := open scoped Classical in if ∃ n, c n = 1 then 1 else 0
  le_ωSup c i := by
    classical
    rcases BoolSemiring.eq_zero_or_eq_one (c i) with h | h
    · rw [h]
      exact bot_le
    · rw [h]
      have hex : ∃ n, c n = 1 := ⟨i, h⟩
      simp only [hex, ↓reduceIte, le_refl]
  ωSup_le c x hx := by
    classical
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      exact hi ▸ hx i
    · exact bot_le

private theorem boolSemiring_add_ωScottContinuous (a : BoolSemiring) :
    OmegaCompletePartialOrder.ωScottContinuous (a + ·) :=
  OmegaCompletePartialOrder.ωScottContinuous.of_monotone_map_ωSup
    ⟨fun _ _ h => add_le_add_right h a, fun c => by
      classical
      change a + (if ∃ n, c n = 1 then 1 else 0) = if ∃ n, a + c n = 1 then 1 else 0
      rcases BoolSemiring.eq_zero_or_eq_one a with rfl | rfl
      · simp only [zero_add]
      · have h1 : ∀ x : BoolSemiring, (1 : BoolSemiring) + x = 1 := fun x => by
          rcases x with ⟨_ | _⟩ <;> rfl
        have hex : ∃ n, (1 : BoolSemiring) + c n = 1 := ⟨0, h1 (c 0)⟩
        exact (h1 _).trans (ite_eq_left hex).symm⟩

private theorem boolSemiring_mul_ωScottContinuous (a : BoolSemiring) :
    OmegaCompletePartialOrder.ωScottContinuous (a * ·) :=
  OmegaCompletePartialOrder.ωScottContinuous.of_monotone_map_ωSup
    ⟨fun _ _ h => mul_le_mul_of_nonneg_left h bot_le, fun c => by
      classical
      change a * (if ∃ n, c n = 1 then 1 else 0) = if ∃ n, a * c n = 1 then 1 else 0
      rcases BoolSemiring.eq_zero_or_eq_one a with rfl | rfl
      · simp only [zero_mul, BoolSemiring.zero_ne_one, exists_false, ↓reduceIte]
      · simp only [one_mul]⟩

private theorem boolSemiring_ωScottContinuous_mul (a : BoolSemiring) :
    OmegaCompletePartialOrder.ωScottContinuous (· * a) := by
  have h : (· * a) = (a * ·) := funext fun x => mul_comm x a
  rw [h]
  exact boolSemiring_mul_ωScottContinuous a

noncomputable instance : OmegaContinuousSemiring BoolSemiring where
  zero_le _ := bot_le
  add_ωScottContinuous := by exact boolSemiring_add_ωScottContinuous
  mul_ωScottContinuous := by exact boolSemiring_mul_ωScottContinuous
  ωScottContinuous_mul := by exact boolSemiring_ωScottContinuous_mul

theorem scalarStar_enat_one : scalarStar (1 : ℕ∞) = ⊤ := by
  refine top_le_iff.mp (ENat.iSup_natCast ▸ iSup_le fun n => ?_)
  have hsum (k : ℕ) : (k : ℕ∞) = ∑ j ∈ Finset.range k, (1 : ℕ∞) ^ j := by
    induction k with
    | zero => simp only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty]
    | succ k ih => rw [Nat.cast_succ, Finset.sum_range_succ, one_pow, ih]
  exact hsum n ▸ partialSum_le_ωSum _ n

end Instances

end OmegaContinuousSemiring

section FullStarSeries

theorem Series.pow_nil {F : Type*} [Semiring F] {Ω : Type*} (f : Series F Ω) (n : ℕ) :
    Series.pow f n [] = f [] ^ n := by
  induction n with
  | zero => simp only [Series.pow, Series.one, ↓reduceIte, pow_zero]
  | succ n ih =>
    rw [Series.pow, Series.mul_nil, ih, pow_succ]

variable {F : Type*} [OmegaContinuousSemiring F] {Ω : Type*}

/-- Full Kleene star `∑_{n=0}^∞ f^n` of a formal power series over an ω-continuous semiring,
summing all Cauchy powers (including powers of `f []` at the empty word `ε`). -/
noncomputable def Series.fullStar (f : Series F Ω) : Series F Ω :=
  fun w => ωSum (fun n => Series.pow f n w)

theorem Series.fullStar_apply (f : Series F Ω) (w : List Ω) :
    Series.fullStar f w = ωSum (fun n => Series.pow f n w) := by rfl

theorem Series.fullStar_nil (f : Series F Ω) : Series.fullStar f [] = scalarStar (f []) := by
  simp only [Series.fullStar, Series.pow_nil, scalarStar]

private theorem series_mul_le_left (f : Series F Ω) {g₁ g₂ : Series F Ω}
    (h : ∀ w, g₁ w ≤ g₂ w) (w : List Ω) : Series.mul f g₁ w ≤ Series.mul f g₂ w := by
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_left (h _) (OmegaContinuousSemiring.zero_le _)

private theorem series_mul_le_right {f₁ f₂ : Series F Ω} (g : Series F Ω)
    (h : ∀ w, f₁ w ≤ f₂ w) (w : List Ω) : Series.mul f₁ g w ≤ Series.mul f₂ g w := by
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right (h _) (OmegaContinuousSemiring.zero_le _)

theorem Series.fullStar_eq_one_add_mul (f : Series F Ω) :
    Series.fullStar f = Series.one + Series.mul f (Series.fullStar f) := by
  funext w
  rw [Series.fullStar, ωSum_succ, Pi.add_apply]
  refine congrArg₂ (· + ·) rfl ?_
  calc ωSum (fun n => Series.pow f (n + 1) w)
      = ωSum (fun n => Series.mul f (Series.pow f n) w) :=
        congrArg ωSum (funext fun n => congrFun (Series.pow_succ_left f n) w)
    _ = ωSum (fun n => ∑ k ∈ range (w.length + 1),
          f (w.take k) * Series.pow f n (w.drop k)) := rfl
    _ = ∑ k ∈ range (w.length + 1),
          ωSum (fun n => f (w.take k) * Series.pow f n (w.drop k)) := (sum_ωSum _ _).symm
    _ = ∑ k ∈ range (w.length + 1),
          f (w.take k) * ωSum (fun n => Series.pow f n (w.drop k)) := by
        refine Finset.sum_congr rfl fun k _ => (mul_ωSum _ _).symm

theorem Series.fullStar_eq_one_add_mul_right (f : Series F Ω) :
    Series.fullStar f = Series.one + Series.mul (Series.fullStar f) f := by
  funext w
  rw [Series.fullStar, ωSum_succ, Pi.add_apply]
  refine congrArg₂ (· + ·) rfl ?_
  calc ωSum (fun n => Series.pow f (n + 1) w)
      = ωSum (fun n => ∑ k ∈ range (w.length + 1),
          Series.pow f n (w.take k) * f (w.drop k)) := rfl
    _ = ∑ k ∈ range (w.length + 1),
          ωSum (fun n => Series.pow f n (w.take k) * f (w.drop k)) := (sum_ωSum _ _).symm
    _ = ∑ k ∈ range (w.length + 1),
          ωSum (fun n => Series.pow f n (w.take k)) * f (w.drop k) := by
        refine Finset.sum_congr rfl fun k _ => (ωSum_mul _ _).symm

private theorem sum_range_pow_succ_left (f : Series F Ω) (N : ℕ) :
    ∑ n ∈ range (N + 1), Series.pow f n =
      Series.one + Series.mul f (∑ n ∈ range N, Series.pow f n) := by
  rw [Finset.sum_range_succ', add_comm, Series.mul_sum]
  simp_rw [Series.pow_succ_left]
  rfl

private theorem sum_range_pow_succ_right (f : Series F Ω) (N : ℕ) :
    ∑ n ∈ range (N + 1), Series.pow f n =
      Series.one + Series.mul (∑ n ∈ range N, Series.pow f n) f := by
  rw [Finset.sum_range_succ', add_comm, Series.sum_mul]
  rfl

private theorem fullStar_op_le
    (op : Series F Ω → Series F Ω → Series F Ω)
    (hop_zero : ∀ g, op 0 g = 0)
    (hop_mono : ∀ f {g₁ g₂}, (∀ u, g₁ u ≤ g₂ u) → ∀ u, op f g₁ u ≤ op f g₂ u)
    (hop_step : ∀ f N g, op (∑ n ∈ range (N + 1), Series.pow f n) g =
      op f (op (∑ n ∈ range N, Series.pow f n) g) + g)
    (hop_sum : ∀ N f g w,
      (∑ n ∈ range N, op (Series.pow f n) g w) = op (∑ n ∈ range N, Series.pow f n) g w)
    {f g h : Series F Ω}
    (hop_ω : ∀ w, op (Series.fullStar f) g w = ωSum (fun n => op (Series.pow f n) g w))
    (hle : ∀ w, (op f h + g) w ≤ h w) (w : List Ω) :
    op (Series.fullStar f) g w ≤ h w := by
  have hN (N : ℕ) (u : List Ω) : op (∑ n ∈ range N, Series.pow f n) g u ≤ h u := by
    induction N generalizing u with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty, hop_zero]
      exact OmegaContinuousSemiring.zero_le (h u)
    | succ N ih =>
      rw [hop_step, Pi.add_apply]
      exact (add_le_add_left (hop_mono f ih u) (g u)).trans (hle u)
  rw [hop_ω]
  exact ωSum_le _ fun N => (hop_sum N f g w).symm ▸ hN N w

theorem Series.fullStar_mul_le {f g h : Series F Ω}
    (hle : ∀ w, (Series.mul f h + g) w ≤ h w) (w : List Ω) :
    Series.mul (Series.fullStar f) g w ≤ h w := by
  exact fullStar_op_le Series.mul Series.zero_mul (fun a {_ _} => series_mul_le_left a)
    (fun f' N g' => by
      rw [sum_range_pow_succ_left, Series.add_mul, Series.one_mul, Series.mul_assoc, add_comm])
    (fun N f' g' u =>
      (Finset.sum_apply u (range N) (fun n => Series.mul (Series.pow f' n) g')).symm.trans
        (congrFun (Series.sum_mul (range N) (Series.pow f') g').symm u))
    (fun u => (Finset.sum_congr rfl fun k _ =>
        ωSum_mul (fun n => Series.pow f n (u.take k)) (g (u.drop k))).trans
      (sum_ωSum (range (u.length + 1)) fun k n => Series.pow f n (u.take k) * g (u.drop k)))
    hle w

theorem Series.mul_fullStar_le {f g h : Series F Ω}
    (hle : ∀ w, (Series.mul h f + g) w ≤ h w) (w : List Ω) :
    Series.mul g (Series.fullStar f) w ≤ h w := by
  exact fullStar_op_le (fun a b => Series.mul b a) Series.mul_zero
    (fun a {_ _} => series_mul_le_right a)
    (fun f' N g' => by
      rw [sum_range_pow_succ_right, Series.mul_add, Series.mul_one, ← Series.mul_assoc, add_comm])
    (fun N f' g' u =>
      (Finset.sum_apply u (range N) (fun n => Series.mul g' (Series.pow f' n))).symm.trans
        (congrFun (Series.mul_sum g' (range N) (Series.pow f')).symm u))
    (fun u => (Finset.sum_congr rfl fun k _ =>
        mul_ωSum (g (u.take k)) (fun n => Series.pow f n (u.drop k))).trans
      (sum_ωSum (range (u.length + 1)) fun k n => g (u.take k) * Series.pow f n (u.drop k)))
    hle w

/-- On proper (quasiregular) series, `Series.fullStar` coincides with proper star `Series.kstar`. -/
theorem Series.fullStar_eq_kstar {f : Series F Ω} (hf : Series.IsProper f) :
    Series.fullStar f = Series.kstar f := by
  funext w
  rw [Series.fullStar,
    ωSum_eq_sum_of_vanish (N := w.length + 1)
      fun n hn => Series.pow_eq_zero_of_length_lt hf (by omega),
    ← Series.kstar_eq_sum_pow hf w le_rfl]

theorem Series.fullStar_smul_one (c : F) :
    Series.fullStar (c • Series.one : Series F Ω) = scalarStar c • Series.one := by
  have hpow (n : ℕ) : Series.pow (c • Series.one : Series F Ω) n = (c ^ n) • Series.one := by
    induction n with
    | zero => simp only [Series.pow, pow_zero, one_smul]
    | succ n ih =>
      rw [Series.pow, ih, Series.smul_mul, Series.one_mul, smul_smul, pow_succ]
  funext w
  rw [Series.fullStar, Pi.smul_apply, smul_eq_mul]
  cases w with
  | nil =>
    simp only [hpow, Pi.smul_apply, Series.one, ↓reduceIte, smul_eq_mul, _root_.mul_one]
    rfl
  | cons a w =>
    simp only [hpow, Pi.smul_apply, Series.one, List.cons_ne_nil, ↓reduceIte, smul_eq_mul,
      MulZeroClass.mul_zero, ωSum_zero]

/-- Conway's sum-star identity for formal power series over an ω-continuous semiring:
`(f + g)* = f* · (g · f*)*`. -/
theorem Series.fullStar_add (f g : Series F Ω) :
    Series.fullStar (f + g) =
      Series.mul (Series.fullStar f) (Series.fullStar (Series.mul g (Series.fullStar f))) := by
  let L := Series.fullStar (f + g)
  let R := Series.mul (Series.fullStar f) (Series.fullStar (Series.mul g (Series.fullStar f)))
  funext w
  refine le_antisymm ?_ ?_
  · have hfix : ∀ u, (Series.mul (f + g) R + Series.one : Series F Ω) u ≤ R u := fun u => by
      have hEq : R = Series.mul (f + g) R + Series.one :=
        calc R = Series.mul (Series.one + Series.mul f (Series.fullStar f))
              (Series.fullStar (Series.mul g (Series.fullStar f))) := by
              dsimp only [R]
              rw [← Series.fullStar_eq_one_add_mul f]
          _ = Series.fullStar (Series.mul g (Series.fullStar f)) + Series.mul f R := by
              rw [Series.add_mul, Series.one_mul, Series.mul_assoc]
          _ = (Series.one + Series.mul (Series.mul g (Series.fullStar f))
                (Series.fullStar (Series.mul g (Series.fullStar f)))) + Series.mul f R := by
              rw [← Series.fullStar_eq_one_add_mul (Series.mul g (Series.fullStar f))]
          _ = (Series.one + Series.mul g R) + Series.mul f R := by rw [Series.mul_assoc g]
          _ = Series.mul (f + g) R + Series.one := by
              rw [add_assoc, add_comm Series.one, ← Series.add_mul g f R, add_comm g f]
      exact (congrFun hEq u).ge
    simpa only [Series.mul_one] using Series.fullStar_mul_le hfix w
  · have hL : ∀ u, (Series.mul L f + (Series.mul L g + Series.one) : Series F Ω) u ≤ L u :=
        fun u => by
      have heq : Series.mul L f + (Series.mul L g + Series.one) = L := by
        rw [← add_assoc, ← Series.mul_add, add_comm (Series.mul L (f + g)),
          ← Series.fullStar_eq_one_add_mul_right (f + g)]
      exact (congrFun heq u).le
    have h1 : ∀ u, Series.mul (Series.mul L g + Series.one) (Series.fullStar f) u ≤ L u :=
      Series.mul_fullStar_le hL
    have h2 : ∀ u, (Series.mul L (Series.mul g (Series.fullStar f)) + Series.fullStar f :
        Series F Ω) u ≤ L u := fun u => by
      simpa only [Series.add_mul, Series.one_mul, Series.mul_assoc] using h1 u
    exact Series.mul_fullStar_le h2 w

/-- Exact reduction of `Series.fullStar` to proper star `Series.kstar` and `scalarStar (f [])`.
-/
theorem Series.fullStar_eq_mul_kstar (f : Series F Ω) :
    Series.fullStar f =
      Series.mul (scalarStar (f []) • Series.one)
        (Series.kstar (Series.mul (Series.ne f) (scalarStar (f []) • Series.one))) := by
  have hsplit : f = f [] • Series.one + Series.ne f := by
    funext w
    cases w with
    | nil =>
      change f [] = f [] * Series.one [] + Series.ne f []
      rw [Series.one, Series.ne]
      simp only [↓reduceIte, _root_.mul_one, add_zero]
    | cons a w =>
      change f (a :: w) = f [] * Series.one (a :: w) + Series.ne f (a :: w)
      rw [Series.one, Series.ne]
      simp only [List.cons_ne_nil, ↓reduceIte, MulZeroClass.mul_zero, zero_add]
  conv_lhs => rw [hsplit, Series.fullStar_add]
  rw [Series.fullStar_smul_one,
    Series.fullStar_eq_kstar (Series.isProper_mul_left (Series.isProper_ne f) _)]

theorem Series.fullStar_boolSemiring (f : Series BoolSemiring Ω) :
    Series.fullStar f = Series.kstar f := by
  have hle1 (x : BoolSemiring) : x ≤ 1 := by
    rcases BoolSemiring.eq_zero_or_eq_one x with hx | hx
    · rw [hx]
      exact bot_le
    · rw [hx]
  have hsplit : scalarStar (f []) = 1 := by
    rcases BoolSemiring.eq_zero_or_eq_one (f []) with h | h
    · rw [h, scalarStar_zero]
    · rw [h, scalarStar]
      refine le_antisymm (ωSum_le _ fun N => hle1 _) ?_
      have h1 : (1 : BoolSemiring) = ∑ k ∈ Finset.range 1, (1 : BoolSemiring) ^ k := by
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero]
      exact h1 ▸ partialSum_le_ωSum _ 1
  rw [Series.fullStar_eq_mul_kstar, hsplit, one_smul, Series.one_mul, Series.mul_one,
    Series.kstar_ne]

end FullStarSeries

section FullRationalClosure

variable {F : Type*} [OmegaContinuousSemiring F] {Ω : Type*}

/-- Rational closure of scalars and letters under addition, Cauchy product, and unrestricted
full Kleene star over an ω-continuous semiring (after [Kuich1997]). -/
inductive Series.IsFullRational [DecidableEq Ω] : Series F Ω → Prop
  /-- A scalar multiple of the unit series `1`. -/
  | const (c : F) : Series.IsFullRational (c • Series.one)
  /-- The indicator series of a single letter. -/
  | letter (a : Ω) : Series.IsFullRational (Series.letter a)
  /-- Closure under addition. -/
  | add {f g : Series F Ω} :
      Series.IsFullRational f → Series.IsFullRational g → Series.IsFullRational (f + g)
  /-- Closure under Cauchy product. -/
  | mul {f g : Series F Ω} :
      Series.IsFullRational f → Series.IsFullRational g → Series.IsFullRational (Series.mul f g)
  /-- Closure under unrestricted full Kleene star. -/
  | fullStar {f : Series F Ω} :
      Series.IsFullRational f → Series.IsFullRational (Series.fullStar f)

/-- Evaluate an arbitrary (not necessarily proper-starred) `RatExpr` over an ω-continuous
semiring using `Series.fullStar`. -/
@[expose] noncomputable def RatExpr.fullEval [DecidableEq Ω] : RatExpr F Ω → Series F Ω
  | .zero => 0
  | .const c => c • Series.one
  | .letter a => Series.letter a
  | .add e₁ e₂ => e₁.fullEval + e₂.fullEval
  | .mul e₁ e₂ => Series.mul e₁.fullEval e₂.fullEval
  | .star e => Series.fullStar e.fullEval

theorem RatExpr.fullEval_eq_eval [DecidableEq Ω] {e : RatExpr F Ω} (hwf : e.IsWellFormed) :
    e.fullEval = e.eval := by
  induction e with
  | zero | const _ | letter _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp only [fullEval, eval, ih₁ hwf.1, ih₂ hwf.2]
  | mul e₁ e₂ ih₁ ih₂ => simp only [fullEval, eval, ih₁ hwf.1, ih₂ hwf.2]
  | star e ih =>
    rw [fullEval, eval, ih hwf.1, Series.fullStar_eq_kstar hwf.2]

theorem Series.isFullRational_iff_exists_ratExpr [DecidableEq Ω] {f : Series F Ω} :
    Series.IsFullRational f ↔ ∃ e : RatExpr F Ω, e.fullEval = f := by
  constructor
  · intro h
    induction h with
    | const c => exact ⟨.const c, rfl⟩
    | letter a => exact ⟨.letter a, rfl⟩
    | add _ _ ih₁ ih₂ =>
      obtain ⟨e₁, rfl⟩ := ih₁
      obtain ⟨e₂, rfl⟩ := ih₂
      exact ⟨.add e₁ e₂, rfl⟩
    | mul _ _ ih₁ ih₂ =>
      obtain ⟨e₁, rfl⟩ := ih₁
      obtain ⟨e₂, rfl⟩ := ih₂
      exact ⟨.mul e₁ e₂, rfl⟩
    | fullStar _ ih =>
      obtain ⟨e, rfl⟩ := ih
      exact ⟨.star e, rfl⟩
  · rintro ⟨e, rfl⟩
    induction e with
    | zero => simpa only [RatExpr.fullEval, zero_smul] using Series.IsFullRational.const (0 : F)
    | const c => exact Series.IsFullRational.const c
    | letter a => exact Series.IsFullRational.letter a
    | add e₁ e₂ ih₁ ih₂ => exact ih₁.add ih₂
    | mul e₁ e₂ ih₁ ih₂ => exact ih₁.mul ih₂
    | star e ih => exact ih.fullStar

/-- Over any ω-continuous semiring and any alphabet, full-star rational closure coincides with
proper-star rational closure (`Series.IsRational`). -/
theorem Series.isFullRational_iff_isRational [DecidableEq Ω] {f : Series F Ω} :
    Series.IsFullRational f ↔ Series.IsRational f := by
  constructor
  · intro h
    induction h with
    | const c => exact Series.IsRational.const c
    | letter a => exact Series.IsRational.letter a
    | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
    | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
    | fullStar _ ih =>
      obtain ⟨e, hwf, rfl⟩ := Series.isRational_iff_exists_ratExpr.1 ih
      have hne : Series.IsRational (Series.ne e.eval) :=
        Series.isRational_iff_exists_ratExpr.2
          ⟨e.properPart, hwf.properPart, e.eval_properPart⟩
      rw [Series.fullStar_eq_mul_kstar]
      exact (Series.IsRational.const _).mul
        ((hne.mul (Series.IsRational.const _)).kstar
          (Series.isProper_mul_left (Series.isProper_ne _) _))
  · intro h
    induction h with
    | const c => exact Series.IsFullRational.const c
    | letter a => exact Series.IsFullRational.letter a
    | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
    | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
    | kstar _ hp ih =>
      rw [← Series.fullStar_eq_kstar hp]
      exact ih.fullStar

/-- Unregistered step after [Kuich1997] and [Schutzenberger1961] (not yet source-checked for the
results inventory): full-star rational closure coincides with recognizability over an ω-continuous
semiring and finite alphabet. -/
theorem Series.isFullRational_iff_isRecognizable [Finite Ω] [DecidableEq Ω] {f : Series F Ω} :
    Series.IsFullRational f ↔ Series.IsRecognizable f :=
  Series.isFullRational_iff_isRational.trans Series.isRational_iff_isRecognizable

end FullRationalClosure

section EpsAutomata

variable {F : Type*} [OmegaContinuousSemiring F] {Ω : Type*}

/-- Full Kleene star `∑_{n=0}^∞ M^n` of a finite square matrix over an ω-continuous semiring. -/
noncomputable def matrixFullStar {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q F) : Matrix Q Q F :=
  Matrix.of fun p q => ωSum (fun n => (M ^ n) p q)

theorem matrixFullStar_apply {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q F) (p q : Q) :
    matrixFullStar M p q = ωSum (fun n => (M ^ n) p q) := by rfl

theorem one_add_mul_matrixFullStar {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q F) : 1 + M * matrixFullStar M = matrixFullStar M := by
  ext p q
  rw [Matrix.add_apply, Matrix.mul_apply, matrixFullStar, Matrix.of_apply, ωSum_succ, pow_zero]
  refine congrArg₂ (· + ·) rfl ?_
  calc ∑ k : Q, M p k * ωSum (fun n => (M ^ n) k q)
      = ∑ k : Q, ωSum (fun n => M p k * (M ^ n) k q) := by
        refine Finset.sum_congr rfl fun k _ => mul_ωSum _ _
    _ = ωSum (fun n => ∑ k : Q, M p k * (M ^ n) k q) := sum_ωSum _ _
    _ = ωSum (fun n => (M ^ (n + 1)) p q) := by
        refine congrArg ωSum (funext fun n => ?_)
        rw [pow_succ', Matrix.mul_apply]

theorem matrixFullStar_mulVec_le {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Matrix Q Q F} {b x : Q → F} (hle : ∀ p, (M *ᵥ x) p + b p ≤ x p) (p : Q) :
    (matrixFullStar M *ᵥ b) p ≤ x p := by
  have hN (N : ℕ) (q : Q) :
      (∑ k : Q, (∑ n ∈ Finset.range N, (M ^ n) q k) * b k) ≤ x q := by
    induction N generalizing q with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_mul, Finset.sum_const_zero]
      exact OmegaContinuousSemiring.zero_le (x q)
    | succ N ih =>
      have hsplit (k : Q) :
          (∑ n ∈ Finset.range (N + 1), (M ^ n) q k) * b k =
            (1 : Matrix Q Q F) q k * b k +
              ∑ m : Q, M q m * ((∑ n ∈ Finset.range N, (M ^ n) m k) * b k) := by
        rw [Finset.sum_range_succ', pow_zero, add_mul, add_comm]
        refine congrArg₂ (· + ·) rfl ?_
        have hmul : ∑ n ∈ Finset.range N, (M ^ (n + 1)) q k =
            ∑ m : Q, M q m * ∑ n ∈ Finset.range N, (M ^ n) m k := by
          simp_rw [pow_succ', Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_comm
        rw [hmul, Finset.sum_mul]
        simp_rw [_root_.mul_assoc]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ k : Q, (1 : Matrix Q Q F) q k * b k) = b q := by
        simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      have h2 : (∑ k : Q, ∑ m : Q, M q m * ((∑ n ∈ Finset.range N, (M ^ n) m k) * b k)) =
          ∑ m : Q, M q m * ∑ k : Q, (∑ n ∈ Finset.range N, (M ^ n) m k) * b k := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => (Finset.mul_sum _ _ _).symm
      rw [h1, h2, add_comm]
      have hmono : (∑ m : Q, M q m * ∑ k : Q, (∑ n ∈ Finset.range N, (M ^ n) m k) * b k) ≤
          (M *ᵥ x) q := by
        refine Finset.sum_le_sum fun m _ => ?_
        exact mul_le_mul_of_nonneg_left (ih m) (OmegaContinuousSemiring.zero_le _)
      exact (add_le_add_left hmono (b q)).trans (hle q)
  calc (matrixFullStar M *ᵥ b) p
      = ∑ k : Q, ωSum (fun n => (M ^ n) p k) * b k := rfl
    _ = ∑ k : Q, ωSum (fun n => (M ^ n) p k * b k) :=
        Finset.sum_congr rfl fun k _ => ωSum_mul _ _
    _ = ωSum (fun n => ∑ k : Q, (M ^ n) p k * b k) := sum_ωSum _ _
    _ ≤ x p := ωSum_le _ fun N => by
        have heq : (∑ n ∈ Finset.range N, ∑ k : Q, (M ^ n) p k * b k) =
            ∑ k : Q, (∑ n ∈ Finset.range N, (M ^ n) p k) * b k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
        rw [heq]
        exact hN N p

theorem matrixFullStar_zero {Q : Type*} [Fintype Q] [DecidableEq Q] :
    matrixFullStar (0 : Matrix Q Q F) = 1 := by
  ext p q
  rw [matrixFullStar, Matrix.of_apply,
    ωSum_eq_sum_of_vanish (N := 1) fun n hn => by rw [zero_pow (by omega), Matrix.zero_apply]]
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero]

theorem matrixFullStar_eq_one_add_of_sq_eq_zero {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : Matrix Q Q F} (hsq : M ^ 2 = 0) : matrixFullStar M = 1 + M := by
  ext p q
  rw [matrixFullStar, Matrix.of_apply,
    ωSum_eq_sum_of_vanish (N := 2) fun n hn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [pow_add, hsq, MulZeroClass.zero_mul, Matrix.zero_apply]]
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, Matrix.add_apply]

/-- A finite weighted automaton with `ε`-transitions (`muNil`) and letter transitions (`mu`)
over state space `Q` (after Kuich's finite `A`-automaton `𝔄 = (Q, M, S, P)` in [Kuich1997]). -/
structure EpsRep (F Ω Q : Type*) where
  /-- Initial state weights `S`. -/
  lam : Q → F
  /-- Empty-word (`ε`) transition weights `M_ε`. -/
  muNil : Matrix Q Q F
  /-- Single-letter transition weights `M_a`. -/
  mu : Ω → Matrix Q Q F
  /-- Final state weights `P`. -/
  gam : Q → F

namespace EpsRep

/-- Embed an `ε`-free linear representation `Rep` as an `EpsRep` with zero `ε`-transitions. -/
@[expose] def ofRep {F Ω Q : Type*} [Semiring F] (r : Rep F Ω Q) : EpsRep F Ω Q where
  lam := r.lam
  muNil := 0
  mu := r.mu
  gam := r.gam

/-- Transition matrix of formal power series `M ∈ (Series F Ω)^{Q × Q}` associated to `r`. -/
private def transMatrix {F Ω Q : Type*} [Semiring F] (r : EpsRep F Ω Q) :
    Matrix Q Q (Series F Ω) :=
  Matrix.of fun p q w =>
    match w with
    | [] => r.muNil p q
    | [a] => r.mu a p q
    | _ :: _ :: _ => 0

/-- Cauchy matrix powers `M^n` of a matrix of formal power series. -/
private def matrixSeriesPow {F Ω Q : Type*} [Semiring F] [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q (Series F Ω)) : ℕ → Matrix Q Q (Series F Ω)
  | 0 => Matrix.of fun p q => if p = q then Series.one else 0
  | n + 1 => Matrix.of fun p q => ∑ k : Q, Series.mul (M p k) (matrixSeriesPow M n k q)

/-- Full Kleene star `M* = ∑_{n=0}^∞ M^n` of a matrix of formal power series. -/
noncomputable def matrixSeriesStar {F Ω Q : Type*} [OmegaContinuousSemiring F]
    [Fintype Q] [DecidableEq Q] (M : Matrix Q Q (Series F Ω)) : Matrix Q Q (Series F Ω) :=
  Matrix.of fun p q w => ωSum (fun n => matrixSeriesPow M n p q w)

/-- Behavior `‖r‖ = S · M* · P` of a finite weighted automaton with `ε`-transitions
(after [Kuich1997]). -/
noncomputable def series {F Ω Q : Type*} [OmegaContinuousSemiring F] [Fintype Q]
    [DecidableEq Q] (r : EpsRep F Ω Q) : Series F Ω :=
  fun w => ∑ p : Q, ∑ q : Q, r.lam p * matrixSeriesStar r.transMatrix p q w * r.gam q

/-- Eliminate `ε`-transitions from `r` using the full Kleene star `matrixFullStar r.muNil`. -/
noncomputable def elimEps {F Ω Q : Type*} [OmegaContinuousSemiring F] [Fintype Q]
    [DecidableEq Q] (r : EpsRep F Ω Q) : Rep F Ω Q where
  lam := r.lam ᵥ* matrixFullStar r.muNil
  mu a := r.mu a * matrixFullStar r.muNil
  gam := r.gam

@[simp] theorem elimEps_lam {Q : Type*} [Fintype Q] [DecidableEq Q] (r : EpsRep F Ω Q) :
    r.elimEps.lam = r.lam ᵥ* matrixFullStar r.muNil := by rfl

@[simp] theorem elimEps_mu {Q : Type*} [Fintype Q] [DecidableEq Q] (r : EpsRep F Ω Q)
    (a : Ω) : r.elimEps.mu a = r.mu a * matrixFullStar r.muNil := by rfl

@[simp] theorem elimEps_gam {Q : Type*} [Fintype Q] [DecidableEq Q] (r : EpsRep F Ω Q) :
    r.elimEps.gam = r.gam := by rfl

/-- Left recursion `M* = 1 + M · M*` for the full Kleene star of a matrix of formal power series.
-/
theorem matrixSeriesStar_eq_one_add_mul {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : Matrix Q Q (Series F Ω)) (p q : Q) (w : List Ω) :
    matrixSeriesStar M p q w =
      (if p = q then Series.one w else 0) +
        ∑ k : Q, Series.mul (M p k) (matrixSeriesStar M k q) w := by
  rw [matrixSeriesStar, Matrix.of_apply, ωSum_succ]
  refine congrArg₂ (· + ·)
    (by simp only [matrixSeriesPow, Matrix.of_apply]; split_ifs <;> rfl) ?_
  calc ωSum (fun n => matrixSeriesPow M (n + 1) p q w)
      = ωSum (fun n => ∑ k : Q, Series.mul (M p k) (matrixSeriesPow M n k q) w) := by
        simp only [matrixSeriesPow, Matrix.of_apply, Finset.sum_apply]
    _ = ∑ k : Q, ωSum (fun n => Series.mul (M p k) (matrixSeriesPow M n k q) w) :=
        (sum_ωSum Finset.univ fun k n => Series.mul (M p k) (matrixSeriesPow M n k q) w).symm
    _ = ∑ k : Q, ∑ j ∈ range (w.length + 1),
          ωSum (fun n => M p k (w.take j) * matrixSeriesPow M n k q (w.drop j)) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Series.mul]
        exact (sum_ωSum (range (w.length + 1))
          fun j n => M p k (w.take j) * matrixSeriesPow M n k q (w.drop j)).symm
    _ = ∑ k : Q, Series.mul (M p k) (matrixSeriesStar M k q) w := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Series.mul, matrixSeriesStar, Matrix.of_apply]
        exact Finset.sum_congr rfl fun j _ => (mul_ωSum _ _).symm

/-- Least fixed-point bound for `matrixSeriesStar`: any `X` satisfying `M · X + 1 ≤ X`
entrywise bounds `M* ≤ X`. -/
theorem matrixSeriesStar_le_of_mul_add_le {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M X : Matrix Q Q (Series F Ω)}
    (hle : ∀ p q w, (∑ k : Q, Series.mul (M p k) (X k q) w) +
      (if p = q then Series.one w else 0) ≤ X p q w)
    (p q : Q) (w : List Ω) :
    matrixSeriesStar M p q w ≤ X p q w := by
  have hN (N : ℕ) (p : Q) (u : List Ω) :
      (∑ n ∈ Finset.range N, matrixSeriesPow M n p q u) ≤ X p q u := by
    induction N generalizing p u with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty] using
        OmegaContinuousSemiring.zero_le (X p q u)
    | succ N ih =>
      rw [Finset.sum_range_succ']
      have htail : (∑ n ∈ Finset.range N, matrixSeriesPow M (n + 1) p q u) =
          ∑ k : Q, Series.mul (M p k) (fun v => ∑ n ∈ Finset.range N, matrixSeriesPow M n k q v)
            u := by
        simp only [matrixSeriesPow, Matrix.of_apply, Finset.sum_apply]
        calc ∑ n ∈ Finset.range N, ∑ k : Q, Series.mul (M p k) (matrixSeriesPow M n k q) u
            = ∑ k : Q, ∑ n ∈ Finset.range N, Series.mul (M p k) (matrixSeriesPow M n k q) u :=
              Finset.sum_comm
          _ = ∑ k : Q, Series.mul (M p k)
                (fun v => ∑ n ∈ Finset.range N, matrixSeriesPow M n k q v) u := by
              refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Series.mul, Finset.mul_sum]
              exact Finset.sum_comm
      rw [htail]
      have h0 : matrixSeriesPow M 0 p q u = if p = q then Series.one u else 0 := by
        simp only [matrixSeriesPow, Matrix.of_apply]
        split_ifs <;> rfl
      rw [h0]
      have hmono : (∑ k : Q, Series.mul (M p k)
          (fun v => ∑ n ∈ Finset.range N, matrixSeriesPow M n k q v) u) ≤
          ∑ k : Q, Series.mul (M p k) (X k q) u :=
        Finset.sum_le_sum fun k _ => series_mul_le_left (M p k) (ih k) u
      exact (add_le_add_left hmono _).trans (hle p q u)
  exact ωSum_le _ fun N => hN N p w

private theorem series_mul_transMatrix_nil {Q : Type*} [Fintype Q] (r : EpsRep F Ω Q)
    (X : Q → Series F Ω) (p : Q) :
    (∑ k : Q, Series.mul (r.transMatrix p k) (X k) []) = ∑ k : Q, r.muNil p k * X k [] := by
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Series.mul_nil, transMatrix, Matrix.of_apply]

private theorem series_mul_transMatrix_cons {Q : Type*} [Fintype Q] (r : EpsRep F Ω Q)
    (X : Q → Series F Ω) (p : Q) (a : Ω) (w : List Ω) :
    (∑ k : Q, Series.mul (r.transMatrix p k) (X k) (a :: w)) =
      (∑ k : Q, r.muNil p k * X k (a :: w)) + ∑ k : Q, r.mu a p k * X k w := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Series.mul, List.length_cons, Finset.sum_range_succ', List.take_zero, List.drop_zero,
    Finset.sum_range_succ']
  have hzero : ∑ j ∈ Finset.range w.length,
      r.transMatrix p k ((a :: w).take (j + 1 + 1)) * X k ((a :: w).drop (j + 1 + 1)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hlen : 2 ≤ ((a :: w).take (j + 1 + 1)).length := by
      simp only [List.length_take, List.length_cons]
      omega
    have htake : r.transMatrix p k ((a :: w).take (j + 1 + 1)) = 0 := by
      match hu : (a :: w).take (j + 1 + 1) with
      | [] =>
        have hlen' : ((a :: w).take (j + 1 + 1)).length = 0 := by rw [hu, List.length_nil]
        omega
      | [_] =>
        have hlen' : ((a :: w).take (j + 1 + 1)).length = 1 := by rw [hu, List.length_singleton]
        omega
      | _ :: _ :: _ => rfl
    rw [htake, MulZeroClass.zero_mul]
  rw [hzero, zero_add, add_comm]
  simp only [transMatrix, Matrix.of_apply, zero_add, List.take_succ_cons, List.take_zero,
    List.drop_succ_cons, List.drop_zero]

private noncomputable def elimEpsMat {Q : Type*} [Fintype Q] [DecidableEq Q]
    (r : EpsRep F Ω Q) : Matrix Q Q (Series F Ω) :=
  Matrix.of fun p q u =>
    (matrixFullStar r.muNil * (u.map fun a => r.mu a * matrixFullStar r.muNil).prod) p q

private theorem matrixSeriesStar_transMatrix_le {Q : Type*} [Fintype Q] [DecidableEq Q]
    (r : EpsRep F Ω Q) (p q : Q) (w : List Ω) :
    matrixSeriesStar r.transMatrix p q w ≤ elimEpsMat r p q w := by
  let E := matrixFullStar r.muNil
  refine matrixSeriesStar_le_of_mul_add_le (fun p q u => ?_) p q w
  cases u with
  | nil =>
    rw [series_mul_transMatrix_nil]
    have heq : (∑ k : Q, r.muNil p k * elimEpsMat r k q []) +
        (if p = q then (Series.one : Series F Ω) [] else 0) = (1 + r.muNil * E) p q := by
      simp only [elimEpsMat, E, Matrix.of_apply, List.map_nil, List.prod_nil, Matrix.mul_one]
      simp only [Series.one, ↓reduceIte, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
      rw [add_comm]
    rw [heq, one_add_mul_matrixFullStar]
    simp only [elimEpsMat, Matrix.of_apply, List.map_nil, List.prod_nil, Matrix.mul_one,
      le_refl]
  | cons a u =>
    rw [series_mul_transMatrix_cons]
    have h1 : (if p = q then (Series.one : Series F Ω) (a :: u) else 0) = 0 := by
      simp only [Series.one, List.cons_ne_nil, ↓reduceIte, ite_self]
    rw [h1, add_zero]
    have heq : (∑ k : Q, r.muNil p k * elimEpsMat r k q (a :: u)) +
          ∑ k : Q, r.mu a p k * elimEpsMat r k q u =
        ((1 + r.muNil * E) * ((a :: u).map fun x => r.mu x * E).prod) p q := by
      calc (∑ k : Q, r.muNil p k * elimEpsMat r k q (a :: u)) +
              ∑ k : Q, r.mu a p k * elimEpsMat r k q u
          = (r.muNil * (E * ((a :: u).map fun x => r.mu x * E).prod)) p q +
              (r.mu a * (E * (u.map fun x => r.mu x * E).prod)) p q := by
            simp only [elimEpsMat, E, Matrix.of_apply, Matrix.mul_apply]
        _ = ((r.muNil * E) * ((a :: u).map fun x => r.mu x * E).prod) p q +
              ((a :: u).map fun x => r.mu x * E).prod p q := by
            simp only [Matrix.mul_assoc, List.map_cons, List.prod_cons]
        _ = ((1 + r.muNil * E) * ((a :: u).map fun x => r.mu x * E).prod) p q := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, add_comm]
    rw [heq, one_add_mul_matrixFullStar]
    simp only [elimEpsMat, E, Matrix.of_apply, le_refl]

private theorem le_matrixSeriesStar_transMatrix {Q : Type*} [Fintype Q] [DecidableEq Q]
    (r : EpsRep F Ω Q) (p q : Q) (w : List Ω) :
    elimEpsMat r p q w ≤ matrixSeriesStar r.transMatrix p q w := by
  let E := matrixFullStar r.muNil
  induction w generalizing p with
  | nil =>
    have hfix (p' : Q) :
        (r.muNil *ᵥ fun m => matrixSeriesStar r.transMatrix m q []) p' +
          (if p' = q then (1 : F) else 0) ≤ matrixSeriesStar r.transMatrix p' q [] := by
      have h := (matrixSeriesStar_eq_one_add_mul r.transMatrix p' q []).symm
      rw [series_mul_transMatrix_nil, add_comm] at h
      simpa only [Series.one, ↓reduceIte, Matrix.mulVec, dotProduct] using h.le
    have hm := matrixFullStar_mulVec_le hfix p
    simpa only [elimEpsMat, E, Matrix.of_apply, List.map_nil, List.prod_nil, Matrix.mul_one,
      Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] using hm
  | cons a u ih =>
    have hfix (p' : Q) :
        (r.muNil *ᵥ fun m => matrixSeriesStar r.transMatrix m q (a :: u)) p' +
          (∑ m : Q, r.mu a p' m * matrixSeriesStar r.transMatrix m q u) ≤
            matrixSeriesStar r.transMatrix p' q (a :: u) := by
      have h := (matrixSeriesStar_eq_one_add_mul r.transMatrix p' q (a :: u)).symm
      rw [series_mul_transMatrix_cons] at h
      simp only [Series.one, List.cons_ne_nil, ↓reduceIte, ite_self, zero_add] at h
      simpa only [Matrix.mulVec, dotProduct] using h.le
    have hm := matrixFullStar_mulVec_le hfix p
    have hstep : elimEpsMat r p q (a :: u) ≤
        (E *ᵥ fun k => ∑ m : Q, r.mu a k m * matrixSeriesStar r.transMatrix m q u) p := by
      have hEq : elimEpsMat r p q (a :: u) =
          ∑ k : Q, E p k * ∑ m : Q, r.mu a k m * elimEpsMat r m q u := by
        simp only [elimEpsMat, E, Matrix.of_apply, List.map_cons, List.prod_cons,
          Matrix.mul_assoc]
        simp only [Matrix.mul_apply, Finset.mul_sum]
      rw [hEq]
      refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_
        (OmegaContinuousSemiring.zero_le _)
      exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (ih m)
        (OmegaContinuousSemiring.zero_le _)
    exact hstep.trans hm

private theorem matrixSeriesStar_transMatrix_eq {Q : Type*} [Fintype Q] [DecidableEq Q]
    (r : EpsRep F Ω Q) (p q : Q) (w : List Ω) :
    matrixSeriesStar r.transMatrix p q w =
      (matrixFullStar r.muNil *
        (w.map fun a => r.mu a * matrixFullStar r.muNil).prod) p q :=
  le_antisymm (matrixSeriesStar_transMatrix_le r p q w)
    (le_matrixSeriesStar_transMatrix r p q w)

/-- `ε`-elimination preserves the matrix-star behavior of any `EpsRep` at every word `w`. -/
theorem series_eq_elimEps {Q : Type*} [Fintype Q] [DecidableEq Q] (r : EpsRep F Ω Q) :
    r.series = r.elimEps.series := by
  funext w
  let E := matrixFullStar r.muNil
  let P := (w.map fun a => r.mu a * E).prod
  have htail : r.elimEps.tail w = P *ᵥ r.gam := by
    simpa only [Rep.tail, List.append_nil, elimEps, P, E] using r.elimEps.tail_append w []
  have hlhs : r.series w = r.lam ⬝ᵥ ((E * P) *ᵥ r.gam) := by
    simp only [series, matrixSeriesStar_transMatrix_eq, dotProduct, Matrix.mulVec, Finset.mul_sum,
      _root_.mul_assoc, E, P]
  rw [hlhs, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Rep.series, htail]
  rfl

theorem ofRep_series {Q : Type*} [Fintype Q] [DecidableEq Q] (r : Rep F Ω Q) :
    (ofRep r).series = r.series := by
  rw [series_eq_elimEps]
  have helim : (ofRep r).elimEps = r := by
    rcases r with ⟨lam, mu, gam⟩
    dsimp only [elimEps, ofRep]
    rw [matrixFullStar_zero, Matrix.vecMul_one]
    congr 1
    funext a
    exact Matrix.mul_one (mu a)
  rw [helim]

/-- Normalized finite weighted automaton with `ε`-transitions (after [Kuich1997]): distinct
single initial state `i` (weight `1`, no incoming transitions) and single final state `e`
(weight `1`, no outgoing transitions), with `ε`-transitions supported only on `(i, e)`. -/
structure IsNormalized {F Ω Q : Type*} [Semiring F] [DecidableEq Q]
    (r : EpsRep F Ω Q) (i e : Q) : Prop where
  /-- The initial and final states are distinct. -/
  init_ne_final : i ≠ e
  /-- Only `i` has nonzero initial weight, equal to `1`. -/
  lam_eq : r.lam = Pi.single i 1
  /-- Only `e` has nonzero final weight, equal to `1`. -/
  gam_eq : r.gam = Pi.single e 1
  /-- No letter transition enters the initial state `i`. -/
  no_incoming_mu : ∀ a q, r.mu a q i = 0
  /-- No letter transition leaves the final state `e`. -/
  no_outgoing_mu : ∀ a q, r.mu a e q = 0
  /-- Any `ε`-transition runs solely from `i` to `e`. -/
  nil_only_init_final : ∀ p q, (p ≠ i ∨ q ≠ e) → r.muNil p q = 0

private theorem IsNormalized.muNil_sq {Q : Type*} [Fintype Q] [DecidableEq Q]
    {r : EpsRep F Ω Q} {i e : Q} (h : r.IsNormalized i e) : r.muNil ^ 2 = 0 := by
  ext p q
  rw [sq, Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = i
  · rw [hk, h.nil_only_init_final p i (Or.inr h.init_ne_final), MulZeroClass.zero_mul]
  · rw [h.nil_only_init_final k q (Or.inl hk), MulZeroClass.mul_zero]

private theorem IsNormalized.mu_mul_muNil {Q : Type*} [Fintype Q] [DecidableEq Q]
    {r : EpsRep F Ω Q} {i e : Q} (h : r.IsNormalized i e) (a : Ω) : r.mu a * r.muNil = 0 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = i
  · subst hk
    rw [h.no_incoming_mu, MulZeroClass.zero_mul]
  · rw [h.nil_only_init_final k q (Or.inl hk), MulZeroClass.mul_zero]

private theorem IsNormalized.muNil_mul_mu {Q : Type*} [Fintype Q] [DecidableEq Q]
    {r : EpsRep F Ω Q} {i e : Q} (h : r.IsNormalized i e) (a : Ω) : r.muNil * r.mu a = 0 := by
  ext p q
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = e
  · subst hk
    rw [h.no_outgoing_mu, MulZeroClass.mul_zero]
  · rw [h.nil_only_init_final p k (Or.inr hk), MulZeroClass.zero_mul]

private theorem IsNormalized.elimEps_mu {Q : Type*} [Fintype Q] [DecidableEq Q]
    {r : EpsRep F Ω Q} {i e : Q} (h : r.IsNormalized i e) (a : Ω) :
    r.elimEps.mu a = r.mu a := by
  dsimp only [elimEps]
  rw [matrixFullStar_eq_one_add_of_sq_eq_zero h.muNil_sq, Matrix.mul_add,
    Matrix.mul_one, h.mu_mul_muNil a, add_zero]

theorem IsNormalized.series_nil {Q : Type*} [Fintype Q] [DecidableEq Q]
    {r : EpsRep F Ω Q} {i e : Q} (h : r.IsNormalized i e) : r.series [] = r.muNil i e := by
  rw [series_eq_elimEps, Rep.series, Rep.tail]
  dsimp only [elimEps]
  rw [matrixFullStar_eq_one_add_of_sq_eq_zero h.muNil_sq, Matrix.vecMul_add, Matrix.vecMul_one,
    add_dotProduct, h.lam_eq, h.gam_eq]
  have h0 : (Pi.single i (1 : F) ⬝ᵥ Pi.single e (1 : F)) = 0 := by
    rw [single_one_dotProduct, Pi.single_eq_of_ne h.init_ne_final]
  have h1 : (Pi.single i (1 : F) ᵥ* r.muNil) ⬝ᵥ Pi.single e (1 : F) = r.muNil i e := by
    rw [dotProduct_single_one]
    exact single_one_dotProduct i fun p => r.muNil p e
  rw [h0, h1, zero_add]

theorem IsNormalized.series_ne_nil {Q : Type*} [Fintype Q] [DecidableEq Q]
    {r : EpsRep F Ω Q} {i e : Q} (h : r.IsNormalized i e) {w : List Ω} (hw : w ≠ []) :
    r.series w = (w.map r.mu).prod i e := by
  obtain ⟨a, u, rfl⟩ := List.exists_cons_of_ne_nil hw
  clear hw
  let r' : Rep F Ω Q := ⟨r.lam, r.mu, r.gam⟩
  have htail : r.elimEps.tail u = r'.tail u := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      rw [Rep.tail, Rep.tail, h.elimEps_mu b, ih]
  rw [series_eq_elimEps, Rep.series, Rep.tail, h.elimEps_mu a, htail]
  have hlam : r.elimEps.lam = r.lam + r.lam ᵥ* r.muNil := by
    dsimp only [elimEps]
    rw [matrixFullStar_eq_one_add_of_sq_eq_zero h.muNil_sq, Matrix.vecMul_add, Matrix.vecMul_one]
  have hzero : (r.lam ᵥ* r.muNil) ⬝ᵥ (r.mu a *ᵥ r'.tail u) = 0 := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h.muNil_mul_mu a, Matrix.vecMul_zero,
      zero_dotProduct]
  rw [hlam, add_dotProduct, hzero, add_zero]
  have hfull : r.mu a *ᵥ r'.tail u = ((a :: u).map r.mu).prod *ᵥ r.gam := by
    simpa only [Rep.tail, List.append_nil] using r'.tail_append (a :: u) []
  rw [hfull, h.lam_eq, h.gam_eq, single_one_dotProduct]
  change (((a :: u).map r.mu).prod i) ⬝ᵥ Pi.single e (1 : F) = _
  rw [dotProduct_single_one]

end EpsRep

/-- Normalized `ε`-automaton (after [Kuich1997]) obtained from any `Rep`: retains `r.normalize`'s
single initial state `none`, distinct single final state `some none`, and letter transitions, and
places the constant term `r.lam ⬝ᵥ r.gam` on the single `ε`-edge `(none, some none)`. -/
@[expose] def Rep.normalizeWithNil {F Ω Q : Type*} [Semiring F] [Fintype Q] (r : Rep F Ω Q) :
    EpsRep F Ω (Option (Option Q)) where
  lam := r.normalize.lam
  muNil := Matrix.of fun p q =>
    match p, q with
    | none, some none => r.lam ⬝ᵥ r.gam
    | _, _ => 0
  mu := r.normalize.mu
  gam := r.normalize.gam

theorem Rep.normalizeWithNil_isNormalized {F Ω Q : Type*} [Semiring F] [Fintype Q] [DecidableEq Q]
    (r : Rep F Ω Q) : r.normalizeWithNil.IsNormalized none (some none) where
  init_ne_final := r.normalize_isNormalized.init_ne_final
  lam_eq := r.normalize_isNormalized.lam_eq
  gam_eq := r.normalize_isNormalized.gam_eq
  no_incoming_mu := r.normalize_isNormalized.no_incoming
  no_outgoing_mu := r.normalize_isNormalized.no_outgoing
  nil_only_init_final p q h := by
    simp only [Rep.normalizeWithNil, Matrix.of_apply]
    rcases p with _ | _ | p <;> rcases q with _ | _ | q
    · rfl
    · exact absurd ⟨rfl, rfl⟩ (not_and_or.mpr h)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

theorem Rep.normalizeWithNil_series {Q : Type*} [Fintype Q] [DecidableEq Q]
    (r : Rep F Ω Q) : r.normalizeWithNil.series = r.series := by
  funext w
  have hnorm := r.normalizeWithNil_isNormalized
  cases w with
  | nil =>
    rw [hnorm.series_nil]
    rfl
  | cons a u =>
    rw [hnorm.series_ne_nil (List.cons_ne_nil a u)]
    exact r.normalize_prod_eq (List.cons_ne_nil a u)

/-- Dimension-bounded normal form including the empty word `ε`: any `RatLe n f` is realized
everywhere (including at `[]`) by a normalized `EpsRep` of dimension at most `n + 2`. -/
theorem RatLe.normal_eps {n : ℕ} {f : Series F Ω} (hf : RatLe n f) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (r : EpsRep F Ω Q) (i e : Q),
      Fintype.card Q ≤ n + 2 ∧ r.IsNormalized i e ∧ r.series = f := by
  classical
  obtain ⟨Q, _, r, hcard, rfl⟩ := hf
  exact ⟨Option (Option Q), inferInstance, inferInstance, r.normalizeWithNil, none, some none,
    by
      simp only [Fintype.card_option]
      omega,
    r.normalizeWithNil_isNormalized, r.normalizeWithNil_series⟩

/-- Over any ω-continuous semiring and any alphabet, recognizable series coincide with behaviors
of Kuich normalized finite weighted automata (without properness restriction). -/
theorem Series.isRecognizable_iff_exists_normalized_epsRep {f : Series F Ω} :
    Series.IsRecognizable f ↔
      ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (r : EpsRep F Ω Q) (i e : Q),
        r.IsNormalized i e ∧ r.series = f := by
  constructor
  · intro hrec
    obtain ⟨n, hn⟩ := hrec
    obtain ⟨Q, hQ, hdec, r, i, e, _, hnorm, rfl⟩ := hn.normal_eps
    exact ⟨Q, hQ, hdec, r, i, e, hnorm, rfl⟩
  · rintro ⟨Q, hQ, _, r, _, _, _, rfl⟩
    rw [EpsRep.series_eq_elimEps]
    exact Series.isRecognizable_iff_exists_rep.2 ⟨Q, hQ, r.elimEps, rfl⟩

/-- Unregistered step after [Kuich1997] (not yet source-checked for the results inventory): over any
ω-continuous semiring and finite alphabet, a formal power series belongs to the full-star rational
closure if and only if it is the behavior of a normalized finite weighted automaton (including
equality at the empty word `ε`). -/
theorem Series.isFullRational_iff_exists_normalized_epsRep [Finite Ω] [DecidableEq Ω]
    {f : Series F Ω} :
    Series.IsFullRational f ↔
      ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (r : EpsRep F Ω Q) (i e : Q),
        r.IsNormalized i e ∧ r.series = f :=
  Series.isFullRational_iff_isRecognizable.trans Series.isRecognizable_iff_exists_normalized_epsRep

end EpsAutomata

section Witnesses

/-- Over `ℕ∞`, the full star of the unit series at `ε` is `⊤` (`∞`), whereas proper star
`Series.kstar` gives `1`. -/
private example :
    Series.fullStar (Series.one : Series ℕ∞ Bool) [] = ⊤ ∧
      Series.kstar (Series.one : Series ℕ∞ Bool) [] = 1 := by
  refine ⟨?_, Series.kstar_nil _⟩
  rw [Series.fullStar_nil]
  exact scalarStar_enat_one

/-- Non-properness boundary for normalization at `ε`: `Rep.normalizeWithNil` agrees with `r` at
`[]` (`2 * 5 = 10`), whereas `Rep.normalize` drops the constant term (`0`). -/
private example :
    let r : Rep ℕ∞ Bool Unit := ⟨fun _ => 2, fun b => if b then 3 else 0, fun _ => 5⟩
    r.normalizeWithNil.series [] = 10 ∧ r.normalize.series [] = 0 := by
  dsimp only
  rw [Rep.normalizeWithNil_series, Rep.normalize_series]
  simp only [Rep.series, Rep.tail, Series.ne, dotProduct, ↓reduceIte]
  refine ⟨?_, trivial⟩
  rw [Finset.sum_eq_single () (fun x _ hx => absurd (Subsingleton.elim x ()) hx)
    (fun h => absurd (Finset.mem_univ ()) h)]
  have h2 : ((2 : ℕ) : ℕ∞) = 2 := Nat.cast_ofNat
  have h5 : ((5 : ℕ) : ℕ∞) = 5 := Nat.cast_ofNat
  have h10 : ((10 : ℕ) : ℕ∞) = 10 := Nat.cast_ofNat
  rw [← h2, ← h5, ← h10, ← Nat.cast_mul]

end Witnesses

end Cslib.Automata.Weighted
