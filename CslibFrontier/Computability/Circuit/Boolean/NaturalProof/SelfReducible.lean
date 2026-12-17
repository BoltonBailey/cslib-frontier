/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import CslibFrontier.Computability.Circuit.Boolean.NaturalProof
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Complexity.Classes.Advice
public import CslibFrontier.Computability.Complexity.Classes.PH.KarpLipton
import CslibFrontier.Computability.Circuit.Boolean.Advice
import CslibFrontier.Computability.Circuit.Boolean.Combinators
import CslibFrontier.Computability.Circuit.Boolean.CountingBound
import CslibFrontier.Computability.Circuit.Boolean.Simps
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.UnaryArithmetic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Natural properties against one-sided and self-certifying solvers

Razborov and Rudich show that, under exponentially secure pseudorandom function families, no
`P/poly`-natural property is useful against all of `P/poly`
(`Cslib.Circuits.Boolean.not_isUseful_PPoly_of_isNatural`) [RazborovRudich1997]. Chapman and
Williams observe that restricting usefulness to *one-sided solvers*—circuits that never err when
they output `true` (`OneSidedPPoly A`)—removes this barrier and turns circuit lower bounds into an
exact equivalence with natural properties [ChapmanWilliams2015].

For `SAT`, search-to-decision self-reducibility (`Cslib.Complexity.SAT.search`) upgrades any
language `L ∈ P/poly` into a *self-certifying* language `L' ∈ OneSidedPPoly (encCNF '' SAT)` that
decodes an input word as a CNF formula `φ`, runs the self-reduction against the circuits of `L`,
and accepts only when `SAT.verifier` accepts the resulting assignment
(`exists_selfCertifying_SAT_solver`). Whatever `L` does, `L'` accepts only encodings of satisfiable
formulas, and when `L` decides `SAT` along `encCNF`, `L'` equals `encCNF '' SAT`. Thus
`NP ⊄ P/poly` holds precisely when `encCNF '' SAT ∉ OneSidedPPoly (encCNF '' SAT)`.

To build a natural property from `A ∉ P/poly` without falling into trivial nonuniform-`AC⁰` or
negative-witness shortcuts, fix a superpolynomial-in-`n`, subexponential-in-`n` threshold
`s ≤ 2 ^ ⌊√n⌋` such that `A.slice n` is not a disjunction of `O(n log (n + s))` one-sided solvers
of size at most `s`. An exponential-weights strategy for the one-sided circuit-input game
[ChapmanWilliams2015] yields a tuple `Y` of `O(M log M)` positive inputs of `A.slice n` (with
`M = computableFunctionsLogBound n s` bounding `log₂` of the number of size-`s` functions) on which
every size-`s` one-sided solver accepts at most a `1 / (4 b)` fraction of entries, with
`b = ⌈log₂ (4 (M + 3))⌉`. Double counting over depth-two monotone CNFs of `M + 3` clauses of width
`b` drawn exclusively from `Y` produces a single monotone CNF on the `2 ^ n`-bit truth table that:

* accepts `A.slice n` and depends only on coordinates `x` with `A.slice n x = true`
  (`PositiveSupported A C`);
* rejects every size-`s` one-sided solver for `A.slice n`;
* accepts at least a quarter of all `2 ^ 2 ^ n` Boolean functions (so `C` itself is directly large);
* has unbounded-fan-in depth `2`, size `M + 4 ≤ 2 ^ (9 * (⌊√n⌋ + 1))`, and total wire count
  `(M + 3) * (b + 1) ≤ 2 ^ (9 * (⌊√n⌋ + 1))` (`SubpolyDepthTwoAC0 9`); and
* is evaluated in uniform polynomial time from the truth table of length `N = 2 ^ n` together with
  at most `2 ^ (9 * (⌊√⌊log₂ N⌋⌋ + 1))` bits of advice encoding the padded positive-input clauses
  (`PWithSqrtLogAdvice 9`), a strictly subpolynomial `N^{o(1)}` advice schedule
  (`eventually_pow_le_sqrtLogBound`).

Choosing the largest such threshold `s ≤ 2 ^ ⌊√n⌋` at each hard length (and accepting all truth
tables at other lengths) gives a single *directly* natural (`NaturalProof.IsDirectNatural`, closing
the `∃ D ⊆ C` subset loophole of `NaturalProof.IsNatural`), positive-supported property in
`PWithSqrtLogAdvice c ∩ SubpolyDepthTwoAC0 c` (hence also in `AC⁰` and `P/poly`) accepting
`A.slice n` for every `n` and rejecting every member of `OneSidedPPoly A` at infinitely many lengths
(`notMem_PPoly_iff_exists_isDirectNatural_oneSidedPPoly`), or at all sufficiently large lengths when
`A` is hard almost everywhere
(`forall_eventually_lt_complexity_iff_exists_isDirectNatural_oneSidedPPoly`).

**Why direct naturality, subpolynomial bounds, and positive support matter.** Allowing
`NaturalProof.IsNatural` (`∃ D ⊆ C`) on a positive existence statement lets
`C n = D n ∪ {A.slice n}` smuggle `A.slice n` outside the constructive subset `D`. Likewise,
allowing unrestricted nonuniform `AC⁰` (with `poly(2 ^ n)` advice/fan-in) or negative-witness
dependence permits the 2-gate depth-2 shortcut
`{f | f z_n = true ∨ ∀ x, A.slice n x = true → f x = true}` (for a single `z_n` with
`A.slice n z_n = false`), bypassing the circuit-input game altogether. Requiring
`NaturalProof.IsDirectNatural (PWithSqrtLogAdvice c ∩ SubpolyDepthTwoAC0 c) C` together with
`PositiveSupported A C` closes all of these shortcuts: `A.slice n` belongs to the constructive
property itself, membership ignores every negative witness `z_n ∉ A`, and both the uniform advice
length and the depth-2 circuit size and wire count are strictly subpolynomial (`N^{o(1)}`) in
`N = 2 ^ n`.

**Scope note on constructiveness.** Chapman and Williams [ChapmanWilliams2015] state their
equivalence with constructiveness in uniform `AC⁰` with subpolynomial advice in the truth-table
length `N = 2 ^ n`. Here constructiveness is established simultaneously in uniform polynomial time
with strictly subpolynomial `2 ^ (O(√(log₂ N)))` advice (`PWithSqrtLogAdvice c`, via
`Complexity.PWithAdvice`) and by depth-2 unbounded-fan-in circuits of strictly subpolynomial
`2 ^ (O(√(log₂ N)))` size and wire count (`SubpolyDepthTwoAC0 c`), together with `PositiveSupported`
and `NaturalProof.IsDirectNatural`. Upgrading the uniform advice evaluator from `PWithSqrtLogAdvice`
to `DLOGTIME`-uniform `AC⁰` with subpolynomial advice remains open (#12200). Usefulness in the
infinitely-often equivalence rejects each solver on infinitely many input lengths
(`NaturalProof.IsUsefulInfinitelyOften`), while the almost-everywhere companion uses
`NaturalProof.IsUseful` directly.

## Main definitions

* `Cslib.Circuits.Boolean.OneSidedPPoly`: polynomial-size languages `L ∈ PPoly` with `L ≤ A`
  (no false positives outside `A`).
* `Cslib.Circuits.Boolean.NaturalProof.IsUsefulInfinitelyOften`: usefulness at infinitely many
  input lengths (`∀ L ∈ Λ, ∃ᶠ n in atTop, L.slice n ∉ C n`).
* `Cslib.Circuits.Boolean.PWithSqrtLogAdvice`: bit languages in
  `Complexity.PWithAdvice (fun N => 2 ^ (c * (Nat.sqrt (Nat.log 2 N) + 1)))`
  (strictly subpolynomial advice `N^{o(1)}`).
* `Cslib.Circuits.Boolean.SubpolyDepthTwoAC0`: languages decided by depth-`≤ 2` unbounded-fan-in
  circuits of size and total wire count (`Circuit.totalFanIn`) at most
  `2 ^ (c * (Nat.sqrt (Nat.log 2 N) + 1))`.
* `Cslib.Circuits.Boolean.PositiveSupported`: properties whose membership depends only on values
  at positive inputs of `A.slice n`.

## Main results

* `Cslib.Circuits.Boolean.eventually_pow_le_sqrtLogBound`,
  `Cslib.Circuits.Boolean.PWithSqrtLogAdvice_subset_PPoly`,
  `Cslib.Circuits.Boolean.SubpolyDepthTwoAC0_subset_AC0`: strict subpolynomiality of the
  `2 ^ (c * (⌊√⌊log₂ N⌋⌋ + 1))` budget and inclusions into `P/poly` and `AC⁰`.
* `Cslib.Circuits.Boolean.notMem_PPoly_iff_exists_isDirectNatural_oneSidedPPoly`: `A ∉ PPoly` if
  and only if some positive-supported property directly natural for
  `PWithSqrtLogAdvice c ∩ SubpolyDepthTwoAC0 c` accepts every slice of `A` and is infinitely-often
  useful against `OneSidedPPoly A`.
* `Cslib.Circuits.Boolean.forall_eventually_lt_complexity_iff_exists_isDirectNatural_oneSidedPPoly`:
  almost-everywhere superpolynomial circuit complexity of `A` if and only if some positive-supported
  property directly natural for `PWithSqrtLogAdvice c ∩ SubpolyDepthTwoAC0 c` accepts every slice
  of `A` and satisfies `NaturalProof.IsUseful (OneSidedPPoly A)`.
* `Cslib.Circuits.Boolean.exists_selfCertifying_SAT_solver`: via `SAT.search` and `SAT.verifier`,
  every `L ∈ PPoly` upgrades to a one-sided solver `L' ∈ OneSidedPPoly (encCNF '' SAT)` that
  equals `encCNF '' SAT` whenever `L` decides `SAT` along `encCNF`.
* `Cslib.Circuits.Boolean.SAT_mem_PPolyOn_iff_image_mem_PPoly`: `SAT ∈ PPolyOn encCNF` if and only
  if `(encCNF '' SAT : Language Bool) ∈ PPoly`.
* `Cslib.Circuits.Boolean.NP_not_subset_PPoly_iff_exists_isDirectNatural_SAT`: characterization of
  `NP ⊄ P/poly` by a positive-supported property directly natural for
  `PWithSqrtLogAdvice c ∩ SubpolyDepthTwoAC0 c` (hence also directly `AC⁰`-natural and
  `P/poly`-natural) accepting every slice of `encCNF '' SAT` and infinitely-often useful against
  polynomial-size one-sided `SAT` solvers.

## References

* [B. Chapman, R. R. Williams, *The Circuit-Input Game, Natural Proofs, and Testing Circuits with
  Data*][ChapmanWilliams2015]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
-/

public section

namespace Cslib.Circuits.Boolean

open Filter Finset MCSP Turing.MultiTapeTM

/-! ### One-sided `P/poly` solvers and infinitely-often usefulness -/

/-- **Polynomial-size one-sided solvers** for `A` [ChapmanWilliams2015]: the languages `L ∈ PPoly`
with `L ≤ A`, whose circuits never output `true` on an input outside `A`. For `A = encCNF '' SAT`,
these are Chapman and Williams's polynomial-size `SAT` solvers. -/
def OneSidedPPoly (A : Language Bool) : Set (Language Bool) :=
  {L ∈ PPoly | L ≤ A}

/-- Membership in `OneSidedPPoly A`: polynomial circuit size and no false positives outside `A`. -/
@[simp] theorem mem_oneSidedPPoly_iff {A L : Language Bool} :
    L ∈ OneSidedPPoly A ↔ L ∈ PPoly ∧ L ≤ A := by
  unfold OneSidedPPoly
  rfl

/-- A slice of a language `L ≤ A` implies the corresponding slice of `A` on every input. -/
private theorem slice_imp_of_le {L A : Language Bool} (hLA : L ≤ A) {n : ℕ} {x : BitString n}
    (hx : L.slice n x = true) : A.slice n x = true :=
  Language.slice_eq_true_iff.2 (hLA (Language.slice_eq_true_iff.1 hx))

namespace NaturalProof

/-- **Infinitely-often usefulness** [ChapmanWilliams2015]: `C` rejects the slices of every language
in `Λ` at infinitely many input lengths. -/
@[expose] def IsUsefulInfinitelyOften (Λ : Set (Language Bool))
    (C : ∀ n, Set (BooleanFunction n)) : Prop :=
  ∀ L ∈ Λ, ∃ᶠ n in atTop, L.slice n ∉ C n

/-- Almost-everywhere usefulness (`IsUseful`) implies infinitely-often usefulness. -/
theorem IsUseful.isUsefulInfinitelyOften {Λ : Set (Language Bool)}
    {C : ∀ n, Set (BooleanFunction n)} (h : IsUseful Λ C) : IsUsefulInfinitelyOften Λ C :=
  fun L hL => (h L hL).frequently

/-- A property that is infinitely-often useful against `Λ` and accepts every slice of `A` proves
`A ∉ Λ`. -/
theorem IsUsefulInfinitelyOften.notMem {Λ : Set (Language Bool)}
    {C : ∀ n, Set (BooleanFunction n)} {A : Language Bool}
    (huseful : IsUsefulInfinitelyOften Λ C) (hA : ∀ n, A.slice n ∈ C n) : A ∉ Λ := by
  intro hmem
  obtain ⟨n, hn⟩ := (huseful A hmem).exists
  exact hn (hA n)

end NaturalProof

/-! ### Subpolynomial constructivity classes and positive support -/

/-- **Polynomial time with subpolynomial `2 ^ (c * (⌊√⌊log₂ N⌋⌋ + 1))` advice**: bit languages
in `Complexity.PWithAdvice (fun N => 2 ^ (c * (Nat.sqrt (Nat.log 2 N) + 1)))`. For every `c` and
`k`, this advice length satisfies `(2 ^ (c * (⌊√⌊log₂ N⌋⌋ + 1))) ^ k ≤ N` eventually
(`eventually_pow_le_sqrtLogBound`), so it is strictly subpolynomial (`N^{o(1)}`) in `N`. -/
@[expose] def PWithSqrtLogAdvice (c : ℕ) : Set (Language Bool) :=
  {L : Language Bool | (L : Set (List Bool)) ∈
    Complexity.PWithAdvice (fun N => 2 ^ (c * (Nat.sqrt (Nat.log 2 N) + 1)))}

/-- **Subpolynomial-wire depth-2 `AC⁰`**: languages whose length-`N` slices are computed by
depth-`≤ 2` unbounded-fan-in Boolean circuits (`Unbounded.signature`) with at most
`2 ^ (c * (⌊√⌊log₂ N⌋⌋ + 1))` gates and total wire count (`Circuit.totalFanIn`) at most
`2 ^ (c * (⌊√⌊log₂ N⌋⌋ + 1))`. -/
@[expose] def SubpolyDepthTwoAC0 (c : ℕ) : Set (Language Bool) :=
  {L : Language Bool | ∀ N, ∃ D : Circuit Unbounded.signature N 1,
    D.Computes Unbounded.interpretation (single (L.slice N)) ∧
    D.depth ≤ 2 ∧
    D.size ≤ 2 ^ (c * (Nat.sqrt (Nat.log 2 N) + 1)) ∧
    D.totalFanIn ≤ 2 ^ (c * (Nat.sqrt (Nat.log 2 N) + 1))}

/-- **Positive-input support**: a property `C` is positive-supported on `A` when membership
`f ∈ C n` depends only on the values of `f` on positive inputs `{x | A.slice n x = true}`.

This rules out negative-witness shortcuts such as
`{f | f z_n = true ∨ ∀ x ∈ S_n, f x = true}` (with `A.slice n z_n = false`), which obtain largeness
from a coordinate outside `A` where every one-sided solver `L ≤ A` is forced to output `false`. -/
@[expose] def PositiveSupported (A : Language Bool)
    (C : ∀ n, Set (BooleanFunction n)) : Prop :=
  ∀ n (f g : BooleanFunction n),
    (∀ x, A.slice n x = true → f x = g x) → (f ∈ C n ↔ g ∈ C n)

/-- The `2 ^ (c * (⌊√⌊log₂ N⌋⌋ + 1))` advice, size, and wire budget is strictly subpolynomial
(`N^{o(1)}`) in `N`: every fixed `k`-th power is eventually at most `N`. -/
theorem eventually_pow_le_sqrtLogBound (c k : ℕ) :
    ∀ᶠ N in atTop, (2 ^ (c * (Nat.sqrt (Nat.log 2 N) + 1))) ^ k ≤ N := by
  let m : ℕ := 2 * k * c + 1
  refine (eventually_ge_atTop (2 ^ (m * m))).mono fun N hN => ?_
  have hNpos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos _) hN
  have hlog : m * m ≤ Nat.log 2 N := Nat.le_log_of_pow_le one_lt_two hN
  have hsqrt : m ≤ Nat.sqrt (Nat.log 2 N) := Nat.le_sqrt.2 hlog
  set r := Nat.sqrt (Nat.log 2 N)
  have hr1 : 1 ≤ r := by omega
  have hexp : c * (r + 1) * k ≤ Nat.log 2 N := by
    have hkc : k * c ≤ k * c * r := Nat.le_mul_of_pos_right _ hr1
    have hrr : r * r ≤ Nat.log 2 N := Nat.sqrt_le (Nat.log 2 N)
    have hmul : 2 * k * c * r ≤ r * r := Nat.mul_le_mul_right r (by omega)
    calc c * (r + 1) * k = k * c * r + k * c := by ring
      _ ≤ k * c * r + k * c * r := Nat.add_le_add_left hkc _
      _ = 2 * k * c * r := by ring
      _ ≤ r * r := hmul
      _ ≤ Nat.log 2 N := hrr
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right two_pos hexp).trans (Nat.pow_log_le_self 2 hNpos.ne')

private theorem polynomiallyBounded_sqrtLogBound (c : ℕ) :
    PolynomiallyBounded fun N => 2 ^ (c * (Nat.sqrt (Nat.log 2 N) + 1)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_pow_le_sqrtLogBound c 1)
  let B : ℕ := (Finset.range N₀).sup fun N => 2 ^ (c * (Nat.sqrt (Nat.log 2 N) + 1))
  refine (PolynomiallyBounded.id.add (.const B)).mono_of_le fun N => ?_
  by_cases hN : N₀ ≤ N
  · simpa only [pow_one] using (hN₀ N hN).trans (Nat.le_add_right N B)
  · exact (le_sup (f := fun M => 2 ^ (c * (Nat.sqrt (Nat.log 2 M) + 1)))
      (mem_range.2 (not_le.1 hN))).trans (Nat.le_add_left B N)

/-- Every language in `PWithSqrtLogAdvice c` lies in `P/poly`. -/
theorem PWithSqrtLogAdvice_subset_PPoly (c : ℕ) : PWithSqrtLogAdvice c ⊆ PPoly :=
  fun _ hL => PWithAdvice_subset_PPoly (polynomiallyBounded_sqrtLogBound c) hL

/-- Every language in `SubpolyDepthTwoAC0 c` lies in `AC⁰`. -/
theorem SubpolyDepthTwoAC0_subset_AC0 (c : ℕ) : SubpolyDepthTwoAC0 c ⊆ AC0 := by
  rintro L hL
  refine ConstDepth.mem_iff.2 ⟨2, _, polynomiallyBounded_sqrtLogBound c, fun N => ?_⟩
  obtain ⟨D, hDc, hDd, hDs, -⟩ := hL N
  exact ⟨D, hDc, hDd, hDs⟩

/-! ### Disjunction complexity and exponential-weights one-sided game -/

/-- Exponential bound `(8 * b + 1) ^ (16 * b) ≤ 8 * (8 * b) ^ (16 * b)` for `1 ≤ b`, using
`(1 + 1 / (8 b)) ^ (16 b) ≤ e ^ 2 < 8`. -/
private theorem succ_pow_sixteen_le {b : ℕ} (hb : 1 ≤ b) :
    (8 * b + 1) ^ (16 * b) ≤ 8 * (8 * b) ^ (16 * b) := by
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.2 hb
  have h1 : (8 * b + 1 : ℝ) / (8 * b) ≤ Real.exp (1 / (8 * b : ℝ)) := by
    have : (8 * b + 1 : ℝ) / (8 * b) = 1 / (8 * b : ℝ) + 1 := by
      field_simp
      ring
    rw [this]
    exact Real.add_one_le_exp _
  have h16 := pow_le_pow_left₀ (by positivity) h1 (16 * b)
  have h2 : Real.exp 1 ^ 2 ≤ (8 : ℝ) := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hmul : ((16 * b : ℕ) : ℝ) * (1 / (8 * (b : ℝ))) = 2 := by
    push_cast
    field_simp
    ring
  suffices ((8 * b + 1 : ℝ)) ^ (16 * b) ≤ 8 * (8 * b : ℝ) ^ (16 * b) by exact_mod_cast this
  real_log [h16, h2]

private theorem exists_missed_positive_input {n m : ℕ} {f : BooleanFunction n}
    {F : Finset (BooleanFunction n)} (hF_le : ∀ g ∈ F, ∀ x, g x = true → f x = true)
    (hncover : ∀ g : Fin m → BooleanFunction n, (∀ i, g i ∈ F) →
      (fun x => decide (∃ i, g i x = true)) ≠ f)
    {t : Fin m → BooleanFunction n} (ht : ∀ i, t i ∈ F) :
    ∃ y : BitString n, f y = true ∧ ∀ i, t i y = false := by
  obtain ⟨y, hy⟩ := Function.ne_iff.mp (hncover t ht)
  cases hfy : f y
  · exfalso
    rw [hfy, ne_eq, Bool.eq_false_iff, not_not, decide_eq_true_iff] at hy
    obtain ⟨i, hi⟩ := hy
    exact Bool.false_ne_true (hfy.symm.trans (hF_le (t i) (ht i) y hi))
  · rw [hfy, ne_eq, decide_eq_true_eq, not_exists] at hy
    exact ⟨y, hfy, fun i => Bool.eq_false_iff.2 (hy i)⟩

private theorem sum_prod_biUnion_piFinset_le {α β : Type*} [DecidableEq β]
    {m : ℕ} (P : Finset α) (B : α → Finset β) (w : β → ℕ) :
    ∑ t ∈ P.biUnion (fun y => Fintype.piFinset fun _ : Fin m => B y), ∏ i : Fin m, w (t i) ≤
      ∑ y ∈ P, (∑ g ∈ B y, w g) ^ m := by
  classical
  have hprod_sum : ∀ S : Finset β,
      ∑ t ∈ (Fintype.piFinset fun _ : Fin m => S), ∏ i : Fin m, w (t i) = (∑ g ∈ S, w g) ^ m := by
    intro S
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      (Finset.prod_univ_sum (t := fun _ : Fin m => S) (f := fun _ g => w g)).symm
  refine le_trans ?_ (sum_congr rfl fun y _ => hprod_sum (B y)).le
  induction P using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have hunion := sum_union_inter
      (s₁ := Fintype.piFinset fun _ : Fin m => B a)
      (s₂ := s.biUnion fun y => Fintype.piFinset fun _ : Fin m => B y)
      (f := fun t => ∏ i : Fin m, w (t i))
    omega

/-- One weighted averaging step of the one-sided game: if no `8 b (n + 1)` functions in `F` cover
the positive inputs of `f`, then for any weight function `w : BooleanFunction n → ℕ` with positive
total weight on `F`, some positive input `y` of `f` has `8 b` times the weight of the functions in
`F` accepting `y` bounded by the total weight. -/
private theorem exists_low_weight_input {n b : ℕ} (hb : 1 ≤ b) {f : BooleanFunction n}
    {F : Finset (BooleanFunction n)} (hF_le : ∀ g ∈ F, ∀ x, g x = true → f x = true)
    (hncover : ∀ g : Fin (8 * b * (n + 1)) → BooleanFunction n, (∀ i, g i ∈ F) →
      (fun x => decide (∃ i, g i x = true)) ≠ f)
    (w : BooleanFunction n → ℕ) (hΦ : 0 < ∑ g ∈ F, w g) :
    ∃ y : BitString n, f y = true ∧ 8 * b * (∑ g ∈ F with g y = true, w g) ≤ ∑ g ∈ F, w g := by
  classical
  by_contra! hall
  set m := 8 * b * (n + 1)
  set Φ := ∑ g ∈ F, w g
  have hm_pos : 0 < m := by positivity
  obtain ⟨g₀, hg₀, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hΦ.ne'
  obtain ⟨y₀, hy₀, -⟩ :=
    exists_missed_positive_input hF_le hncover (t := fun _ => g₀) fun _ => hg₀
  set Pos : Finset (BitString n) := univ.filter fun y => f y = true
  have hPos_ne : Pos.Nonempty := ⟨y₀, mem_filter.2 ⟨mem_univ _, hy₀⟩⟩
  set B : BitString n → Finset (BooleanFunction n) := fun y => F.filter fun g => g y = false
  have hB_lt : ∀ y ∈ Pos, 8 * b * (∑ g ∈ B y, w g) < (8 * b - 1) * Φ := by
    intro y hy
    have hgt := hall y (mem_filter.1 hy).2
    have hpart : (∑ g ∈ F with g y = true, w g) + (∑ g ∈ B y, w g) = Φ := by
      simpa only [B, Bool.not_eq_true] using sum_filter_add_sum_filter_not F (fun g => g y = true) w
    have hsub : (8 * b - 1) * Φ + Φ = 8 * b * Φ := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    have hmul : 8 * b * (∑ g ∈ F with g y = true, w g) + 8 * b * (∑ g ∈ B y, w g) = 8 * b * Φ := by
      rw [← mul_add, hpart]
    omega
  set Ω := Fintype.piFinset fun _ : Fin m => F
  have hcover : Ω ⊆ Pos.biUnion fun y => Fintype.piFinset fun _ : Fin m => B y := by
    intro t ht
    have htF := Fintype.mem_piFinset.1 ht
    obtain ⟨y, hfy, hty⟩ := exists_missed_positive_input hF_le hncover htF
    exact mem_biUnion.2 ⟨y, mem_filter.2 ⟨mem_univ _, hfy⟩,
      Fintype.mem_piFinset.2 fun i => mem_filter.2 ⟨htF i, hty i⟩⟩
  have hΦ_pow : Φ ^ m = ∑ t ∈ Ω, ∏ i : Fin m, w (t i) := by
    simpa only [Ω, prod_const, card_univ, Fintype.card_fin] using
      Finset.prod_univ_sum (t := fun _ : Fin m => F) (f := fun _ g => w g)
  have hsum_le : Φ ^ m ≤ ∑ y ∈ Pos, (∑ g ∈ B y, w g) ^ m :=
    hΦ_pow.le.trans ((sum_le_sum_of_subset hcover).trans (sum_prod_biUnion_piFinset_le Pos B w))
  have hscaled : (8 * b) ^ m * Φ ^ m < #Pos * ((8 * b - 1) ^ m * Φ ^ m) :=
    calc (8 * b) ^ m * Φ ^ m
        ≤ (8 * b) ^ m * ∑ y ∈ Pos, (∑ g ∈ B y, w g) ^ m := Nat.mul_le_mul_left _ hsum_le
      _ = ∑ y ∈ Pos, (8 * b * ∑ g ∈ B y, w g) ^ m := by
          rw [mul_sum]
          exact sum_congr rfl fun _ _ => (mul_pow _ _ _).symm
      _ < ∑ _y ∈ Pos, ((8 * b - 1) * Φ) ^ m :=
          sum_lt_sum_of_nonempty hPos_ne fun y hy => Nat.pow_lt_pow_left (hB_lt y hy) hm_pos.ne'
      _ = #Pos * ((8 * b - 1) ^ m * Φ ^ m) := by
          rw [sum_const, smul_eq_mul, mul_pow]
  have hcard : #Pos ≤ 2 ^ n :=
    (card_filter_le _ _).trans_eq (by simp only [card_univ, BitString.card])
  have hpow : 2 ^ n * (8 * b - 1) ^ m ≤ (8 * b) ^ m := by
    have hstep := Nat.pow_le_pow_left (Nat.two_mul_pred_pow_le (by omega : 1 ≤ 8 * b)) (n + 1)
    rw [mul_pow, ← pow_mul, ← pow_mul] at hstep
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (Nat.le_succ n))) hstep
  have hcontra : #Pos * ((8 * b - 1) ^ m * Φ ^ m) ≤ (8 * b) ^ m * Φ ^ m :=
    calc #Pos * ((8 * b - 1) ^ m * Φ ^ m)
        ≤ 2 ^ n * ((8 * b - 1) ^ m * Φ ^ m) := Nat.mul_le_mul_right _ hcard
      _ = (2 ^ n * (8 * b - 1) ^ m) * Φ ^ m := (mul_assoc _ _ _).symm
      _ ≤ (8 * b) ^ m * Φ ^ m := Nat.mul_le_mul_right _ hpow
  omega

/-- Exponential-weights list construction: iterate `exists_low_weight_input` `k` times to build a
length-`k` list of positive inputs of `f` with controlled potential. -/
private theorem exists_exponential_weights_list {n b : ℕ} (hb : 1 ≤ b) {f : BooleanFunction n}
    {F : Finset (BooleanFunction n)} (hF_ne : F.Nonempty)
    (hF_le : ∀ g ∈ F, ∀ x, g x = true → f x = true)
    (hncover : ∀ g : Fin (8 * b * (n + 1)) → BooleanFunction n, (∀ i, g i ∈ F) →
      (fun x => decide (∃ i, g i x = true)) ≠ f) (k : ℕ) :
    ∃ L : List (BitString n), L.length = k ∧ (∀ y ∈ L, f y = true) ∧
      (8 * b) ^ k * (∑ g ∈ F, 2 ^ L.countP (fun y => g y)) ≤ (8 * b + 1) ^ k * #F := by
  classical
  induction k with
  | zero =>
    refine ⟨[], rfl, fun _ h => (List.not_mem_nil h).elim, ?_⟩
    simp only [pow_zero, one_mul, List.countP_nil, sum_const, smul_eq_mul, mul_one, le_rfl]
  | succ k ih =>
    obtain ⟨L, hlen, hpos, hpot⟩ := ih
    set w : BooleanFunction n → ℕ := fun g => 2 ^ L.countP (fun y => g y)
    have hΦ : 0 < ∑ g ∈ F, w g := by
      obtain ⟨g₀, hg₀⟩ := hF_ne
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨g₀, hg₀, Nat.two_pow_pos _⟩
    obtain ⟨y, hfy, hyw⟩ := exists_low_weight_input hb hF_le hncover w hΦ
    refine ⟨y :: L, by simp only [List.length_cons, hlen], List.forall_mem_cons.2 ⟨hfy, hpos⟩, ?_⟩
    have hnew : ∑ g ∈ F, 2 ^ (y :: L).countP (fun z => g z) =
        (∑ g ∈ F, w g) + ∑ g ∈ F with g y = true, w g := by
      rw [sum_filter, ← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [List.countP_cons]
      cases g y
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        rfl
      · simp only [↓reduceIte, pow_succ]
        exact mul_two (w g)
    calc (8 * b) ^ (k + 1) * ∑ g ∈ F, 2 ^ (y :: L).countP (fun z => g z)
        = (8 * b) ^ k * (8 * b * ((∑ g ∈ F, w g) + ∑ g ∈ F with g y = true, w g)) := by
          rw [hnew, pow_succ]
          ring
      _ ≤ (8 * b) ^ k * ((8 * b + 1) * ∑ g ∈ F, w g) :=
          Nat.mul_le_mul_left _ (by linarith)
      _ = (8 * b + 1) * ((8 * b) ^ k * ∑ g ∈ F, w g) := by ring
      _ ≤ (8 * b + 1) * ((8 * b + 1) ^ k * #F) := Nat.mul_le_mul_left _ hpot
      _ = (8 * b + 1) ^ (k + 1) * #F := by
          rw [pow_succ]
          ring

private theorem countP_ofFn_eq_card_filter {n k : ℕ} (g : BooleanFunction n)
    (Z : Fin k → BitString n) :
    (List.ofFn Z).countP (fun y => g y) = #{t : Fin k | g (Z t) = true} := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, card_filter, card_filter, Fin.sum_univ_succ]
    cases g (Z 0)
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
    · simp only [↓reduceIte]
      omega

/-- **One-sided circuit-input game dichotomy** [ChapmanWilliams2015]: given a family `F` of at most
`2 ^ M` Boolean functions bounded above by `f`, and `b ≥ 1`, either `8 b (n + 1)` functions in `F`
have pointwise disjunction `f`, or `f` is not identically `false` and there is a tuple `Y` of
`T = 16 b (M + 1)` positive inputs of `f` on which every `g ∈ F` evaluates to `true` at most
`4 (M + 1)` times (so `4 b` times its hit count is at most `T`). -/
private theorem exists_or_cover_or_fooling_tuple {n M b : ℕ} (hb : 1 ≤ b) {f : BooleanFunction n}
    (hf_ne : ∃ y, f y = true) {F : Finset (BooleanFunction n)}
    (hF_le : ∀ g ∈ F, ∀ x, g x = true → f x = true) (hF_card : #F ≤ 2 ^ M) :
    (∃ g : Fin (8 * b * (n + 1)) → BooleanFunction n, (∀ i, g i ∈ F) ∧
      (fun x => decide (∃ i, g i x = true)) = f) ∨
    (∃ Y : Fin (16 * b * (M + 1)) → BitString n, (∀ t, f (Y t) = true) ∧
      ∀ g ∈ F, 4 * b * #{t : Fin (16 * b * (M + 1)) | g (Y t) = true} ≤ 16 * b * (M + 1)) := by
  classical
  by_cases hcover : ∃ g : Fin (8 * b * (n + 1)) → BooleanFunction n, (∀ i, g i ∈ F) ∧
      (fun x => decide (∃ i, g i x = true)) = f
  · exact Or.inl hcover
  right
  push Not at hcover
  rcases F.eq_empty_or_nonempty with rfl | hF_ne
  · obtain ⟨y₀, hy₀⟩ := hf_ne
    exact ⟨fun _ => y₀, fun _ => hy₀, fun _ hg => (notMem_empty _ hg).elim⟩
  set T := 16 * b * (M + 1)
  obtain ⟨L, hlen, hpos, hpot⟩ := exists_exponential_weights_list hb hF_ne hF_le hcover T
  let Y : Fin T → BitString n := fun t => L[t.val]'(t.isLt.trans_eq hlen.symm)
  refine ⟨Y, fun t => hpos _ (List.getElem_mem _), fun g hg => ?_⟩
  set c := #{t : Fin T | g (Y t) = true}
  have hc_eq : L.countP (fun y => g y) = c := by
    have hofFn : List.ofFn Y = L :=
      List.ext_getElem (by simp only [List.length_ofFn, hlen]) fun i h₁ _ => List.getElem_ofFn h₁
    rw [← hofFn, countP_ofFn_eq_card_filter]
  have hle_sum : 2 ^ c ≤ ∑ g' ∈ F, 2 ^ L.countP (fun y => g' y) := by
    rw [← hc_eq]
    exact single_le_sum (f := fun g' => 2 ^ L.countP (fun y => g' y)) (fun _ _ => Nat.zero_le _) hg
  have hsingle : (8 * b) ^ T * 2 ^ c ≤ (8 * b + 1) ^ T * 2 ^ M :=
    calc (8 * b) ^ T * 2 ^ c
        ≤ (8 * b) ^ T * ∑ g' ∈ F, 2 ^ L.countP (fun y => g' y) :=
          Nat.mul_le_mul_left _ hle_sum
      _ ≤ (8 * b + 1) ^ T * #F := hpot
      _ ≤ (8 * b + 1) ^ T * 2 ^ M := Nat.mul_le_mul_left _ hF_card
  have hexp : (8 * b + 1) ^ T * 2 ^ M < (8 * b) ^ T * 2 ^ (4 * (M + 1)) := by
    have hstep := Nat.pow_le_pow_left (succ_pow_sixteen_le hb) (M + 1)
    rw [mul_pow, ← pow_mul, ← pow_mul] at hstep
    calc (8 * b + 1) ^ T * 2 ^ M
        ≤ (8 ^ (M + 1) * (8 * b) ^ T) * 2 ^ M := Nat.mul_le_mul_right _ hstep
      _ = (8 * b) ^ T * (2 ^ (3 * (M + 1) + M)) := by
          rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul, pow_add]
          ring
      _ < (8 * b) ^ T * 2 ^ (4 * (M + 1)) :=
          Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right one_lt_two (by omega))
            (pow_pos (by omega) T)
  have hpow_lt : 2 ^ c < 2 ^ (4 * (M + 1)) :=
    Nat.lt_of_mul_lt_mul_left (hsingle.trans_lt hexp)
  have hc_lt : c < 4 * (M + 1) :=
    (Nat.pow_lt_pow_iff_right one_lt_two).1 hpow_lt
  change 4 * b * c ≤ 16 * b * (M + 1)
  nlinarith

/-! ### Depth-two monotone CNF truth-table distinguisher -/

/-- A depth-two monotone CNF circuit over `Unbounded.signature` on `2 ^ n`-bit truth tables: the
conjunction of `K` disjunctions, each reading `b` prescribed input entries of the truth table. -/
private def monotoneCNFCircuit {n K b : ℕ} (idx : Fin K → Fin b → BitString n) :
    Circuit Unbounded.signature (2 ^ n) 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (.and K) id).comp
    (Circuit.pi fun j : Fin K =>
      Circuit.oneGate (σ := Unbounded.signature) (.or b) fun r => BitString.equivFin n (idx j r))

/-- `monotoneCNFCircuit idx` computes the truth-table test of
`{h | ∀ j, ∃ r, h (idx j r) = true}`. -/
private theorem computes_monotoneCNFCircuit {n K b : ℕ} (idx : Fin K → Fin b → BitString n) :
    (monotoneCNFCircuit idx).Computes Unbounded.interpretation
      (single (truthTableTest {h : BooleanFunction n | ∀ j, ∃ r, h (idx j r) = true})) := by
  intro T
  funext o
  rw [Subsingleton.elim o 0]
  simp only [monotoneCNFCircuit, circuit_simps, Unbounded.interpretation_and,
    Unbounded.interpretation_or, id_eq, single_apply]
  rw [Bool.eq_iff_iff, decide_eq_true_iff, truthTableTest_eq_true_iff, Set.mem_ofPred_eq]
  refine forall_congr' fun j => ?_
  rw [decide_eq_true_iff]
  rfl

/-- `monotoneCNFCircuit idx` has `K + 1` gates. -/
private theorem size_monotoneCNFCircuit {n K b : ℕ} (idx : Fin K → Fin b → BitString n) :
    (monotoneCNFCircuit idx).size = K + 1 := by
  simp only [monotoneCNFCircuit, circuit_simps, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]

/-- `monotoneCNFCircuit idx` has depth at most `2`. -/
private theorem depth_monotoneCNFCircuit_le {n K b : ℕ} (idx : Fin K → Fin b → BitString n) :
    (monotoneCNFCircuit idx).depth ≤ 2 := by
  circuit_bound [monotoneCNFCircuit]

/-- `monotoneCNFCircuit idx` has total wire count `K * b + K`. -/
private theorem totalFanIn_monotoneCNFCircuit {n K b : ℕ} (idx : Fin K → Fin b → BitString n) :
    (monotoneCNFCircuit idx).totalFanIn = K * b + K := by
  simp only [monotoneCNFCircuit, Circuit.totalFanIn_comp, Circuit.totalFanIn_pi,
    Circuit.totalFanIn_oneGate, Unbounded.signature, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- Functions evaluating a single coordinate `i : Fin m` into a predicate `P` number
`#{a : α | P a} * |α| ^ (m - 1)`. -/
private theorem card_filter_apply_eq {m : ℕ} {α : Type*} [Fintype α] (i : Fin m)
    (P : α → Prop) [DecidablePred P] :
    #{τ : Fin m → α | P (τ i)} = #{a : α | P a} * (Fintype.card α) ^ (m - 1) := by
  classical
  have hset : (univ.filter fun τ : Fin m → α => P (τ i)) =
      Fintype.piFinset fun j : Fin m => if j = i then univ.filter P else univ := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    refine ⟨fun h j => ?_, fun h => by
      simpa only [↓reduceIte, mem_filter, mem_univ, true_and] using h i⟩
    split_ifs with hj
    · exact mem_filter.2 ⟨mem_univ _, hj ▸ h⟩
    · exact mem_univ _
  rw [hset, Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ i)]
  simp only [↓reduceIte]
  congr 1
  have hrest : ∏ x ∈ univ.erase i, #(if x = i then univ.filter P else univ) =
      ∏ _x ∈ univ.erase i, Fintype.card α :=
    prod_congr rfl fun x hx => by simp only [ne_of_mem_erase hx, ↓reduceIte, card_univ]
  rw [hrest, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

/-- Schedule acceptance bound against a single low-weight function: if `4 b` times the hit count
of `g` on `Y` is at most `T`, then `4 ^ K` times the number of schedules `ω : Fin K → Fin b → Fin T`
whose monotone CNF accepts `g` is at most `(T ^ b) ^ K`. -/
private theorem mul_card_acc_le_of_light {n K b T : ℕ} (hb1 : 1 ≤ b) (Y : Fin T → BitString n)
    {g : BooleanFunction n} (hg : 4 * b * #{t : Fin T | g (Y t) = true} ≤ T) :
    4 ^ K * #{ω : Fin K → Fin b → Fin T | ∀ j : Fin K, ∃ r : Fin b, g (Y (ω j r)) = true} ≤
      (T ^ b) ^ K := by
  classical
  set Cl := (univ : Finset (Fin b → Fin T)).filter fun τ => ∃ r : Fin b, g (Y (τ r)) = true
  have hcl_sub : Cl ⊆ univ.biUnion fun r : Fin b =>
      univ.filter fun τ : Fin b → Fin T => g (Y (τ r)) = true :=
    fun τ hτ => let ⟨r, hr⟩ := (mem_filter.1 hτ).2;
      mem_biUnion.2 ⟨r, mem_univ r, mem_filter.2 ⟨mem_univ τ, hr⟩⟩
  have hcl_le : 4 * #Cl ≤ T ^ b :=
    calc 4 * #Cl
        ≤ 4 * ∑ r : Fin b, #{τ : Fin b → Fin T | g (Y (τ r)) = true} :=
          Nat.mul_le_mul_left 4 ((card_le_card hcl_sub).trans card_biUnion_le)
      _ = 4 * (b * (#{t : Fin T | g (Y t) = true} * T ^ (b - 1))) := by
          congr 1
          rw [sum_congr rfl fun r _ => card_filter_apply_eq r (fun t => g (Y t) = true),
            Fintype.card_fin, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      _ = (4 * b * #{t : Fin T | g (Y t) = true}) * T ^ (b - 1) := by ring
      _ ≤ T * T ^ (b - 1) := Nat.mul_le_mul_right _ hg
      _ = T ^ b := by rw [← pow_succ', Nat.sub_add_cancel hb1]
  have hprod : (univ.filter fun ω : Fin K → Fin b → Fin T =>
      ∀ j : Fin K, ∃ r : Fin b, g (Y (ω j r)) = true) = Fintype.piFinset fun _ : Fin K => Cl := by
    ext ω
    simp only [Cl, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  rw [hprod, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, ← mul_pow]
  exact Nat.pow_le_pow_left hcl_le K

/-- Schedule acceptance lower bound for a heavy function: if `T ≤ 2 * #{t | h (Y t) = true}` and
`4 K ≤ 2 ^ b` with `1 ≤ K`, at least three quarters of all schedules `ω : Fin K → Fin b → Fin T`
make the monotone CNF accept `h`. -/
private theorem three_mul_le_four_mul_card_acc_of_heavy {n K b T : ℕ} (hK1 : 1 ≤ K)
    (h4K : 4 * K ≤ 2 ^ b) (Y : Fin T → BitString n) {h : BooleanFunction n}
    (hhT : T ≤ 2 * #{t : Fin T | h (Y t) = true}) :
    3 * (T ^ b) ^ K ≤
      4 * #{ω : Fin K → Fin b → Fin T | ∀ j : Fin K, ∃ r : Fin b, h (Y (ω j r)) = true} := by
  classical
  have hmiss_t : 2 * #{t : Fin T | h (Y t) = false} ≤ T := by
    have hsum : #{t : Fin T | h (Y t) = true} + #{t : Fin T | h (Y t) = false} = T := by
      simpa only [Bool.not_eq_true, card_univ, Fintype.card_fin] using
        card_filter_add_card_filter_not (s := (univ : Finset (Fin T))) (fun t => h (Y t) = true)
    omega
  let FailCl := (univ : Finset (Fin b → Fin T)).filter fun τ => ∀ r : Fin b, h (Y (τ r)) = false
  have hfail_cl : 4 * K * #FailCl ≤ T ^ b := by
    have hpi : FailCl = Fintype.piFinset fun _ : Fin b =>
        (univ : Finset (Fin T)).filter fun t => h (Y t) = false := by
      ext τ
      simp only [FailCl, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    calc 4 * K * #{t : Fin T | h (Y t) = false} ^ b
        ≤ 2 ^ b * #{t : Fin T | h (Y t) = false} ^ b := Nat.mul_le_mul_right _ h4K
      _ = (2 * #{t : Fin T | h (Y t) = false}) ^ b := (mul_pow _ _ _).symm
      _ ≤ T ^ b := Nat.pow_le_pow_left hmiss_t b
  let acc (ω : Fin K → Fin b → Fin T) : Prop := ∀ j : Fin K, ∃ r : Fin b, h (Y (ω j r)) = true
  have hrej_sub : (univ.filter fun ω => ¬ acc ω) ⊆ univ.biUnion fun j : Fin K =>
      univ.filter fun ω : Fin K → Fin b → Fin T => ω j ∈ FailCl := by
    intro ω hω
    have hna := (mem_filter.1 hω).2
    simp only [acc, not_forall, not_exists, Bool.not_eq_true] at hna
    obtain ⟨j, hj⟩ := hna
    exact mem_biUnion.2 ⟨j, mem_univ j, mem_filter.2 ⟨mem_univ ω, mem_filter.2 ⟨mem_univ _, hj⟩⟩⟩
  have hcard_cl : Fintype.card (Fin b → Fin T) = T ^ b := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hstep_sum : ∑ j : Fin K, #{ω : Fin K → Fin b → Fin T | ω j ∈ FailCl} =
      K * (#FailCl * (T ^ b) ^ (K - 1)) := by
    have hcongr : ∀ j : Fin K, #{ω : Fin K → Fin b → Fin T | ω j ∈ FailCl} =
        #FailCl * (T ^ b) ^ (K - 1) := fun j => by
      rw [card_filter_apply_eq j (fun τ => τ ∈ FailCl), hcard_cl, filter_mem_eq_inter, univ_inter]
    rw [sum_congr rfl fun j _ => hcongr j, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hrej_le : 4 * #{ω : Fin K → Fin b → Fin T | ¬ acc ω} ≤ (T ^ b) ^ K :=
    calc 4 * #{ω : Fin K → Fin b → Fin T | ¬ acc ω}
        ≤ 4 * ∑ j : Fin K, #{ω : Fin K → Fin b → Fin T | ω j ∈ FailCl} :=
          Nat.mul_le_mul_left 4 ((card_le_card hrej_sub).trans card_biUnion_le)
      _ = (4 * K * #FailCl) * (T ^ b) ^ (K - 1) := by
          rw [hstep_sum]
          ring
      _ ≤ T ^ b * (T ^ b) ^ (K - 1) := Nat.mul_le_mul_right _ hfail_cl
      _ = (T ^ b) ^ K := by rw [← pow_succ', Nat.sub_add_cancel hK1]
  have hpart : #{ω : Fin K → Fin b → Fin T | acc ω} + #{ω : Fin K → Fin b → Fin T | ¬ acc ω} =
      (T ^ b) ^ K := by
    simpa only [card_univ, Fintype.card_fun, hcard_cl, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := (univ : Finset (Fin K → Fin b → Fin T))) acc
  change 3 * (T ^ b) ^ K ≤ 4 * #{ω : Fin K → Fin b → Fin T | acc ω}
  omega

/-- By complementation `h ↦ !h`, at least half of all Boolean functions on `n` inputs evaluate to
`true` on at least half of the entries of any tuple `Y : Fin T → BitString n`. -/
private theorem two_pow_le_two_mul_card_heavy {n T : ℕ} (Y : Fin T → BitString n) :
    2 ^ 2 ^ n ≤ 2 * #{h : BooleanFunction n | T ≤ 2 * #{t : Fin T | h (Y t) = true}} := by
  classical
  let Heavy := (univ : Finset (BooleanFunction n)).filter
    fun h => T ≤ 2 * #{t : Fin T | h (Y t) = true}
  let Light := (univ : Finset (BooleanFunction n)).filter
    fun h => ¬ T ≤ 2 * #{t : Fin T | h (Y t) = true}
  have hpart : #Heavy + #Light = 2 ^ 2 ^ n := by
    simpa only [Heavy, Light, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      using card_filter_add_card_filter_not (s := (univ : Finset (BooleanFunction n)))
        (fun h => T ≤ 2 * #{t : Fin T | h (Y t) = true})
  have hinj : #Light ≤ #Heavy := by
    refine card_le_card_of_injOn (fun h x => !h x) (fun h hh => ?_) fun h₁ _ h₂ _ heq =>
      funext fun x => Bool.not_inj (congrFun heq x)
    have hlt : 2 * #{t : Fin T | h (Y t) = true} < T := not_le.1 (mem_filter.1 hh).2
    have hcomp : #{t : Fin T | h (Y t) = true} + #{t : Fin T | (!h (Y t)) = true} = T := by
      simpa only [Bool.not_eq_true, Bool.not_eq_true', card_univ, Fintype.card_fin] using
        card_filter_add_card_filter_not (s := (univ : Finset (Fin T))) (fun t => h (Y t) = true)
    change (fun x => !h x) ∈ Heavy
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    dsimp only
    omega
  change 2 ^ 2 ^ n ≤ 2 * #Heavy
  omega

/-- Union bound over `F`: at most a `1 / 64` fraction of schedules accept any function in `F`. -/
private theorem card_bad_schedules_le {n M b T : ℕ} (hb1 : 1 ≤ b)
    {F : Finset (BooleanFunction n)} (hF_card : #F ≤ 2 ^ M) (Y : Fin T → BitString n)
    (hYF : ∀ g ∈ F, 4 * b * #{t : Fin T | g (Y t) = true} ≤ T) :
    64 * #{ω : Fin (M + 3) → Fin b → Fin T |
      ∃ g ∈ F, ∀ j : Fin (M + 3), ∃ r : Fin b, g (Y (ω j r)) = true} ≤ (T ^ b) ^ (M + 3) := by
  classical
  let K := M + 3
  let Ω : Finset (Fin K → Fin b → Fin T) := univ
  let acc (ω : Fin K → Fin b → Fin T) (h : BooleanFunction n) : Prop :=
    ∀ j : Fin K, ∃ r : Fin b, h (Y (ω j r)) = true
  let Bad := Ω.filter fun ω => ∃ g ∈ F, acc ω g
  have hsub : Bad ⊆ F.biUnion fun g => Ω.filter fun ω => acc ω g := by
    intro ω hω
    obtain ⟨g, hg, hacc⟩ := (mem_filter.1 hω).2
    exact mem_biUnion.2 ⟨g, hg, mem_filter.2 ⟨mem_univ ω, hacc⟩⟩
  have h4K_mul : 4 ^ K * (64 * #Bad) ≤ 4 ^ K * (T ^ b) ^ K :=
    calc 4 ^ K * (64 * #Bad)
        ≤ 4 ^ K * (64 * ∑ g ∈ F, #{ω ∈ Ω | acc ω g}) :=
          Nat.mul_le_mul_left _
            (Nat.mul_le_mul_left 64 ((card_le_card hsub).trans card_biUnion_le))
      _ = 64 * ∑ g ∈ F, 4 ^ K * #{ω ∈ Ω | acc ω g} := by rw [mul_left_comm, mul_sum]
      _ ≤ 64 * ∑ _g ∈ F, (T ^ b) ^ K :=
          Nat.mul_le_mul_left 64 (sum_le_sum fun g hg =>
            mul_card_acc_le_of_light hb1 Y (hYF g hg))
      _ = 64 * #F * (T ^ b) ^ K := by rw [sum_const, smul_eq_mul, mul_assoc]
      _ ≤ 64 * 2 ^ M * (T ^ b) ^ K :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hF_card)
      _ ≤ 4 ^ K * (T ^ b) ^ K := by
          refine Nat.mul_le_mul_right _ ?_
          calc 64 * 2 ^ M ≤ 64 * 4 ^ M :=
                Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (by decide) M)
            _ = 4 ^ K := by
                simp only [K, pow_add]
                ring
  exact Nat.le_of_mul_le_mul_left h4K_mul (pow_pos (by decide) K)

/-- Fubini double-counting lower bound: summed over all schedules `ω`, the number of accepted
Boolean functions is at least `(3 / 8) * 2 ^ 2 ^ n * (T ^ b) ^ K`. -/
private theorem sum_acc_schedules_ge {n K b T : ℕ} (hK1 : 1 ≤ K) (h4K : 4 * K ≤ 2 ^ b)
    (Y : Fin T → BitString n) :
    3 * 2 ^ 2 ^ n * (T ^ b) ^ K ≤
      8 * ∑ ω : Fin K → Fin b → Fin T,
        #{h : BooleanFunction n | ∀ j : Fin K, ∃ r : Fin b, h (Y (ω j r)) = true} := by
  classical
  let acc (ω : Fin K → Fin b → Fin T) (h : BooleanFunction n) : Prop :=
    ∀ j : Fin K, ∃ r : Fin b, h (Y (ω j r)) = true
  let Heavy := (univ : Finset (BooleanFunction n)).filter
    fun h => T ≤ 2 * #{t : Fin T | h (Y t) = true}
  have hFubini :
      ∑ ω : Fin K → Fin b → Fin T, #{h : BooleanFunction n | acc ω h} =
        ∑ h : BooleanFunction n, #{ω : Fin K → Fin b → Fin T | acc ω h} := by
    simp only [card_filter]
    exact sum_comm
  calc 3 * 2 ^ 2 ^ n * (T ^ b) ^ K
      ≤ 3 * (2 * #Heavy) * (T ^ b) ^ K :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 (two_pow_le_two_mul_card_heavy Y))
    _ = 2 * ∑ _h ∈ Heavy, 3 * (T ^ b) ^ K := by
        rw [sum_const, smul_eq_mul]
        ring
    _ ≤ 2 * ∑ h ∈ Heavy, 4 * #{ω : Fin K → Fin b → Fin T | acc ω h} :=
        Nat.mul_le_mul_left 2 (sum_le_sum fun h hh =>
          three_mul_le_four_mul_card_acc_of_heavy hK1 h4K Y (mem_filter.1 hh).2)
    _ = 8 * ∑ h ∈ Heavy, #{ω : Fin K → Fin b → Fin T | acc ω h} := by
        rw [← mul_sum]
        ring
    _ ≤ 8 * ∑ h : BooleanFunction n, #{ω : Fin K → Fin b → Fin T | acc ω h} :=
        Nat.mul_le_mul_left 8 (sum_le_sum_of_subset (subset_univ Heavy))
    _ = 8 * ∑ ω : Fin K → Fin b → Fin T, #{h : BooleanFunction n | acc ω h} := by rw [hFubini]

/-- From a fooling tuple `Y` on which `f` is always `true` and every `g ∈ F` (`#F ≤ 2 ^ M`) is
`true` on at most a `1 / (4 b)` fraction of entries, double counting produces a schedule
`idx : Fin (M + 3) → Fin b → BitString n` (with `b = ⌈log₂ (4 (M + 3))⌉`) whose coordinates all
satisfy `f (idx j r) = true` and whose depth-two monotone CNF property rejects every `g ∈ F` while
holding for at least a quarter of all Boolean functions on `n` inputs. -/
private theorem exists_monotoneCNF_schedule {n M T : ℕ} (hT : 0 < T) {f : BooleanFunction n}
    {F : Finset (BooleanFunction n)} (hF_card : #F ≤ 2 ^ M)
    (Y : Fin T → BitString n) (hYf : ∀ t, f (Y t) = true)
    (hYF : ∀ g ∈ F, 4 * Nat.clog 2 (4 * (M + 3)) * #{t : Fin T | g (Y t) = true} ≤ T) :
    ∃ idx : Fin (M + 3) → Fin (Nat.clog 2 (4 * (M + 3))) → BitString n,
      (∀ j r, f (idx j r) = true) ∧
      (∀ g ∈ F, ¬ ∀ j, ∃ r, g (idx j r) = true) ∧
      2 ^ 2 ^ n ≤ 4 * {h : BooleanFunction n | ∀ j, ∃ r, h (idx j r) = true}.ncard := by
  classical
  let K := M + 3
  let b := Nat.clog 2 (4 * K)
  have h4K : 4 * K ≤ 2 ^ b := Nat.le_pow_clog one_lt_two (4 * K)
  have hb1 : 1 ≤ b := by
    by_contra hb0
    have hz : b = 0 := by omega
    rw [hz, pow_zero] at h4K
    omega
  let Ω : Finset (Fin K → Fin b → Fin T) := univ
  let NΩ := (T ^ b) ^ K
  have hcardΩ : #Ω = NΩ := by
    simp only [Ω, NΩ, card_univ, Fintype.card_fun, Fintype.card_fin]
  have hNΩ_pos : 0 < NΩ := pow_pos (pow_pos hT b) K
  let acc (ω : Fin K → Fin b → Fin T) (h : BooleanFunction n) : Prop :=
    ∀ j : Fin K, ∃ r : Fin b, h (Y (ω j r)) = true
  let Bad := Ω.filter fun ω => ∃ g ∈ F, acc ω g
  have hBad_le : 64 * #Bad ≤ NΩ := card_bad_schedules_le hb1 hF_card Y hYF
  let Fcount (ω : Fin K → Fin b → Fin T) : ℕ := #{h : BooleanFunction n | acc ω h}
  have htotal : 3 * 2 ^ 2 ^ n * NΩ ≤ 8 * ∑ ω ∈ Ω, Fcount ω :=
    sum_acc_schedules_ge (by omega) h4K Y
  let Good := Ω \ Bad
  have hsplit : ∑ ω ∈ Good, Fcount ω + ∑ ω ∈ Bad, Fcount ω = ∑ ω ∈ Ω, Fcount ω :=
    sum_sdiff (filter_subset _ Ω)
  have hcard_bf : Fintype.card (BooleanFunction n) = 2 ^ 2 ^ n := by
    rw [Fintype.card_fun, Fintype.card_bool, BitString.card]
  have hbad_sum : 64 * ∑ ω ∈ Bad, Fcount ω ≤ 2 ^ 2 ^ n * NΩ :=
    calc 64 * ∑ ω ∈ Bad, Fcount ω
        ≤ 64 * ∑ _ω ∈ Bad, 2 ^ 2 ^ n := Nat.mul_le_mul_left 64 (sum_le_sum fun ω _ =>
            (card_filter_le _ _).trans_eq (by rw [card_univ, hcard_bf]))
      _ = 2 ^ 2 ^ n * (64 * #Bad) := by
          rw [sum_const, smul_eq_mul]
          ring
      _ ≤ 2 ^ 2 ^ n * NΩ := Nat.mul_le_mul_left _ hBad_le
  have hGood_ne : Good.Nonempty := by
    have hcard_sdiff : #Good = NΩ - #Bad := by
      rw [card_sdiff_of_subset (filter_subset _ Ω), hcardΩ]
    exact card_pos.1 (by omega)
  have hGood_le : #Good ≤ NΩ := (card_le_card sdiff_subset).trans_eq hcardΩ
  have hgood_sum : ∑ _ω ∈ Good, 2 ^ 2 ^ n ≤ ∑ ω ∈ Good, 4 * Fcount ω := by
    rw [sum_const, smul_eq_mul, ← mul_sum]
    have hle : #Good * 2 ^ 2 ^ n ≤ 2 ^ 2 ^ n * NΩ := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left _ hGood_le
    rw [mul_assoc 3] at htotal
    omega
  obtain ⟨ω, hωGood, hωLarge⟩ := exists_le_of_sum_le hGood_ne hgood_sum
  have hωNotBad : ¬ ∃ g ∈ F, acc ω g :=
    fun h => (mem_sdiff.1 hωGood).2 (mem_filter.2 ⟨mem_univ _, h⟩)
  push Not at hωNotBad
  let S : Set (BooleanFunction n) := {h | acc ω h}
  have hS_ncard : S.ncard = Fcount ω := by
    have hS_eq : S = ↑(univ.filter fun h : BooleanFunction n => acc ω h) := by
      ext h
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, S, Set.mem_ofPred_eq]
    rw [hS_eq, Set.ncard_coe_finset]
  exact ⟨fun j r => Y (ω j r), fun j r => hYf (ω j r), hωNotBad, hS_ncard ▸ hωLarge⟩

/-! ### Subpolynomial threshold selection, advice evaluation, and direct naturality -/

/-- The combined De Morgan gate budget needed to reject `s`-gate one-sided solvers via disjunction
covering at input length `n`. -/
private def coverBudget (n s : ℕ) : ℕ :=
  let M := computableFunctionsLogBound n s
  let b := Nat.clog 2 (4 * (M + 3))
  8 * b * (n + 1) * (s + 1) + 1

private theorem polynomiallyBounded_coverBudget {p : ℕ → ℕ} (hp : PolynomiallyBounded p) :
    PolynomiallyBounded fun n => coverBudget n (p n) := by
  have hbound : PolynomiallyBounded fun n =>
      8 * (4 * ((p n + 1) * (2 * (n + p n + 1) + 3) + 3)) * (n + 1) * (p n + 1) + 1 := by
    fun_prop
  refine hbound.mono_of_le fun n => ?_
  dsimp only [coverBudget]
  have hM := computableFunctionsLogBound_le_poly n (p n)
  have hb : Nat.clog 2 (4 * (computableFunctionsLogBound n (p n) + 3)) ≤
      4 * ((p n + 1) * (2 * (n + p n + 1) + 3) + 3) :=
    (Nat.clog_le_iff_le_pow one_lt_two).2
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)))
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_right (p n + 1) (Nat.mul_le_mul_right (n + 1) (Nat.mul_le_mul_left 8 hb))) 1

/-- Every polynomially bounded function is eventually at most `2 ^ Nat.sqrt n`. -/
private theorem eventually_le_two_pow_sqrt {p : ℕ → ℕ} (hp : PolynomiallyBounded p) :
    ∀ᶠ n in atTop, p n ≤ 2 ^ Nat.sqrt n := by
  obtain ⟨a, d, hle⟩ := polynomiallyBounded_iff_le.1 hp
  have hq : PolynomiallyBounded fun m => a * ((m + 1) ^ 2) ^ d := by fun_prop
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 hq.eventually_lt_two_pow
  refine (eventually_ge_atTop (M₀ * M₀)).mono fun n hn => ?_
  have hm : M₀ ≤ Nat.sqrt n := Nat.le_sqrt.2 hn
  have hns : n + 1 ≤ (Nat.sqrt n + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt n
    nlinarith
  calc p n ≤ a * (n + 1) ^ d := hle n
    _ ≤ a * ((Nat.sqrt n + 1) ^ 2) ^ d := Nat.mul_le_mul_left a (Nat.pow_le_pow_left hns d)
    _ ≤ 2 ^ Nat.sqrt n := (hM₀ (Nat.sqrt n) hm).le

private theorem succ_le_two_pow (r : ℕ) : r + 1 ≤ 2 ^ r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ]
    omega

private theorem sq_succ_le_two_pow_two_mul (r : ℕ) : (r + 1) ^ 2 ≤ 2 ^ (2 * r) := by
  calc (r + 1) ^ 2 ≤ (2 ^ r) ^ 2 := Nat.pow_le_pow_left (succ_le_two_pow r) 2
    _ = 2 ^ (2 * r) := by rw [← pow_mul, mul_comm]

/-- A concrete positive-supported depth-two monotone CNF witness at input length `n` and threshold
`s ≤ 2 ^ ⌊√n⌋`, with clause count at most `2 ^ (2 * ⌊√n⌋ + 5)` and width at most `2 * ⌊√n⌋ + 7`. -/
private structure SliceCNF (n : ℕ) (f : BooleanFunction n) (s : ℕ) where
  clauses : ℕ
  width : ℕ
  clauses_pos : 1 ≤ clauses
  width_pos : 1 ≤ width
  clauses_le : clauses ≤ 2 ^ (2 * Nat.sqrt n + 5)
  width_le : width ≤ 2 * Nat.sqrt n + 7
  idx : Fin clauses → Fin width → BitString n
  pos_idx : ∀ j r, f (idx j r) = true
  rejects : ∀ g : BooleanFunction n, complexity interpretation (single g) ≤ s →
    (∀ x, g x = true → f x = true) → ¬ ∀ j, ∃ r, g (idx j r) = true
  large : 2 ^ 2 ^ n ≤ 4 * {h : BooleanFunction n | ∀ j, ∃ r, h (idx j r) = true}.ncard

/-- At a single input length `n` and threshold `s ≤ 2 ^ ⌊√n⌋`, if `coverBudget n s` is strictly
below the De Morgan complexity of `f`, there exists a `SliceCNF n f s` witness. -/
private theorem exists_sliceCNF {n s : ℕ} (hs : s ≤ 2 ^ Nat.sqrt n) {f : BooleanFunction n}
    (hhard : coverBudget n s < complexity interpretation (single f)) :
    Nonempty (SliceCNF n f s) := by
  classical
  have hf_ne : ∃ y, f y = true := by
    by_contra! hfalse
    have hf0 : f = fun _ => false := funext fun y => Bool.eq_false_iff.2 (hfalse y)
    have hc : complexity interpretation (single f) ≤ 1 :=
      hf0 ▸ (Synthesis.const false).complexity_le
    dsimp only [coverBudget] at hhard
    omega
  set M := computableFunctionsLogBound n s
  set b := Nat.clog 2 (4 * (M + 3))
  have hb1 : 1 ≤ b := by
    have h : 4 * (M + 3) ≤ 2 ^ b := Nat.le_pow_clog one_lt_two (4 * (M + 3))
    by_contra hb0
    have hz : b = 0 := by omega
    rw [hz, pow_zero] at h
    omega
  set F := (computableFunctions n s).toFinite.toFinset.filter fun g =>
    ∀ x, g x = true → f x = true
  have hF_card : #F ≤ 2 ^ M := by
    refine (card_filter_le _ _).trans ?_
    rw [← Set.ncard_eq_toFinset_card _ (computableFunctions n s).toFinite]
    exact card_computableFunctions_le_two_pow n s
  rcases exists_or_cover_or_fooling_tuple hb1 hf_ne (fun g hg => (mem_filter.1 hg).2) hF_card with
    ⟨g, hgF, rfl⟩ | ⟨Y, hYf, hYF⟩
  · exfalso
    have heq : (fun x => decide (∃ i, g i x = true)) =
        fun x => decide (∃ i ∈ Finset.univ, g i x = true) :=
      funext fun _ => by simp
    have hle : complexity interpretation (single fun x => decide (∃ i, g i x = true)) ≤
        8 * b * (n + 1) * (s + 1) + 1 := by
      rw [heq]
      simpa only [card_univ, Fintype.card_fin] using
        complexity_decide_exists_mem_le Finset.univ g fun i _ =>
          mem_computableFunctions_iff_complexity_le.1
            ((Set.Finite.mem_toFinset _).1 (mem_filter.1 (hgF i)).1)
    exact hhard.not_ge hle
  · have hT : 0 < 16 * b * (M + 1) := by positivity
    obtain ⟨idx, hpos, hFS, hlarge⟩ := exists_monotoneCNF_schedule hT hF_card Y hYf hYF
    set r := Nat.sqrt n
    have hn1 : n + 1 ≤ 2 ^ (2 * r) :=
      (Nat.lt_succ_sqrt n |> fun h => by nlinarith : n + 1 ≤ (r + 1) ^ 2).trans
        (sq_succ_le_two_pow_two_mul r)
    have hs2r : s ≤ 2 ^ (2 * r) :=
      hs.trans (Nat.pow_le_pow_right two_pos (by omega))
    have hns : n + s + 1 ≤ 2 ^ (2 * r + 1) := by
      rw [pow_succ, mul_two]
      omega
    have hclog : Nat.clog 2 (n + s + 1) ≤ 2 * r + 1 :=
      (Nat.clog_le_iff_le_pow one_lt_two).2 hns
    have hK_le : M + 3 ≤ 2 ^ (2 * r + 5) := by
      have hs1 : s + 1 ≤ 2 ^ (r + 1) := by
        rw [pow_succ, mul_two]
        have := Nat.one_le_two_pow (n := r)
        omega
      have hfac : 2 * Nat.clog 2 (n + s + 1) + 3 ≤ 2 ^ (r + 3) := by
        have hr := succ_le_two_pow r
        rw [pow_add]
        norm_num
        omega
      have hM_le : M ≤ 2 ^ (2 * r + 4) := by
        calc M = (s + 1) * (2 * Nat.clog 2 (n + s + 1) + 3) := rfl
          _ ≤ 2 ^ (r + 1) * 2 ^ (r + 3) := Nat.mul_le_mul hs1 hfac
          _ = 2 ^ (2 * r + 4) := by rw [← pow_add]; congr 1; omega
      have h3 : 3 ≤ 2 ^ (2 * r + 4) :=
        (by decide : 3 ≤ 2 ^ 4).trans (Nat.pow_le_pow_right two_pos (by omega))
      rw [show 2 * r + 5 = (2 * r + 4) + 1 by omega, pow_succ, mul_two]
      omega
    have hb_le : b ≤ 2 * r + 7 := by
      refine (Nat.clog_le_iff_le_pow one_lt_two).2 ?_
      calc 4 * (M + 3) ≤ 4 * 2 ^ (2 * r + 5) := Nat.mul_le_mul_left 4 hK_le
        _ = 2 ^ (2 * r + 7) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
            congr 1
            omega
    exact ⟨{
      clauses := M + 3
      width := b
      clauses_pos := by omega
      width_pos := hb1
      clauses_le := hK_le
      width_le := hb_le
      idx := idx
      pos_idx := hpos
      rejects := fun g hgs hgf => hFS g (mem_filter.2
        ⟨(Set.Finite.mem_toFinset _).2 (mem_computableFunctions_iff_complexity_le.2 hgs), hgf⟩)
      large := hlarge
    }⟩

/-- Uniform polynomial-time evaluator for padded depth-two monotone CNF advice on a truth table:
bit `0` of `p.1` flags the `Set.univ` fallback; otherwise `p.1` stores
`2 ^ (2 * ⌊√n⌋ + 5)` clauses of width `2 * ⌊√n⌋ + 7`, each entry an `n`-bit input coordinate
evaluated against the `2 ^ n`-bit truth table `p.2`. -/
private def evalMonotoneCNFAdvice (p : List Bool × List Bool) : Bool :=
  let n := Nat.log 2 p.2.length
  let K := 2 ^ (2 * Nat.sqrt n + 5)
  let b := 2 * Nat.sqrt n + 7
  decide (p.2.length = 2 ^ n) &&
    (p.1.getD 0 false ||
      (List.range K).all fun j =>
        (List.range b).any fun r =>
          MCSP.tableValue p.2 ((p.1.drop (1 + (j * b + r) * n)).take n))

private theorem two_pow_two_sqrt_log_add_five_le (N : ℕ) :
    2 ^ (2 * Nat.sqrt (Nat.log 2 N) + 5) ≤ 32 * N + 128 := by
  set r := Nat.sqrt (Nat.log 2 N)
  by_cases hr : r ≤ 1
  · have hle : 2 ^ (2 * r + 5) ≤ 2 ^ 7 := Nat.pow_le_pow_right two_pos (by omega)
    norm_num at hle
    omega
  · have hN0 : N ≠ 0 := by
      rintro rfl
      have hr0 : r = 0 := by simp only [r, Nat.log_zero_right, Nat.sqrt_zero]
      omega
    have h2r : 2 * r ≤ Nat.log 2 N :=
      (by nlinarith : 2 * r ≤ r * r).trans (Nat.sqrt_le (Nat.log 2 N))
    calc 2 ^ (2 * r + 5) = 32 * 2 ^ (2 * r) := by rw [pow_add]; ring
      _ ≤ 32 * 2 ^ Nat.log 2 N := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_right two_pos h2r)
      _ ≤ 32 * N := Nat.mul_le_mul_left 32 (Nat.pow_log_le_self 2 hN0)
      _ ≤ 32 * N + 128 := Nat.le_add_right _ _

private theorem computableInPolyTime_evalMonotoneCNFAdvice :
    ComputableInPolyTime evalMonotoneCNFAdvice (encProd encBits encBits) encBool := by
  let encP := encProd encBits encBits
  have hn : ComputableInPolyTime (fun p : List Bool × List Bool => Nat.log 2 p.2.length)
      encP encUnary := by polytime
  have hsqrt : ComputableInPolyTime
      (fun p : List Bool × List Bool => Nat.sqrt (Nat.log 2 p.2.length)) encP encUnary :=
    ComputableInPolyTime.unary_sqrt.comp hn
  have h2n : ComputableInPolyTime (fun p : List Bool × List Bool => 2 ^ Nat.log 2 p.2.length)
      encP encUnary :=
    ComputableInPolyTime.two_pow_unary hn ⟨fun len => len + 1, by fun_prop, fun p => by
      dsimp only
      have hle : 2 ^ Nat.log 2 p.2.length ≤ p.2.length + 1 := by
        by_cases h0 : p.2.length = 0
        · simp only [h0, Nat.log_zero_right, pow_zero, zero_add, le_rfl]
        · exact (Nat.pow_log_le_self 2 h0).trans (Nat.le_succ _)
      exact hle.trans (by enc_len [encP])⟩
  have hK : ComputableInPolyTime
      (fun p : List Bool × List Bool => 2 ^ (2 * Nat.sqrt (Nat.log 2 p.2.length) + 5))
      encP encUnary :=
    ComputableInPolyTime.two_pow_unary (by polytime)
      ⟨fun len => 32 * len + 128, by fun_prop, fun p => by
        dsimp only
        have hp : p.2.length ≤ (encP p).length := by enc_len [encP]
        exact (two_pow_two_sqrt_log_add_five_le p.2.length).trans (by omega)⟩
  polytime [evalMonotoneCNFAdvice]

private theorem length_flatMap_range_const {m w : ℕ} (g : ℕ → List Bool)
    (hg : ∀ i < m, (g i).length = w) :
    ((List.range m).flatMap g).length = m * w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
      ih (fun i hi => hg i (Nat.lt_succ_of_lt hi)), hg m (Nat.lt_succ_self m), Nat.succ_mul]

private theorem take_drop_flatMap_range_const {m w : ℕ} (g : ℕ → List Bool)
    (hg : ∀ i < m, (g i).length = w) {k : ℕ} (hk : k < m) :
    (((List.range m).flatMap g).drop (k * w)).take w = g k := by
  induction m with
  | zero => exact (Nat.not_lt_zero k hk).elim
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range m).flatMap g).length = m * w :=
      length_flatMap_range_const g fun i hi => hg i (Nat.lt_succ_of_lt hi)
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hk) with hlt | rfl
    · have hkw : k * w + w ≤ ((List.range m).flatMap g).length := by
        rw [hlen]
        calc k * w + w = (k + 1) * w := (Nat.succ_mul k w).symm
          _ ≤ m * w := Nat.mul_le_mul_right w hlt
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      exact ih (fun i hi => hg i (Nat.lt_succ_of_lt hi)) hlt
    · rw [List.drop_append_of_le_length hlen.ge, List.drop_eq_nil_of_le hlen.le, List.nil_append,
        List.take_of_length_le (hg k (Nat.lt_succ_self k)).le]

private theorem tableFunction_eq_truthTable_symm {m : ℕ} {T : List Bool} (hT : T.length = 2 ^ m) :
    MCSP.tableFunction m T =
      (MCSP.truthTable m).symm (fun i => T[i.val]'(i.isLt.trans_eq hT.symm)) := by
  let f : BooleanFunction m :=
    (MCSP.truthTable m).symm (fun i => T[i.val]'(i.isLt.trans_eq hT.symm))
  have hof : List.ofFn (MCSP.truthTable m f) = T :=
    List.ext_getElem (by simp only [List.length_ofFn, hT]) fun i _ _ => by
      simp only [List.getElem_ofFn, f, Equiv.apply_symm_apply]
  exact (congrArg (MCSP.tableFunction m) hof.symm).trans (MCSP.tableFunction_ofFn_truthTable m f)

private theorem rawAdviceLen_le_two_pow_nine (n : ℕ) :
    1 + 2 ^ (2 * Nat.sqrt n + 5) * (2 * Nat.sqrt n + 7) * n ≤ 2 ^ (9 * (Nat.sqrt n + 1)) := by
  set r := Nat.sqrt n
  have hB : 2 * r + 7 ≤ 2 ^ (r + 3) := by
    have hr := succ_le_two_pow r
    rw [pow_add]
    norm_num
    omega
  have hn : n ≤ 2 ^ (2 * r) :=
    (by have := Nat.lt_succ_sqrt n; nlinarith : n ≤ (r + 1) ^ 2).trans
      (sq_succ_le_two_pow_two_mul r)
  have hprod : 2 ^ (2 * r + 5) * (2 * r + 7) * n ≤ 2 ^ (5 * r + 8) :=
    calc 2 ^ (2 * r + 5) * (2 * r + 7) * n
        ≤ 2 ^ (2 * r + 5) * 2 ^ (r + 3) * 2 ^ (2 * r) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hB) hn
      _ = 2 ^ (5 * r + 8) := by
          rw [← pow_add, ← pow_add]
          congr 1
          omega
  have h1 : 1 ≤ 2 ^ (5 * r + 8) := Nat.one_le_two_pow
  calc 1 + 2 ^ (2 * r + 5) * (2 * r + 7) * n
      ≤ 2 ^ (5 * r + 8) + 2 ^ (5 * r + 8) := Nat.add_le_add h1 hprod
    _ = 2 ^ (5 * r + 9) := by rw [← mul_two, ← pow_succ]
    _ ≤ 2 ^ (9 * (r + 1)) := Nat.pow_le_pow_right two_pos (by omega)

/-- A property whose slices are either `Set.univ` or given by a `SliceCNF` witness has its
truth-table language in `SubpolyDepthTwoAC0 9`. -/
private theorem truthTableLanguage_mem_subpolyDepthTwoAC0_of_optionSliceCNF
    {A : Language Bool} {s : ℕ → ℕ}
    (w : ∀ n, Option (SliceCNF n (A.slice n) (s n))) :
    truthTableLanguage (fun n => match w n with
      | some c => {f | ∀ j, ∃ r, f (c.idx j r) = true}
      | none => Set.univ) ∈ SubpolyDepthTwoAC0 9 := by
  intro N
  by_cases hpow : ∃ n, N = 2 ^ n
  · obtain ⟨n, rfl⟩ := hpow
    rw [slice_truthTableLanguage, Nat.log_pow one_lt_two]
    cases hw : w n with
    | some c =>
      have hsz : c.clauses + 1 ≤ 2 ^ (9 * (Nat.sqrt n + 1)) := by
        have h1 : 1 ≤ 2 ^ (2 * Nat.sqrt n + 5) := Nat.one_le_two_pow
        calc c.clauses + 1 ≤ 2 ^ (2 * Nat.sqrt n + 5) + 2 ^ (2 * Nat.sqrt n + 5) :=
              Nat.add_le_add c.clauses_le h1
          _ = 2 ^ (2 * Nat.sqrt n + 6) := by rw [← mul_two, ← pow_succ]
          _ ≤ 2 ^ (9 * (Nat.sqrt n + 1)) := Nat.pow_le_pow_right two_pos (by omega)
      have hwire : c.clauses * c.width + c.clauses ≤ 2 ^ (9 * (Nat.sqrt n + 1)) := by
        have hw1 : c.width + 1 ≤ 2 ^ (Nat.sqrt n + 3) := by
          have hr := succ_le_two_pow (Nat.sqrt n)
          have hcw := c.width_le
          rw [pow_add]
          norm_num
          omega
        calc c.clauses * c.width + c.clauses = c.clauses * (c.width + 1) := by ring
          _ ≤ 2 ^ (2 * Nat.sqrt n + 5) * 2 ^ (Nat.sqrt n + 3) :=
              Nat.mul_le_mul c.clauses_le hw1
          _ = 2 ^ (3 * Nat.sqrt n + 8) := by
              rw [← pow_add]
              congr 1
              omega
          _ ≤ 2 ^ (9 * (Nat.sqrt n + 1)) := Nat.pow_le_pow_right two_pos (by omega)
      exact ⟨monotoneCNFCircuit c.idx, computes_monotoneCNFCircuit c.idx,
        depth_monotoneCNFCircuit_le c.idx, (size_monotoneCNFCircuit c.idx).le.trans hsz,
        (totalFanIn_monotoneCNFCircuit c.idx).le.trans hwire⟩
    | none =>
      refine ⟨Unbounded.constCircuit (Signature.Hom.id _) true,
        fun T => funext fun _ => ?_,
        (Unbounded.depth_constCircuit_le true).trans (by decide),
        (Unbounded.size_constCircuit true).le.trans Nat.one_le_two_pow, ?_⟩
      · rw [Unbounded.eval_constCircuit, single_apply]
        exact (truthTableTest_eq_true_iff.2 (Set.mem_univ _)).symm
      · simp only [Unbounded.constCircuit, Circuit.totalFanIn_mapOp, Circuit.totalFanIn_oneGate,
          Unbounded.signature, Nat.zero_le]
  · refine ⟨Unbounded.constCircuit (Signature.Hom.id _) false,
      fun T => funext fun _ => ?_,
      (Unbounded.depth_constCircuit_le false).trans (by decide),
      (Unbounded.size_constCircuit false).le.trans Nat.one_le_two_pow, ?_⟩
    · rw [Unbounded.eval_constCircuit, single_apply]
      symm
      rw [Bool.eq_false_iff, ne_eq, Language.slice_eq_true_iff]
      rintro ⟨m, hm, -⟩
      exact hpow ⟨m, by simpa only [List.length_ofFn] using hm⟩
    · simp only [Unbounded.constCircuit, Circuit.totalFanIn_mapOp, Circuit.totalFanIn_oneGate,
        Unbounded.signature, Nat.zero_le]

/-- Encode a single `SliceCNF` witness into a padded `2 ^ (9 * (⌊√n⌋ + 1))`-bit advice string. -/
private def encodeSliceCNFAdvice {n s : ℕ} {f : BooleanFunction n}
    (c : SliceCNF n f s) : List Bool :=
  let K := 2 ^ (2 * Nat.sqrt n + 5)
  let B := 2 * Nat.sqrt n + 7
  let idxPad (j r : ℕ) : BitString n :=
    c.idx ⟨min j (c.clauses - 1), by have := c.clauses_pos; omega⟩
      ⟨min r (c.width - 1), by have := c.width_pos; omega⟩
  let raw := false :: (List.range (K * B)).flatMap fun u => List.ofFn (idxPad (u / B) (u % B))
  raw ++ List.replicate (2 ^ (9 * (Nat.sqrt n + 1)) - raw.length) false

private theorem length_encodeSliceCNFAdvice {n s : ℕ} {f : BooleanFunction n}
    (c : SliceCNF n f s) :
    (encodeSliceCNFAdvice c).length = 2 ^ (9 * (Nat.sqrt n + 1)) := by
  dsimp only [encodeSliceCNFAdvice]
  have hbody := length_flatMap_range_const (m := 2 ^ (2 * Nat.sqrt n + 5) * (2 * Nat.sqrt n + 7))
    (w := n) (fun u => List.ofFn (c.idx
      ⟨min (u / (2 * Nat.sqrt n + 7)) (c.clauses - 1), by have := c.clauses_pos; omega⟩
      ⟨min (u % (2 * Nat.sqrt n + 7)) (c.width - 1), by have := c.width_pos; omega⟩))
    fun _ _ => List.length_ofFn
  rw [List.length_append, List.length_replicate, List.length_cons, hbody]
  have hle := rawAdviceLen_le_two_pow_nine n
  omega

private theorem evalMonotoneCNFAdvice_encodeSliceCNFAdvice {n s : ℕ} {f : BooleanFunction n}
    (c : SliceCNF n f s) {T : List Bool} (hT : T.length = 2 ^ n) :
    evalMonotoneCNFAdvice (encodeSliceCNFAdvice c, T) = true ↔
      ∀ j, ∃ r, (MCSP.truthTable n).symm
        (fun i => T[i.val]'(i.isLt.trans_eq hT.symm)) (c.idx j r) = true := by
  have hlog : Nat.log 2 T.length = n := by rw [hT, Nat.log_pow one_lt_two]
  set K := 2 ^ (2 * Nat.sqrt n + 5)
  set B := 2 * Nat.sqrt n + 7
  let idxPad (j r : ℕ) : BitString n :=
    c.idx ⟨min j (c.clauses - 1), by have := c.clauses_pos; omega⟩
      ⟨min r (c.width - 1), by have := c.width_pos; omega⟩
  let body := (List.range (K * B)).flatMap fun u => List.ofFn (idxPad (u / B) (u % B))
  have hbody_len : body.length = K * B * n :=
    length_flatMap_range_const _ fun _ _ => List.length_ofFn
  have hget0 : (encodeSliceCNFAdvice c).getD 0 false = false := rfl
  have hread (j : ℕ) (hj : j < K) (r : ℕ) (hr : r < B) :
      MCSP.tableValue T (((encodeSliceCNFAdvice c).drop (1 + (j * B + r) * n)).take n) =
        (MCSP.truthTable n).symm (fun i => T[i.val]'(i.isLt.trans_eq hT.symm)) (idxPad j r) := by
    have hu : j * B + r < K * B := by
      calc j * B + r < j * B + B := Nat.add_lt_add_left hr _
        _ = (j + 1) * B := (Nat.succ_mul j B).symm
        _ ≤ K * B := Nat.mul_le_mul_right B hj
    have hslice : ((encodeSliceCNFAdvice c).drop (1 + (j * B + r) * n)).take n =
        List.ofFn (idxPad j r) := by
      change (((false :: body) ++
          List.replicate (2 ^ (9 * (Nat.sqrt n + 1)) - (false :: body).length) false).drop
        (1 + (j * B + r) * n)).take n = List.ofFn (idxPad j r)
      rw [List.cons_append, Nat.add_comm 1, List.drop_succ_cons]
      have hbound : (j * B + r) * n + n ≤ body.length := by
        rw [hbody_len]
        calc (j * B + r) * n + n = (j * B + r + 1) * n := (Nat.succ_mul _ n).symm
          _ ≤ (K * B) * n := Nat.mul_le_mul_right n hu
      rw [List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by rw [List.length_drop]; omega)]
      have hchunk := take_drop_flatMap_range_const (m := K * B) (w := n)
        (fun u => List.ofFn (idxPad (u / B) (u % B))) (fun _ _ => List.length_ofFn) hu
      have hdiv : (j * B + r) / B = j := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
      have hmod : (j * B + r) % B = r := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      simpa only [body, hdiv, hmod] using hchunk
    rw [hslice]
    change MCSP.tableFunction n T (idxPad j r) = _
    rw [tableFunction_eq_truthTable_symm hT]
  dsimp only [evalMonotoneCNFAdvice]
  rw [hlog, hget0, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, and_iff_right hT,
    List.all_eq_true]
  simp only [List.mem_range, List.any_eq_true]
  constructor
  · intro hall j
    obtain ⟨r, hrB, hrT⟩ := hall j.val (j.isLt.trans_le c.clauses_le)
    rw [hread j.val (j.isLt.trans_le c.clauses_le) r hrB] at hrT
    have hminj : min j.val (c.clauses - 1) = j.val := Nat.min_eq_left (by omega)
    have hrw : min r (c.width - 1) < c.width := by
      have := c.width_pos
      omega
    exact ⟨⟨min r (c.width - 1), hrw⟩, by simpa only [idxPad, hminj] using hrT⟩
  · intro hf j hj
    have hjc : min j (c.clauses - 1) < c.clauses := by
      have := c.clauses_pos
      omega
    obtain ⟨r, hr⟩ := hf ⟨min j (c.clauses - 1), hjc⟩
    refine ⟨r.val, r.isLt.trans_le c.width_le, ?_⟩
    rw [hread j hj r.val (r.isLt.trans_le c.width_le)]
    have hminr : min r.val (c.width - 1) = r.val := Nat.min_eq_left (by omega)
    simpa only [idxPad, hminr] using hr

/-- A property whose slices are either `Set.univ` or given by a `SliceCNF` witness has its
truth-table language in `PWithSqrtLogAdvice 9`. -/
private theorem truthTableLanguage_mem_PWithSqrtLogAdvice_of_optionSliceCNF
    {A : Language Bool} {s : ℕ → ℕ}
    (w : ∀ n, Option (SliceCNF n (A.slice n) (s n))) :
    truthTableLanguage (fun n => match w n with
      | some c => {f | ∀ j, ∃ r, f (c.idx j r) = true}
      | none => Set.univ) ∈ PWithSqrtLogAdvice 9 := by
  let C (n : ℕ) : Set (BooleanFunction n) :=
    match w n with
    | some c => {f | ∀ j, ∃ r, f (c.idx j r) = true}
    | none => Set.univ
  let advLen (N : ℕ) : ℕ := 2 ^ (9 * (Nat.sqrt (Nat.log 2 N) + 1))
  let advFor (n : ℕ) : List Bool :=
    match w n with
    | some c => encodeSliceCNFAdvice c
    | none => true :: List.replicate (2 ^ (9 * (Nat.sqrt n + 1)) - 1) false
  let adv (N : ℕ) : List Bool :=
    if N = 2 ^ Nat.log 2 N then advFor (Nat.log 2 N) else List.replicate (advLen N) false
  have hadv_len (N : ℕ) : (adv N).length = advLen N := by
    dsimp only [adv, advFor, advLen]
    split_ifs with h
    · cases hw : w (Nat.log 2 N) with
      | some c => exact length_encodeSliceCNFAdvice c
      | none =>
        rw [List.length_cons, List.length_replicate]
        have h1 : 1 ≤ 2 ^ (9 * (Nat.sqrt (Nat.log 2 N) + 1)) := Nat.one_le_two_pow
        omega
    · exact List.length_replicate
  refine ⟨adv, hadv_len, {p | evalMonotoneCNFAdvice p = true},
    ⟨evalMonotoneCNFAdvice, computableInPolyTime_evalMonotoneCNFAdvice, fun _ => Iff.rfl⟩,
    fun T => ?_⟩
  change T ∈ truthTableLanguage C ↔ evalMonotoneCNFAdvice (adv T.length, T) = true
  by_cases hpow : T.length = 2 ^ Nat.log 2 T.length
  · set n := Nat.log 2 T.length
    have hadvT : adv T.length = advFor n := by
      dsimp only [adv]
      rw [ite_eq_left hpow]
    have hmem_iff : T ∈ truthTableLanguage C ↔
        (MCSP.truthTable n).symm (fun i => T[i.val]'(i.isLt.trans_eq hpow.symm)) ∈ C n := by
      constructor
      · rintro ⟨m, hm, hfm⟩
        obtain rfl : m = n := Nat.pow_right_injective le_rfl (hm.symm.trans hpow)
        exact hfm
      · exact fun hf => ⟨n, hpow, hf⟩
    rw [hmem_iff, hadvT]
    dsimp only [C, advFor]
    cases hw : w n with
    | some c => exact (evalMonotoneCNFAdvice_encodeSliceCNFAdvice c hpow).symm
    | none =>
      have hget0 : (true :: List.replicate (2 ^ (9 * (Nat.sqrt n + 1)) - 1) false).getD 0 false =
          true := rfl
      simp only [Set.mem_univ, true_iff, evalMonotoneCNFAdvice, hget0, Bool.true_or, Bool.and_true,
        decide_eq_true_eq]
      exact hpow
  · have hnot : T ∉ truthTableLanguage C := by
      rintro ⟨m, hm, -⟩
      exact hpow (by rw [hm, Nat.log_pow one_lt_two])
    simp only [hnot, evalMonotoneCNFAdvice, Bool.and_eq_true, decide_eq_true_eq, hpow, false_and]

/-- Given any language `A`, construct a single positive-supported property `C` that is directly
natural for `PWithSqrtLogAdvice 9 ∩ SubpolyDepthTwoAC0 9`, accepts every slice of `A`, and at every
input length `n` and threshold `s ≤ 2 ^ ⌊√n⌋` with `coverBudget n s < complexity (A.slice n)`,
rejects every `s`-gate one-sided solver for `A.slice n`. -/
private theorem exists_canonical_isDirectNatural_oneSided (A : Language Bool) :
    ∃ C : ∀ n, Set (BooleanFunction n),
      NaturalProof.IsDirectNatural (PWithSqrtLogAdvice 9 ∩ SubpolyDepthTwoAC0 9) C ∧
      PositiveSupported A C ∧
      (∀ n, A.slice n ∈ C n) ∧
      ∀ n s, s ≤ 2 ^ Nat.sqrt n → coverBudget n s < complexity interpretation (single (A.slice n)) →
        ∀ L ∈ OneSidedPPoly A, complexity interpretation (single (L.slice n)) ≤ s →
          L.slice n ∉ C n := by
  classical
  let good (n : ℕ) : Finset ℕ := (Finset.range (2 ^ Nat.sqrt n + 1)).filter fun s =>
    coverBudget n s < complexity interpretation (single (A.slice n))
  let sMax (n : ℕ) : ℕ := if h : (good n).Nonempty then (good n).max' h else 0
  let optWitness (n : ℕ) : Option (SliceCNF n (A.slice n) (sMax n)) :=
    if h : (good n).Nonempty then
      have hpair := mem_filter.1 (max'_mem (good n) h)
      have hsEq : sMax n = (good n).max' h := dite_eq_left h
      some (hsEq ▸ Classical.choice
        (exists_sliceCNF (Nat.lt_succ_iff.1 (mem_range.1 hpair.1)) hpair.2))
    else none
  let C (n : ℕ) : Set (BooleanFunction n) :=
    match optWitness n with
    | some c => {f | ∀ j, ∃ r, f (c.idx j r) = true}
    | none => Set.univ
  have hlarge : NaturalProof.IsLarge C := by
    refine ⟨2, (eventually_ge_atTop 1).mono fun n hn => ?_⟩
    have h4 : 4 ≤ 2 ^ (2 * n) :=
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right two_pos (by omega)
    have hbase : 2 ^ 2 ^ n ≤ 4 * (C n).ncard := by
      dsimp only [C]
      cases hw : optWitness n with
      | some c => exact c.large
      | none =>
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
          BitString.card]
        omega
    exact hbase.trans (Nat.mul_le_mul_right _ h4)
  refine ⟨C,
    ⟨hlarge,
      ⟨truthTableLanguage_mem_PWithSqrtLogAdvice_of_optionSliceCNF optWitness,
        truthTableLanguage_mem_subpolyDepthTwoAC0_of_optionSliceCNF optWitness⟩⟩,
    ?_, ?_, ?_⟩
  · intro n f g hfg
    dsimp only [C]
    cases hw : optWitness n with
    | some c =>
      refine forall_congr' fun j => exists_congr fun r => ?_
      rw [hfg _ (c.pos_idx j r)]
    | none => exact Iff.rfl
  · intro n
    dsimp only [C]
    cases hw : optWitness n with
    | some c => exact fun j => ⟨⟨0, c.width_pos⟩, c.pos_idx j _⟩
    | none => exact Set.mem_univ _
  · intro n s hs hhard L hL hLs
    have hLA : L ≤ A := (mem_oneSidedPPoly_iff.1 hL).2
    have hs_mem : s ∈ good n := mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le hs), hhard⟩
    have hne : (good n).Nonempty := ⟨s, hs_mem⟩
    cases hc : optWitness n with
    | none =>
      dsimp only [optWitness] at hc
      rw [dite_eq_left hne] at hc
      cases hc
    | some c =>
      have hleMax : s ≤ sMax n := by
        dsimp only [sMax]
        rw [dite_eq_left hne]
        exact le_max' (good n) s hs_mem
      dsimp only [C]
      rw [hc]
      exact c.rejects (L.slice n) (hLs.trans hleMax) (fun _ => slice_imp_of_le hLA)

/-- **One-sided direct natural-proof equivalence**, following the circuit-input game of
[ChapmanWilliams2015]: a language `A` lies outside `P/poly` if and only if there exist `c` and a
positive-supported property `C` (`PositiveSupported A C`) that is directly natural for
`PWithSqrtLogAdvice c ∩ SubpolyDepthTwoAC0 c` (strictly subpolynomial `2 ^ (O(√(log₂ N)))` uniform
advice and depth-2 unbounded-fan-in size/wire count, with `C` itself large and constructive),
infinitely-often useful against `OneSidedPPoly A`, and accepts `A.slice n` for every `n`.

Upgrading `PWithSqrtLogAdvice c` to `DLOGTIME`-uniform `AC⁰` with subpolynomial advice remains open
(#12200). -/
theorem notMem_PPoly_iff_exists_isDirectNatural_oneSidedPPoly {A : Language Bool} :
    A ∉ PPoly ↔ ∃ (c : ℕ) (C : ∀ n, Set (BooleanFunction n)),
      NaturalProof.IsDirectNatural (PWithSqrtLogAdvice c ∩ SubpolyDepthTwoAC0 c) C ∧
      PositiveSupported A C ∧
      NaturalProof.IsUsefulInfinitelyOften (OneSidedPPoly A) C ∧
      ∀ n, A.slice n ∈ C n := by
  constructor
  · intro hA
    obtain ⟨C, hnat, hpos, hacc, hrej⟩ := exists_canonical_isDirectNatural_oneSided A
    refine ⟨9, C, hnat, hpos, fun L hL => ?_, hacc⟩
    have hp : PolynomiallyBounded fun n => complexity interpretation (single (L.slice n)) :=
      (mem_oneSidedPPoly_iff.1 hL).1
    have hfreq : ∃ᶠ n in atTop,
        coverBudget n (complexity interpretation (single (L.slice n))) <
          complexity interpretation (single (A.slice n)) := by
      by_contra hnf
      have hev : ∀ᶠ n in atTop, complexity interpretation (single (A.slice n)) ≤
          coverBudget n (complexity interpretation (single (L.slice n))) := by
        simpa only [not_lt] using Filter.not_frequently.1 hnf
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      let B : ℕ := (Finset.range N).sup fun n => complexity interpretation (single (A.slice n))
      refine hA (((polynomiallyBounded_coverBudget hp).add (.const B)).mono_of_le fun n => ?_)
      by_cases hn : N ≤ n
      · exact (hN n hn).trans (Nat.le_add_right _ _)
      · exact (le_sup (f := fun k => complexity interpretation (single (A.slice k)))
          (mem_range.2 (not_le.1 hn))).trans (Nat.le_add_left _ _)
    exact (hfreq.and_eventually (eventually_le_two_pow_sqrt hp)).mono fun n ⟨hhard, hle⟩ =>
      hrej n _ hle hhard L hL le_rfl
  · rintro ⟨_, C, -, -, huseful, hacc⟩ hA
    exact huseful.notMem hacc (mem_oneSidedPPoly_iff.2 ⟨hA, le_rfl⟩)

/-- **Almost-everywhere one-sided direct natural-proof equivalence** (almost-everywhere companion to
[ChapmanWilliams2015]): the slices of `A` eventually exceed every polynomially bounded De Morgan
circuit size if and only if there exist `c` and a positive-supported property `C` directly natural
for `PWithSqrtLogAdvice c ∩ SubpolyDepthTwoAC0 c` that satisfies `NaturalProof.IsUseful
(OneSidedPPoly A)` and accepts `A.slice n` for every `n`. -/
theorem forall_eventually_lt_complexity_iff_exists_isDirectNatural_oneSidedPPoly
    {A : Language Bool} :
    (∀ s : ℕ → ℕ, PolynomiallyBounded s →
      ∀ᶠ n in atTop, s n < complexity interpretation (single (A.slice n))) ↔
    ∃ (c : ℕ) (C : ∀ n, Set (BooleanFunction n)),
      NaturalProof.IsDirectNatural (PWithSqrtLogAdvice c ∩ SubpolyDepthTwoAC0 c) C ∧
      PositiveSupported A C ∧
      NaturalProof.IsUseful (OneSidedPPoly A) C ∧
      ∀ n, A.slice n ∈ C n := by
  constructor
  · intro hA
    obtain ⟨C, hnat, hpos, hacc, hrej⟩ := exists_canonical_isDirectNatural_oneSided A
    refine ⟨9, C, hnat, hpos, fun L hL => ?_, hacc⟩
    have hp : PolynomiallyBounded fun n => complexity interpretation (single (L.slice n)) :=
      (mem_oneSidedPPoly_iff.1 hL).1
    filter_upwards [hA _ (polynomiallyBounded_coverBudget hp), eventually_le_two_pow_sqrt hp]
      with n hhard hle
    exact hrej n _ hle hhard L hL le_rfl
  · rintro ⟨_, C, -, -, huseful, hacc⟩ s hs
    classical
    by_contra hnot
    have hfreq : ∃ᶠ n in atTop, complexity interpretation (single (A.slice n)) ≤ s n := by
      simpa only [not_lt] using Filter.not_eventually.1 hnot
    let g (n : ℕ) : BooleanFunction n :=
      if complexity interpretation (single (A.slice n)) ≤ s n then A.slice n else fun _ => false
    have hg_mem : Language.ofSlices g ∈ OneSidedPPoly A := by
      refine mem_oneSidedPPoly_iff.2 ⟨(hs.add (.const 1)).mono_of_le fun n => ?_, fun w hw => ?_⟩
      · rw [Language.slice_ofSlices]
        dsimp only [g]
        split_ifs with h
        · exact h.trans (Nat.le_add_right _ _)
        · exact (Synthesis.const false).complexity_le.trans (Nat.le_add_left _ _)
      · have hslice : (Language.ofSlices g).slice w.length (fun i => w[i.val]'i.isLt) = true := by
          rw [Language.slice_eq_true_iff, List.ofFn_getElem]
          exact hw
        rw [Language.slice_ofSlices] at hslice
        dsimp only [g] at hslice
        split_ifs at hslice with h
        have := Language.slice_eq_true_iff.1 hslice
        rwa [List.ofFn_getElem] at this
    obtain ⟨n, hle, hnotC⟩ := (hfreq.and_eventually (huseful _ hg_mem)).exists
    rw [Language.slice_ofSlices] at hnotC
    exact hnotC (by simpa only [g, ite_eq_left hle] using hacc n)

/-! ### Self-certifying upgrade for `SAT` and `NP ⊄ P/poly` -/

private theorem foldl_selfReduceStep_congr {D₁ D₂ : Cslib.Logic.PL.CNF ℕ → Bool}
    {φ : Cslib.Logic.PL.CNF ℕ}
    (hD : ∀ ψ,
      (Complexity.encCNF ψ).length ≤ Complexity.SAT.queryBound (Complexity.encCNF φ).length →
        D₁ ψ = D₂ ψ)
    (l : List ℕ) (hl : ∀ v ∈ l, v ∈ φ.vars)
    (answers : List (Cslib.Logic.PL.Literal ℕ))
    (hanswers : ∀ a ∈ answers, a.1 ∈ φ.vars)
    (hlen : answers.length + l.length ≤ φ.vars.length) :
    l.foldl (Complexity.SAT.selfReduceStep D₁ φ) answers =
      l.foldl (Complexity.SAT.selfReduceStep D₂ φ) answers := by
  induction l generalizing answers with
  | nil => rfl
  | cons v l ih =>
    rw [List.length_cons] at hlen
    have hv : v ∈ φ.vars := hl v List.mem_cons_self
    have hq_len := Complexity.SAT.length_query_le hanswers (by omega) hv
    have hstep : Complexity.SAT.selfReduceStep D₁ φ answers v =
        Complexity.SAT.selfReduceStep D₂ φ answers v := by
      simp only [Complexity.SAT.selfReduceStep, hD _ hq_len]
    rw [List.foldl_cons, List.foldl_cons, hstep]
    refine ih (fun w hw => hl w (List.mem_cons_of_mem _ hw)) _ ?_ (by
      simp only [Complexity.SAT.selfReduceStep, List.length_append, List.length_singleton]
      omega)
    exact List.forall_mem_append.2 ⟨hanswers, List.forall_mem_singleton.2 hv⟩

private theorem search_congr_of_queryBound {D₁ D₂ : Cslib.Logic.PL.CNF ℕ → Bool}
    {φ : Cslib.Logic.PL.CNF ℕ}
    (hD : ∀ ψ,
      (Complexity.encCNF ψ).length ≤ Complexity.SAT.queryBound (Complexity.encCNF φ).length →
        D₁ ψ = D₂ ψ) :
    Complexity.SAT.search D₁ φ = Complexity.SAT.search D₂ φ := by
  rw [Complexity.SAT.search, Complexity.SAT.search, Complexity.SAT.selfReduce,
    Complexity.SAT.selfReduce,
    foldl_selfReduceStep_congr hD φ.vars (fun _ h => h) [] (by simp) (by simp)]

private theorem computableInPolyTime_certify (S W : Polynomial ℕ) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        let φ := Complexity.cnfDecoder.decode p.2
        decide (Complexity.encCNF φ = p.2) &&
          Complexity.SAT.verifier (φ,
            Complexity.SAT.search
              (fun ψ => evalAdvice (S.eval p.2.length) (W.eval p.2.length) p.1
                (Complexity.encCNF ψ)) φ))
      (encProd encBits encBits) encBool := by
  open Complexity ComputableInPolyTime in
  have hdec := cnfDecoder.computableInPolyTime
  have henc : ComputableInPolyTime (fun φ => encCNF φ) encCNF encBits := .of_eq fun _ => rfl
  have hφ : ComputableInPolyTime (fun p : List Bool × List Bool => cnfDecoder.decode p.2)
      (encProd encBits encBits) encCNF := hdec.comp (snd _ _)
  have hlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length)
      (encProd encBits encBits) encUnary := by fun_prop
  have hD : ComputableInPolyTime
      (fun q : (List Bool × List Bool) × Cslib.Logic.PL.CNF ℕ =>
        evalAdvice (S.eval q.1.2.length) (W.eval q.1.2.length) q.1.1 (encCNF q.2))
      (encProd (encProd encBits encBits) encCNF) encBool := by fun_prop
  have hver : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        SAT.verifier (cnfDecoder.decode p.2,
          SAT.search (fun ψ => evalAdvice (S.eval p.2.length) (W.eval p.2.length) p.1 (encCNF ψ))
            (cnfDecoder.decode p.2)))
      (encProd encBits encBits) encBool :=
    SAT.computableInPolyTime_verifier.comp (hφ.prod (SAT.computableInPolyTime_search hD hφ))
  have hchk : ComputableInPolyTime
      (fun p : List Bool × List Bool => decide (encCNF (cnfDecoder.decode p.2) = p.2))
      (encProd encBits encBits) encBool := by fun_prop
  have hand : ComputableInPolyTime (fun q : Bool × Bool => q.1 && q.2)
      (encProd encBool encBool) encBool := by fun_prop
  exact hand.comp (hchk.prod hver)

open Classical in
/-- **Self-certifying upgrade of `P/poly` circuits for `SAT`** [ChapmanWilliams2015]: via
`SAT.search` and `SAT.verifier`, every language `L ∈ PPoly` yields a polynomial-size one-sided
`SAT` solver `L' ∈ OneSidedPPoly (encCNF '' SAT)` that accepts `w` iff `w = encCNF φ` and
`SAT.verifier (φ, SAT.search (fun ψ => decide (encCNF ψ ∈ L)) φ) = true` (hence accepts only
encodings of satisfiable formulas, and equals `encCNF '' SAT` whenever `L` decides `SAT` along
`encCNF`). -/
theorem exists_selfCertifying_SAT_solver (L : Language Bool) (hL : L ∈ PPoly) :
    ∃ L' ∈ OneSidedPPoly (Complexity.encCNF '' Complexity.SAT),
      (∀ w, w ∈ L' ↔ ∃ φ, Complexity.encCNF φ = w ∧
        Complexity.SAT.verifier (φ,
          Complexity.SAT.search (fun ψ => decide (Complexity.encCNF ψ ∈ L)) φ) = true) ∧
      ((∀ φ, φ ∈ Complexity.SAT ↔ Complexity.encCNF φ ∈ L) →
        L' = (Complexity.encCNF '' Complexity.SAT : Language Bool)) := by
  open Complexity in
  let N : Polynomial ℕ :=
    Polynomial.X + (Polynomial.X + 1) * (8 * Polynomial.X + 11)
  obtain ⟨S, W, _, α_adv, -, hα, h_eval⟩ := PPoly.exists_evalAdvice hL N
  have hN (n : ℕ) : N.eval n = SAT.queryBound n := by
    simp only [N, SAT.queryBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
  let certify : List Bool × List Bool → Bool := fun p =>
    let φ := cnfDecoder.decode p.2
    decide (encCNF φ = p.2) &&
      SAT.verifier (φ,
        SAT.search (fun ψ => evalAdvice (S.eval p.2.length) (W.eval p.2.length) p.1 (encCNF ψ)) φ)
  obtain ⟨M, hM, hcertM⟩ := PPoly.exists_of_polyTime (computableInPolyTime_certify S W)
  let L' : Language Bool := {w : List Bool | delimit (α_adv w.length) ++ w ∈ M}
  have hL'_mem : ∀ w : List Bool, w ∈ L' ↔ certify (α_adv w.length, w) = true := fun w => by
    have h := hcertM (α_adv w.length, w)
    rw [encProd_apply, encBits_apply] at h
    exact h.symm
  have hL'_ppoly : L' ∈ PPoly := PPoly.of_advice hM α_adv hα fun _ => Iff.rfl
  have hsearch_eq (φ : Cslib.Logic.PL.CNF ℕ) :
      SAT.search
        (fun ψ => evalAdvice (S.eval (encCNF φ).length) (W.eval (encCNF φ).length)
          (α_adv (encCNF φ).length) (encCNF ψ)) φ =
      SAT.search (fun ψ => decide (encCNF ψ ∈ L)) φ :=
    search_congr_of_queryBound fun ψ hψ =>
      Bool.eq_iff_iff.2 ((h_eval (encCNF φ).length (encCNF ψ) ((hN _).symm ▸ hψ)).trans
        decide_eq_true_iff.symm)
  have hL'_spec : ∀ w, w ∈ L' ↔ ∃ φ, encCNF φ = w ∧
      SAT.verifier (φ, SAT.search (fun ψ => decide (encCNF ψ ∈ L)) φ) = true := by
    intro w
    rw [hL'_mem]
    dsimp only [certify]
    rw [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hdec_w, hver_w⟩
      refine ⟨cnfDecoder.decode w, hdec_w, ?_⟩
      have hlen_w : w.length = (encCNF (cnfDecoder.decode w)).length :=
        congrArg List.length hdec_w.symm
      rw [← hsearch_eq (cnfDecoder.decode w)]
      simpa only [← hlen_w] using hver_w
    · rintro ⟨φ, rfl, hver_φ⟩
      rw [cnfDecoder.decode_enc]
      exact ⟨rfl, (hsearch_eq φ).symm ▸ hver_φ⟩
  have hL'_sound : L' ≤ (encCNF '' SAT : Language Bool) := by
    intro w hw
    obtain ⟨φ, rfl, hver_φ⟩ := (hL'_spec w).1 hw
    exact ⟨φ, ⟨_, hver_φ⟩, rfl⟩
  refine ⟨L', mem_oneSidedPPoly_iff.2 ⟨hL'_ppoly, hL'_sound⟩, hL'_spec,
    fun hSAT => le_antisymm hL'_sound fun w hw => ?_⟩
  obtain ⟨φ, hφSAT, rfl⟩ := hw
  exact (hL'_spec (encCNF φ)).2 ⟨φ, rfl, SAT.verifier_search (fun ψ _ =>
    decide_eq_true_iff.trans (hSAT ψ).symm) hφSAT⟩

/-- `SAT` has circuits of polynomial size under `encCNF` if and only if the language
`encCNF '' SAT` of encoded satisfiable formulas lies in `PPoly`. -/
theorem SAT_mem_PPolyOn_iff_image_mem_PPoly :
    Complexity.SAT ∈ PPolyOn Complexity.encCNF ↔
      (Complexity.encCNF '' Complexity.SAT : Language Bool) ∈ PPoly := by
  constructor
  · rintro ⟨L, hL, hSAT⟩
    obtain ⟨L', hL', -, heq⟩ := exists_selfCertifying_SAT_solver L hL
    exact heq hSAT ▸ (mem_oneSidedPPoly_iff.1 hL').1
  · intro hP
    exact ⟨Complexity.encCNF '' Complexity.SAT, hP, fun φ =>
      ⟨fun h => ⟨φ, h, rfl⟩, fun ⟨ψ, hψ, he⟩ => Complexity.encCNF.injective he ▸ hψ⟩⟩

/-- **Direct natural-proof characterization of `NP ⊄ P/poly` against one-sided `SAT` solvers**,
following the circuit-input game of [ChapmanWilliams2015]: `NP ⊄ P/poly` holds if and only if there
exist `c` and a positive-supported property `C` (`PositiveSupported (encCNF '' SAT) C`) directly
natural for `PWithSqrtLogAdvice c ∩ SubpolyDepthTwoAC0 c` (hence also directly `AC⁰`-natural and
`P/poly`-natural, contrasting with `not_isUseful_PPoly_of_isNatural`) that is infinitely-often
useful against polynomial-size one-sided `SAT` solvers (`OneSidedPPoly (encCNF '' SAT)`) and
accepts `(encCNF '' SAT).slice n` for every `n`.

Upgrading `PWithSqrtLogAdvice c` to `DLOGTIME`-uniform `AC⁰` with subpolynomial advice remains open
(#12200). -/
theorem NP_not_subset_PPoly_iff_exists_isDirectNatural_SAT :
    ¬ (Complexity.NP encBits ⊆ PPolyOn encBits) ↔
    ∃ (c : ℕ) (C : ∀ n, Set (BooleanFunction n)),
      NaturalProof.IsDirectNatural (PWithSqrtLogAdvice c ∩ SubpolyDepthTwoAC0 c) C ∧
      PositiveSupported (Complexity.encCNF '' Complexity.SAT) C ∧
      NaturalProof.IsUsefulInfinitelyOften
        (OneSidedPPoly (Complexity.encCNF '' Complexity.SAT)) C ∧
      ∀ n, Language.slice (Complexity.encCNF '' Complexity.SAT) n ∈ C n := by
  rw [Complexity.NP_subset_PPolyOn_iff_SAT, SAT_mem_PPolyOn_iff_image_mem_PPoly]
  exact notMem_PPoly_iff_exists_isDirectNatural_oneSidedPPoly

end Cslib.Circuits.Boolean
