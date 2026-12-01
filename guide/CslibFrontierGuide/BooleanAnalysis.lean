/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
import VersoManual
import CslibFrontier.Computability.QueryComplexity.Huang
import CslibFrontier.Foundations.BooleanAnalysis.CondorcetElection
import CslibFrontier.Foundations.Data.BitString.Threshold

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean

set_option pp.rawOnError true
set_option verso.code.warnLineLength 80

#doc (Manual) "Analysis of Boolean Functions" =>
%%%
tag := "boolean-analysis"
%%%

Every real-valued function on the Boolean cube `ι → Bool` decomposes uniquely as a multilinear
polynomial in the parity characters `χ_S(x) = ∏_{i ∈ S} (-1)^{x_i}`. The coefficients of that
expansion turn combinatorial properties—Hamming distance, coordinate sensitivity, robustness to
bit-flip noise, social-choice paradoxes—into algebraic identities over `ℝ`.

Following O'Donnell's *Analysis of Boolean Functions*, declarations on the cube live in the
namespace `Cslib.BitString`, parameterized over an arbitrary finite coordinate type `ι` rather than
restricted to `Fin n`. Named Boolean functions such as {name}`Cslib.parity` and
{name}`Cslib.majority` sit directly in `Cslib` alongside `Cslib.BooleanFunction`.

```
import CslibFrontier.Computability.QueryComplexity.Huang
import CslibFrontier.Foundations.BooleanAnalysis.CondorcetElection
import CslibFrontier.Foundations.Data.BitString.Threshold

open Cslib Cslib.BitString Finset
open scoped BigOperators
```

```lean -show
open Cslib Cslib.BitString Finset
open scoped BigOperators
```

# Characters, Coefficients and Parseval
%%%
tag := "fourier-basics"
%%%

Boolean values map to real signs via {name}`signVal`, which sends `false` to `1` and `true` to
`-1` (`(-1) ^ b.toNat`), turning exclusive-or `^^` into real multiplication. Bit strings
`x y : ι → Bool` add coordinatewise modulo two (`x + y`) using Mathlib's `BooleanRing Bool`.

For a subset `S : Finset ι`, the character {name}`chi` `ℝ S x` multiplies the signs of the bits of
`x` in `S`. Because characters convert coordinatewise addition into multiplication
({name}`chi_add`) and are orthonormal under uniform expectation `𝔼 x, …`
({name}`expect_chi_mul_chi`), every function `f : (ι → Bool) → ℝ` equals its Fourier expansion with
coefficients {name}`fourierCoeff` `f S = 𝔼 x, f x * chi ℝ S x`
({name}`sum_fourierCoeff_mul_chi`):

```lean
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

example (f : (ι → Bool) → ℝ) (x : ι → Bool) :
    ∑ S : Finset ι, fourierCoeff f S * chi ℝ S x = f x :=
  sum_fourierCoeff_mul_chi f x

/-- Plancherel's identity: inner product equals sum of coefficient products. -/
example (f g : (ι → Bool) → ℝ) :
    𝔼 x, f x * g x =
      ∑ S : Finset ι, fourierCoeff f S * fourierCoeff g S :=
  expect_mul_eq_sum_fourierCoeff_mul f g

/-- Parseval's identity for Boolean functions read as `±1` signs. -/
example (f : (ι → Bool) → Bool) :
    ∑ S : Finset ι, fourierCoeff (fun x => signVal (f x)) S ^ 2 = 1 :=
  sum_fourierCoeff_sq_signVal f

end
```

Notice that `fourierCoeff` stays in `Cslib.BitString` so it does not collide with Mathlib's
circle Fourier coefficients when qualified.

Let us compute the exact Fourier spectrum of two-bit `AND` on `Fin 2 → Bool`. In `±1` signs,
`signVal (x 0 && x 1)` equals `1/2 + 1/2 χ_{0} + 1/2 χ_{1} - 1/2 χ_{0,1}`, whose squared
coefficients `(1/2)² + (1/2)² + (1/2)² + (-1/2)²` sum to `1`:

```lean
/-- Two-bit `AND` read as a `±1`-valued function on the cube. -/
noncomputable def andSign (x : Fin 2 → Bool) : ℝ :=
  signVal (x 0 && x 1)

theorem andSign_expansion (x : Fin 2 → Bool) :
    andSign x =
      (1 / 2) * chi ℝ ∅ x + (1 / 2) * chi ℝ {0} x +
      (1 / 2) * chi ℝ {1} x + (-1 / 2) * chi ℝ {0, 1} x := by
  -- Split on the two input bits and compute both sides over `ℝ`.
  unfold andSign chi signVal
  cases h0 : x 0 <;> cases h1 : x 1 <;>
    simp [h0, h1, Fin.isValue] <;> norm_num

/-- Recover any coefficient by uniqueness of the Fourier expansion. -/
example : fourierCoeff andSign {0, 1} = -1 / 2 := by
  let c : Finset (Fin 2) → ℝ := fun S => if S = {0, 1} then -1 / 2 else 1 / 2
  have hexp : andSign = fun x => ∑ S : Finset (Fin 2), c S * chi ℝ S x := by
    ext x
    have hpow : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
      decide
    rw [andSign_expansion, hpow]
    simp only [mem_insert, mem_singleton,
      show (∅ : Finset (Fin 2)) ≠ {0} by decide,
      show (∅ : Finset (Fin 2)) ≠ {1} by decide,
      show (∅ : Finset (Fin 2)) ≠ {0, 1} by decide,
      show ({0} : Finset (Fin 2)) ≠ {1} by decide,
      show ({0} : Finset (Fin 2)) ≠ {0, 1} by decide,
      show ({1} : Finset (Fin 2)) ≠ {0, 1} by decide,
      or_self, not_false_eq_true, sum_insert, sum_singleton, c, reduceIte]
    ring
  rw [hexp, fourierCoeff_sum_mul_chi]
  simp [c]
```

# Derivatives, Influence and Noise Stability
%%%
tag := "influence-and-noise"
%%%

The discrete derivative {name}`derivative` `i f x` takes half the difference between `f` with
coordinate `i` fixed to `false` (sign `+1`) and fixed to `true` (sign `-1`). Its mean square is the
coordinate {name}`influence` `i f`, and summing over all coordinates gives {name}`totalInfluence`.

For a Boolean function `f` read via {name}`signVal`, the influence of `i` is the exact probability
that flipping bit `i` of a uniform input changes `f x` ({name}`influence_signVal`), and the total
influence is the average sensitivity ({name}`totalInfluence_signVal`). On the Fourier side,
differentiating in `i` drops subsets missing `i` and erases `i` from the rest, yielding the
spectral formula {name}`totalInfluence_eq_sum_card_mul_fourierCoeff_sq` and the Poincaré inequality
{name}`expect_sub_expect_sq_le_totalInfluence`:

```lean
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

example (f : (ι → Bool) → ℝ) :
    totalInfluence f =
      ∑ S : Finset ι, (#S : ℝ) * fourierCoeff f S ^ 2 :=
  totalInfluence_eq_sum_card_mul_fourierCoeff_sq f

/-- Poincaré inequality: variance is at most total influence. -/
example (f : (ι → Bool) → ℝ) :
    (𝔼 x, (f x - 𝔼 y, f y) ^ 2) ≤ totalInfluence f :=
  expect_sub_expect_sq_le_totalInfluence f

end
```

A character `chi ℝ S` flips whenever any coordinate in `S` flips, so its total influence is `#S`
({name}`totalInfluence_chi`).

The noise operator {name}`noiseOp` `ρ f` evaluates `f` on a `ρ`-correlated copy of the input, which
multiplies each degree-`k` Fourier coefficient by `ρ ^ k` ({name}`fourierCoeff_noiseOp`). Pairing
`f` with `noiseOp ρ f` defines {name}`noiseStability` `ρ f = ∑_S ρ ^ |S| * f̂(S)²`
({name}`noiseStability_eq_sum`), and for a Boolean function, {name}`noiseSensitivity` `δ f` is the
probability that independently resampling each coordinate with flip probability `δ` changes `f`'s
output—bounded above by `δ` times the total influence ({name}`noiseSensitivity_le_mul_totalInfluence`):

```lean
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

example (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    noiseStability ρ f =
      ∑ S : Finset ι, ρ ^ #S * fourierCoeff f S ^ 2 :=
  noiseStability_eq_sum ρ f

example {δ : ℝ} (hδ : δ ≤ 1) (f : (ι → Bool) → Bool) :
    noiseSensitivity δ f ≤
      δ * totalInfluence (fun x => signVal (f x)) :=
  noiseSensitivity_le_mul_totalInfluence hδ f

end
```

# Walkthrough: Kalai's Fourier Proof of Arrow's Theorem
%%%
tag := "arrow-walkthrough"
%%%

Suppose finitely many voters `i : ι` rank three candidates `Fin 3` via permutations
`π i : Equiv.Perm (Fin 3)`, and society resolves each pairwise contest `c` vs. `c + 1` by applying
a single Boolean voting rule `f : (ι → Bool) → Bool` to the pairwise ballots
{name}`condorcetVotes` `π c`. A candidate wins overall ({name}`IsCondorcetWinner`) when it wins
both of its pairwise contests.

Under the impartial culture (independent uniform rankings), a voter's ballots in two adjacent
contests have correlation `-1 / 3`. Expanding the not-all-equal predicate on the three contest
outcomes yields *Kalai's formula* ({name}`condorcetWinnerProb_eq`):

```lean
example {ι : Type} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    condorcetWinnerProb f =
      3 / 4 - 3 / 4 * noiseStability (-1 / 3) (fun x => signVal (f x)) :=
  condorcetWinnerProb_eq f
```

For three-voter majority ({name}`majority` `3`), `204` of the `6³ = 216` ranking profiles admit a
Condorcet winner (`17 / 18`), while the remaining `12` are Condorcet cycles:

```lean
example :
    #{π : Fin 3 → Equiv.Perm (Fin 3) |
      ∃ c, IsCondorcetWinner (fun _ => majority 3) π c} = 204 := by
  decide +kernel
```

Can *any* unanimous rule avoid Condorcet cycles on every profile? Only a dictator
({name}`exists_eq_of_forall_exists_isCondorcetWinner`)! Here is the Fourier deduction step by step,
showing how the goal evolves from a social-choice hypothesis to an algebraic equation on the
Fourier weights:

```lean
/-- Kalai's proof of Arrow's theorem for a symmetric 3-candidate rule. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → Bool}
    (hunanim : f (fun _ => true) = true)
    (hnoCycle : ∀ π, ∃ c, IsCondorcetWinner (fun _ => f) π c) :
    ∃ i : ι, f = fun x => x i := by
  -- Step 1: Absence of cycles means a Condorcet winner has probability `1`.
  have hprob : condorcetWinnerProb f = 1 := by
    simp [condorcetWinnerProb, hnoCycle]
  -- Step 2: Substitute Kalai's formula to pin down `Stab_{-1/3}[F] = -1/3`.
  rw [condorcetWinnerProb_eq] at hprob
  have hstab : noiseStability (-1 / 3) (fun x => signVal (f x)) = -1 / 3 := by
    linarith
  -- Step 3: Since `∑ (-1/3)^|S| f̂(S)² ≥ -1/3 ∑ f̂(S)² = -1/3`, equality forces
  -- all Fourier weight onto a single coordinate: `f x = b ^^ x i`.
  obtain ⟨i, b, rfl⟩ : ∃ (i : ι) (b : Bool), f = fun x => xor b (x i) :=
    (noiseStability_signVal_eq_iff_of_neg
      (by norm_num) (by norm_num) f).mp hstab
  -- Step 4: Split on `b`; unanimity rules out the negated dictator `b = true`.
  cases b
  · show ∃ j : ι, (fun x : ι → Bool => xor false (x i)) = fun x => x j
    exact ⟨i, by simp⟩
  · exfalso
    simp at hunanim
```

Notice why `hunanim` is needed: a negated dictator `fun x => !x i` also avoids Condorcet cycles (it
always selects voter `i`'s bottom-ranked candidate), achieving `Stab_{-1/3} = -1/3`, and is ruled
out in Step 4. The library also proves the three-rule generalization
({name}`exists_forall_eq_of_forall_exists_isCondorcetWinner`) and the classical combinatorial Arrow
and Gibbard–Satterthwaite theorems for arbitrary numbers of alternatives under
`CslibFrontier.GameTheory.SocialChoice`.

# Huang's Sensitivity Theorem
%%%
tag := "huang-sensitivity"
%%%

The _sensitivity_ {name}`sensitivity` `f` of a Boolean function
`f : BooleanFunction n` is the largest number of coordinates at any single input `x` whose flip
changes `f x`; its real polynomial degree {name}`QueryComplexity.degree` `f` equals the largest
`|S|` with a nonzero Fourier coefficient `f̂(S) ≠ 0`. For nearly three decades, whether sensitivity
is polynomially related to degree stood open until Hao Huang's 2019 spectral proof.

Huang constructs a `±1`-signed adjacency operator on the `n`-cube whose square is `n · I`, forcing
every induced subgraph on strictly more than `2 ^ (n - 1)` vertices to have a vertex of degree at
least `√n` ({name}`exists_mem_sqrt_card_le_card_update_mem`):

```lean
example {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Finset (ι → Bool)} (hV : 2 ^ Fintype.card ι < 2 * #V)
    (S : Finset ι) :
    ∃ x ∈ V, √(#S : ℝ) ≤ #{i ∈ S | Function.update x i (!x i) ∈ V} :=
  exists_mem_sqrt_card_le_card_update_mem hV S
```

If `f` has a nonzero Fourier coefficient on `S`, then `f` disagrees with `parityOn S` on an unequal
split of the cube, so the larger fiber of `x ↦ xor (f x) (parityOn S x)` contains strictly more
than half the cube. Every edge along a coordinate `i ∈ S` inside that fiber flips `parityOn S` and
must therefore flip `f`, giving {name}`sqrt_card_le_sensitivity_of_fourierCoeff_ne_zero` and
*Huang's sensitivity theorem* ({name}`QueryComplexity.sqrt_degree_le_sensitivity`,
{name}`QueryComplexity.degree_le_sensitivity_sq`):

```lean
example {n : ℕ} (f : BooleanFunction n) :
    √(QueryComplexity.degree f : ℝ) ≤ sensitivity f :=
  QueryComplexity.sqrt_degree_le_sensitivity f

example {n : ℕ} (f : BooleanFunction n) :
    QueryComplexity.degree f ≤ sensitivity f ^ 2 :=
  QueryComplexity.degree_le_sensitivity_sq f
```

For full `n`-bit parity, both degree and sensitivity equal `n`; quadratic separations in the other
direction show the exponent `2` is tight. Beyond sensitivity and Arrow,
`CslibFrontier.Foundations.BooleanAnalysis` develops Bonami–Beckner hypercontractivity, KKL,
Friedgut's junta theorem, Friedgut–Kalai–Naor, BLR linearity testing, and the Mossel–O'Donnell–
Oleszkiewicz invariance principle.
