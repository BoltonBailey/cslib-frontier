/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Smolensky.Approximation
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Computability.Circuit.Boolean.Smolensky.RankProperty

/-!
# Razborov's GF(2) rank property against AC⁰[2]

This module specializes the general prime-`p` rank property of
`CslibFrontier.Computability.Circuit.Boolean.Smolensky.RankProperty` to `p = 2`, recovering the
GF(2) rank property of truth tables that is large and useful against AC⁰[2]—the property that
[Razborov and Rudich, §3.2, p. 27][RazborovRudich1997] extract from Razborov's lower bound for
constant-depth circuits with parity gates [Razborov1987].

The **zero-sum matrix** of `h : (ι → Bool) → ZMod 2` at level `a` (`zeroSumMatrix`) is
`Smolensky.zeroSumMatrixMod 2 a h`, with rows and columns indexed by the `a`-subsets of `ι`. Over
`ZMod 2` the sign `(-1) ^ weight x` is `1`, so entry `(I, J)` is both the subset Möbius transform
of `h` at `(I ∪ J)ᶜ` (`zeroSumMatrix_apply_eq_subsetMobius`) and the sum of `h` over the points
vanishing on `I ∪ J` (`zeroSumMatrix_apply`). Three facts about the matrix drive the argument:

* a function of degree `D` with `D + 2 a < |ι|` has zero matrix, because `(I ∪ J)ᶜ` has more than
  `D` elements (`zeroSumMatrix_eq_zero_of_mem_lowDegree`);
* a function supported on `E` has matrix rank at most `#E`, because its matrix factors through
  `E` (`rank_zeroSumMatrix_le_card`);
* the indicator of the points with exactly `a` zeros has the identity matrix
  (`zeroSumMatrix_exactWeight`).

The **rank test** (`rankTest n a := Smolensky.rankTestMod 2 n a`) accepts a Boolean function `f` on
`n` inputs when the rank of the zero-sum matrix of `f` is at least `C(n, a) / 2`.

* **Usefulness.** Smolensky's approximation (`Smolensky.exists_lowDegree_approx`, over `ZMod 2`)
  writes a depth-`d` circuit as a polynomial of degree `ℓ ^ d` plus an error supported on at most
  `size · 2 ^ n / 2 ^ ℓ` inputs. When `ℓ ^ d + 2 a < n` the polynomial has zero matrix, so the rank
  of the circuit's matrix is at most the size of that support (`rank_mul_two_pow_le_size`).
* **Largeness.** At least half of all functions pass the test at every `n` and `a`
  (`two_pow_two_pow_le_two_mul_ncard_rankTest`).
* **Tradeoff.** At level `a = ⌈n/2⌉ - s` with `1 ≤ s` and `100 s² ≤ n + 1`, a depth-`d` AC⁰[2]
  circuit computing a function that passes the test has size at least `2 · 2 ^ ℓ / (5 (n + 1))`
  whenever `ℓ ^ d + 2 ≤ 2 s` (`two_mul_two_pow_le_size_of_mem_rankTest`).

The constructivity of the test, a circuit of size `173 · 8 ^ n` deciding it from truth tables, is
in `CslibFrontier.Computability.Circuit.Boolean.Razborov.Natural`.

**Sources and variant.** [Razborov and Rudich, §3.2, p. 27][RazborovRudich1997] state the rank
property only abstractly and leave its largeness as an exercise. The explicit form for `p = 2` is
the sketch in [Carmosino et al., p. 10:20][CarmosinoImpagliazzoKabanetsKolokolova2016], who
accept when some matrix of level `b ≤ a`,
`a = n/2 - √n`, has rank at least `2 ^ n / (140 n²)`. This module uses a variant: one square
matrix at a single level `a`, the threshold `C(n, a) / 2` (which makes largeness exactly `1/2`),
and the level `a = ⌈n/2⌉ - s`. Razborov's original paper [Razborov1987] was not checked for its
own form of the property.

## Main definitions

* `Cslib.Circuits.Boolean.Razborov.zeroSumMatrix`: the zero-sum matrix of a `ZMod 2`-valued
  function.
* `Cslib.Circuits.Boolean.Razborov.exactWeight`: the indicator of the points of a given weight.
* `Cslib.Circuits.Boolean.Razborov.rankTest`: the rank test at level `a`.

## Main results

* `Cslib.Circuits.Boolean.Razborov.zeroSumMatrix_apply`: entries as sums over subcubes.
* `Cslib.Circuits.Boolean.Razborov.zeroSumMatrix_eq_zero_of_mem_lowDegree`: low-degree functions
  have zero matrix.
* `Cslib.Circuits.Boolean.Razborov.rank_zeroSumMatrix_le_card`: rank at most the support size.
* `Cslib.Circuits.Boolean.Razborov.zeroSumMatrix_exactWeight`: the identity witness.
* `Cslib.Circuits.Boolean.Razborov.two_pow_two_pow_le_two_mul_ncard_rankTest`: largeness.
* `Cslib.Circuits.Boolean.Razborov.rank_mul_two_pow_le_size`: usefulness against AC⁰[2].
* `Cslib.Circuits.Boolean.Razborov.two_mul_two_pow_le_size_of_mem_rankTest`: the size–depth
  tradeoff for functions passing the test.

## References

* [A. A. Razborov, *Lower bounds on the size of bounded depth circuits over a complete basis with
  logical addition*][Razborov1987]
* [A. A. Razborov, S. Rudich, *Natural proofs*][RazborovRudich1997]
* [M. L. Carmosino, R. Impagliazzo, V. Kabanets, A. Kolokolova, *Learning algorithms from natural
  proofs*][CarmosinoImpagliazzoKabanetsKolokolova2016]
-/

public section

namespace Cslib.Circuits.Boolean.Razborov

open Finset BitString

/-! ### The zero-sum matrix -/

section Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **zero-sum matrix** of `h` at level `a`: `Smolensky.zeroSumMatrixMod 2 a h`. Rows and
columns are the `a`-subsets of `ι`, and over `ZMod 2` entry `(I, J)` is both the subset Möbius
transform of `h` at `(I ∪ J)ᶜ` (`zeroSumMatrix_apply_eq_subsetMobius`) and the sum of `h` over the
points vanishing on `I ∪ J` (`zeroSumMatrix_apply`). -/
noncomputable def zeroSumMatrix (a : ℕ) (h : (ι → Bool) → ZMod 2) :
    Matrix {I : Finset ι // #I = a} {I : Finset ι // #I = a} (ZMod 2) :=
  Smolensky.zeroSumMatrixMod 2 a h

/-- The entry of the zero-sum matrix at `(I, J)` is the subset Möbius transform at `(I ∪ J)ᶜ`. -/
theorem zeroSumMatrix_apply_eq_subsetMobius (a : ℕ) (h : (ι → Bool) → ZMod 2) (I J) :
    zeroSumMatrix a h I J = subsetMobius (fun T => h fun i => decide (i ∈ T)) (I.val ∪ J.val)ᶜ := by
  simpa [zeroSumMatrix, CharTwo.neg_one_eq_one] using
    Smolensky.zeroSumMatrixMod_eq_sign_mul_subsetMobius 2 a h I J

/-- **The entries of the zero-sum matrix** over `ZMod 2`: the entry at `(I, J)` is the sum of `h`
over the points vanishing on `I ∪ J`. -/
theorem zeroSumMatrix_apply (a : ℕ) (h : (ι → Bool) → ZMod 2) (I J) :
    zeroSumMatrix a h I J = ∑ x with ∀ i ∈ I.val ∪ J.val, x i = false, h x := by
  simpa [zeroSumMatrix, CharTwo.neg_one_eq_one] using Smolensky.zeroSumMatrixMod_apply 2 a h I J

/-- The zero-sum matrix is additive. -/
theorem zeroSumMatrix_add (a : ℕ) (g h : (ι → Bool) → ZMod 2) :
    zeroSumMatrix a (g + h) = zeroSumMatrix a g + zeroSumMatrix a h :=
  Smolensky.zeroSumMatrixMod_add 2 a g h

/-- The zero-sum matrix commutes with subtraction. -/
theorem zeroSumMatrix_sub (a : ℕ) (g h : (ι → Bool) → ZMod 2) :
    zeroSumMatrix a (g - h) = zeroSumMatrix a g - zeroSumMatrix a h :=
  Smolensky.zeroSumMatrixMod_sub 2 a g h

/-- **Low-degree functions have zero matrix**: if `h` has degree at most `D` and
`D + 2 a < |ι|`, then the complement of the union of two `a`-sets has more than `D` elements, so
every entry of the zero-sum matrix of `h` is a vanishing coefficient. -/
theorem zeroSumMatrix_eq_zero_of_mem_lowDegree {a D : ℕ} {h : (ι → Bool) → ZMod 2}
    (hh : h ∈ lowDegree (ZMod 2) ι D) (hD : D + 2 * a < Fintype.card ι) :
    zeroSumMatrix a h = 0 :=
  Smolensky.zeroSumMatrixMod_eq_zero_of_mem_lowDegree hh hD

/-- **The rank of the zero-sum matrix is at most the support size**: if `h` vanishes off `E`, the
matrix of `h` is the product of the `a`-sets-by-`E` incidence matrix `[I ⊆ zeros x]` with a matrix
with `#E` rows, so its rank is at most `#E`. -/
theorem rank_zeroSumMatrix_le_card {a : ℕ} {h : (ι → Bool) → ZMod 2} {E : Finset (ι → Bool)}
    (hE : ∀ x ∉ E, h x = 0) : (zeroSumMatrix a h).rank ≤ #E :=
  Smolensky.rank_zeroSumMatrixMod_le_card hE

/-- The indicator of the points of weight `k`: `exactWeight k x` holds when `x` has exactly `k`
true coordinates. -/
def exactWeight (k : ℕ) (x : ι → Bool) : Bool :=
  decide (weight x = k)

omit [DecidableEq ι] in
/-- `exactWeight k x` holds exactly when `x` has weight `k`. -/
@[simp] theorem exactWeight_eq_true_iff {k : ℕ} {x : ι → Bool} :
    exactWeight k x = true ↔ weight x = k :=
  decide_eq_true_iff

/-- **The identity witness**: the zero-sum matrix at level `a` of the indicator of the points with
exactly `a` zeros (weight `|ι| - a`) is the identity. A point vanishing on `I ∪ J` with exactly
`a` zeros has zero set `I = J`, and for `I = J` there is exactly one such point. -/
theorem zeroSumMatrix_exactWeight (a : ℕ) :
    zeroSumMatrix (ι := ι) a (fun x => bitVal (ZMod 2) (exactWeight (Fintype.card ι - a) x)) =
      1 := by
  simpa [zeroSumMatrix, exactWeight, CharTwo.neg_one_eq_one] using
    Smolensky.zeroSumMatrixMod_decide_weight (ι := ι) 2 a

end Matrix

/-! ### The rank test -/

variable {n : ℕ}

/-- The **rank test** at level `a`: `Smolensky.rankTestMod 2 n a`, accepting a Boolean function `f`
on `n` inputs when the zero-sum matrix of `f` (read in `ZMod 2`) has rank at least `C(n, a) / 2`.
This is a variant of the rank property of [Razborov and Rudich, §3.2][RazborovRudich1997] with one
square matrix and the threshold `C(n, a) / 2`; see the module docstring. -/
def rankTest (n a : ℕ) : Set (BooleanFunction n) :=
  Smolensky.rankTestMod 2 n a

/-- Membership in the rank test. -/
theorem mem_rankTest {a : ℕ} {f : BooleanFunction n} :
    f ∈ rankTest n a ↔ n.choose a ≤ 2 * (zeroSumMatrix a fun x => bitVal (ZMod 2) (f x)).rank := by
  exact Smolensky.mem_rankTestMod

/-- The indicator of the points with exactly `a` zeros passes the rank test at level `a`: its
zero-sum matrix is the identity, of full rank `C(n, a)`. -/
theorem exactWeight_mem_rankTest (a : ℕ) : exactWeight (n - a) ∈ rankTest n a :=
  Smolensky.decide_weight_mem_rankTestMod 2 a

/-- **Largeness of the rank test**: at every `n` and `a`, at least half of the Boolean functions on
`n` inputs pass the rank test at level `a`. -/
theorem two_pow_two_pow_le_two_mul_ncard_rankTest (n a : ℕ) :
    2 ^ 2 ^ n ≤ 2 * (rankTest n a).ncard :=
  Smolensky.two_pow_two_pow_le_two_mul_ncard_rankTestMod 2 n a

/-- **Usefulness of the rank test against AC⁰[2]**: if a circuit of the AC⁰[2] basis of depth `d`
computes `f`, then for every `ℓ ≥ 1` with `ℓ ^ d + 2 a < n`, the zero-sum matrix of `f` at level
`a` has rank at most `size · 2 ^ n / 2 ^ ℓ`. -/
theorem rank_mul_two_pow_le_size {f : BooleanFunction n} {C : Circuit Unbounded.extSignature n 1}
    (hC : C.Computes (Unbounded.extInterpretation (modGate 2)) (single f)) {ℓ a : ℕ} (hℓ : 1 ≤ ℓ)
    (hd : ℓ ^ C.depth + 2 * a < n) :
    (zeroSumMatrix a fun x => bitVal (ZMod 2) (f x)).rank * 2 ^ ℓ ≤ C.size * 2 ^ n :=
  Smolensky.rankMod_mul_two_pow_le_size (p := 2) hC hℓ (by simpa using hd)

/-- **The size–depth tradeoff for the rank test**: let `1 ≤ s` and `100 s² ≤ n + 1`. If `f` passes
the rank test at level `⌈n/2⌉ - s` and a circuit of the AC⁰[2] basis of depth `d` computes `f`,
then its size is at least `2 · 2 ^ ℓ / (5 (n + 1))` for every `ℓ ≥ 1` with `ℓ ^ d + 2 ≤ 2 s`. -/
theorem two_mul_two_pow_le_size_of_mem_rankTest {f : BooleanFunction n} {s : ℕ}
    (hs : 1 ≤ s) (h : 100 * s ^ 2 ≤ n + 1) (hf : f ∈ rankTest n ((n + 1) / 2 - s))
    {C : Circuit Unbounded.extSignature n 1}
    (hC : C.Computes (Unbounded.extInterpretation (modGate 2)) (single f)) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (hd : ℓ ^ C.depth + 2 ≤ 2 * s) : 2 * 2 ^ ℓ ≤ 5 * (n + 1) * C.size :=
  Smolensky.two_mul_two_pow_le_size_of_mem_rankTestMod (p := 2) hs h hf hC hℓ (by simpa using hd)

end Cslib.Circuits.Boolean.Razborov
