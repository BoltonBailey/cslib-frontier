/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.FieldTheory.Finite.Basic

/-!
# Computable Formal Power Series, Frobenius Dilation, and Cartier Operators

Pure-algebra (`assert_not_exists Real`, `assert_not_exists Complex`) foundation for formal power
series over commutative rings and finite fields, including Cauchy-convolution ring and integral
domain instances, the polynomial embedding `polyToSeries`, exponent dilation `seriesDilate`, the
iterated Frobenius identity `f ^ (q ^ k) = seriesDilate (q ^ k) f`, and P. Cartier's (1958)
section operators `cartierOp` and `cartierIter`.

## Main definitions

* `Cslib.RingTheory.ChristolAutomaticSeries.FormalSeries`: Formal power series `ℕ → R`.
* `Cslib.RingTheory.ChristolAutomaticSeries.instCommRingFormalSeries`: Cauchy-convolution
  commutative ring structure on `FormalSeries R`, with `@[simp]` coefficient equations
  `formalSeries_coeff_zero`, `formalSeries_coeff_one`, `formalSeries_coeff_add`,
  `formalSeries_coeff_neg`, `formalSeries_coeff_sub`, and `formalSeries_coeff_mul`.
* `Cslib.RingTheory.ChristolAutomaticSeries.instIsDomainFormalSeries`: Integral-domain instance on
  `FormalSeries R` whenever `R` is an integral domain.
* `Cslib.RingTheory.ChristolAutomaticSeries.seriesX`: The indeterminate `X` in `FormalSeries R`.
* `Cslib.RingTheory.ChristolAutomaticSeries.polyToSeries`: Ring embedding `Polynomial R →+*
  FormalSeries R`.
* `Cslib.RingTheory.ChristolAutomaticSeries.PolyToSeriesSpec`: Bundled specification of
  `polyToSeries` (coefficients, `X`-mapping, and injectivity).
* `Cslib.RingTheory.ChristolAutomaticSeries.seriesDilate`: Exponent dilation `f(X^m)` (`m ≠ 0`).
* `Cslib.RingTheory.ChristolAutomaticSeries.cartierOp`: Cartier section operator `Λ_{q, r}`.
* `Cslib.RingTheory.ChristolAutomaticSeries.cartierIter`: Iterated Cartier operator `Λ_{q, k, r}`.
* `Cslib.RingTheory.ChristolAutomaticSeries.CartierOpSpec`: Bundled section decomposition,
  Frobenius semi-linearity, and LSD composition laws for `cartierOp` and `cartierIter`.
* `Cslib.RingTheory.ChristolAutomaticSeries.evalSeriesPoly`: Evaluation of `P ∈ R[X][Y]` at `f`.
* `Cslib.RingTheory.ChristolAutomaticSeries.IsAlgebraicSeries`: Algebraicity over `R[X]` for an
  integral domain `R`.
* `Cslib.RingTheory.ChristolAutomaticSeries.IsOreAlgebraicSeries`: Nontrivial Ore `q`-linearized
  algebraic relation over `F[X]`.
* `Cslib.RingTheory.ChristolAutomaticSeries.seriesQKernel`: The `q`-kernel of `f`.

## Main results

* `Cslib.RingTheory.ChristolAutomaticSeries.polyToSeries_spec`: Coefficient formula, `X`-mapping,
  and injectivity of `polyToSeries`.
* `Cslib.RingTheory.ChristolAutomaticSeries.isAlgebraicSeries_of_trinomial_eq`: Algebraicity
  witness from a nonzero trinomial equation `a(X) * f ^ d + b(X) * f + c(X) = 0` (`d ≥ 2`).
* `Cslib.RingTheory.ChristolAutomaticSeries.formalSeries_pow_card_pow_eq_dilate`: Iterated
  Frobenius `f ^ (q ^ k) = seriesDilate (q ^ k) f` over every finite field `F` of card `q`.
* `Cslib.RingTheory.ChristolAutomaticSeries.cartierOp_section_semilinear_and_iter`: One-step and
  `k`-step `q`-section decompositions, Frobenius semi-linearity, and LSD composition law.

## Implementation notes

This module uses a lightweight computable one-field structure `FormalSeries R` rather than
Mathlib's `PowerSeries` (`MvPowerSeries Unit R := (Unit →₀ ℕ) → R`), whose `Finsupp`-indexed
`CommRing`, `IsDomain`, `coeff`, `mk`, `X`, and `Polynomial.coeToPowerSeries` operations live in
a `noncomputable section`. Wrapping `ℕ → R` avoids pointwise-multiplication collisions while
keeping Cartier operators, automata, and automatic-sequence generators computable (only
`polyToSeries` and `evalSeriesPoly` are `noncomputable` via Mathlib's `Polynomial`).

Coefficient equations for `FormalSeries` (`formalSeries_coeff_*`) and the finite-sum helper
`coeff_sum_range_monomial` serve as the shared normal forms across the sibling submodules in
`CslibFrontier/Foundations/RingTheory/ChristolFurstenberg/`.

## References

* P. Cartier, *Questions de rationalité des diviseurs en géométrie algébrique*,
  *Bull. Soc. Math. France* **86** (1958), 177–251.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.RingTheory.ChristolAutomaticSeries

open scoped BigOperators

universe u v

/-! ### Formal power series ring and polynomial embedding -/

/-- Formal power series `∑_{n ≥ 0} (f.coeff n) X^n` over `R` equipped with Cauchy convolution,
wrapped as a one-field structure to avoid any instance collision with pointwise multiplication on
`ℕ → R`. -/
@[ext] structure FormalSeries (R : Type u) where
  /-- Coefficient of `X^n`. -/
  coeff : ℕ → R

/-- Coefficient of a truncated polynomial `∑ i ∈ Finset.range N, Polynomial.monomial i (a i)`. -/
theorem coeff_sum_range_monomial {R : Type u} [Semiring R] (N : ℕ) (a : ℕ → R) (n : ℕ) :
    (∑ i ∈ Finset.range N, Polynomial.monomial i (a i)).coeff n = if n < N then a n else 0 := by
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n < N
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp only [Polynomial.coeff_monomial_apply, ↓reduceIte]
    · intro m _ hm
      simp only [Polynomial.coeff_monomial_apply, Ne.symm hm, ↓reduceIte]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr hn))
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hlt : m < N := Finset.mem_range.mp hm
    have hne : m ≠ n := by omega
    simp only [Polynomial.coeff_monomial_apply, Ne.symm hne, ↓reduceIte]

section CommRingSeries

variable {R : Type u} [CommRing R]

private theorem formalSeries_mul_assoc_coeff (f g h : FormalSeries R) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.range (i + 1), f.coeff j * g.coeff (i - j)) * h.coeff (n - i) =
      ∑ j ∈ Finset.range (n + 1),
        f.coeff j * ∑ k ∈ Finset.range (n - j + 1), g.coeff k * h.coeff (n - j - k) := by
  have hL :
      ∑ i ∈ Finset.range (n + 1),
          (∑ j ∈ Finset.range (i + 1), f.coeff j * g.coeff (i - j)) * h.coeff (n - i) =
        ∑ p ∈ (Finset.range (n + 1)).sigma (fun i => Finset.range (i + 1)),
          f.coeff p.snd * g.coeff (p.fst - p.snd) * h.coeff (n - p.fst) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
  have hR :
      ∑ j ∈ Finset.range (n + 1),
          f.coeff j * ∑ k ∈ Finset.range (n - j + 1), g.coeff k * h.coeff (n - j - k) =
        ∑ q ∈ (Finset.range (n + 1)).sigma (fun j => Finset.range (n - j + 1)),
          f.coeff q.fst * g.coeff q.snd * h.coeff (n - q.fst - q.snd) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  rw [hL, hR]
  refine Finset.sum_nbij'
    (fun p : Σ _ : ℕ, ℕ => (⟨p.snd, p.fst - p.snd⟩ : Σ _ : ℕ, ℕ))
    (fun q : Σ _ : ℕ, ℕ => (⟨q.fst + q.snd, q.fst⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    have h1 : p.fst ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
    have h2 : p.snd ≤ p.fst := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · dsimp only
      omega
    · dsimp only
      omega
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
    have h1 : q.fst ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq1)
    have h2 : q.snd ≤ n - q.fst := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq2)
    refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · dsimp only
      omega
    · dsimp only
      omega
  · intro p hp
    have h2 : p.snd ≤ p.fst := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hp).2)
    refine Sigma.ext ?_ (heq_of_eq rfl)
    dsimp only
    omega
  · intro q _
    refine Sigma.ext rfl (heq_of_eq ?_)
    dsimp only
    omega
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
    have h1 : p.fst ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp1)
    have h2 : p.snd ≤ p.fst := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)
    have hsub : n - p.snd - (p.fst - p.snd) = n - p.fst := by omega
    dsimp only
    rw [hsub]

private theorem formalSeries_mul_comm_coeff (f g : FormalSeries R) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i) =
      ∑ i ∈ Finset.range (n + 1), g.coeff i * f.coeff (n - i) := by
  rw [← Finset.sum_range_reflect (fun i => f.coeff i * g.coeff (n - i)) (n + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub1 : n + 1 - 1 - i = n - i := by omega
  have hsub2 : n - (n - i) = i := by omega
  rw [hsub1, hsub2, mul_comm]

private theorem formalSeries_mul_one_coeff (a : FormalSeries R) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), a.coeff i * (if n - i = 0 then (1 : R) else 0) = a.coeff n := by
  rw [Finset.sum_eq_single n]
  · simp only [Nat.sub_self, ↓reduceIte, mul_one]
  · intro i hi hne
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : n - i ≠ 0 := by omega
    simp only [hsub, ↓reduceIte, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self n)))

/-- Computable commutative-ring structure on `FormalSeries R` under coefficientwise addition and
Cauchy convolution `(f * g).coeff n = ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i)`. -/
instance instCommRingFormalSeries : CommRing (FormalSeries R) where
  add f g := ⟨fun n => f.coeff n + g.coeff n⟩
  add_assoc a b c := FormalSeries.ext <| funext fun _ => add_assoc _ _ _
  zero := ⟨fun _ => 0⟩
  zero_add a := FormalSeries.ext <| funext fun _ => zero_add _
  add_zero a := FormalSeries.ext <| funext fun _ => add_zero _
  nsmul n f := ⟨fun k => n • f.coeff k⟩
  nsmul_zero f := FormalSeries.ext <| funext fun _ => zero_nsmul _
  nsmul_succ n f := FormalSeries.ext <| funext fun _ => succ_nsmul _ _
  neg f := ⟨fun n => -f.coeff n⟩
  sub f g := ⟨fun n => f.coeff n - g.coeff n⟩
  sub_eq_add_neg a b := FormalSeries.ext <| funext fun _ => sub_eq_add_neg _ _
  zsmul z f := ⟨fun k => z • f.coeff k⟩
  zsmul_zero' f := FormalSeries.ext <| funext fun _ => zero_zsmul _
  zsmul_succ' n f := FormalSeries.ext <| funext fun k => by
    change ((n.succ : ℤ) • f.coeff k) = ((n : ℤ) • f.coeff k) + f.coeff k
    rw [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n f := FormalSeries.ext <| funext fun k => by
    change (Int.negSucc n • f.coeff k) = -(((n.succ : ℤ)) • f.coeff k)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  neg_add_cancel a := FormalSeries.ext <| funext fun _ => neg_add_cancel _
  add_comm a b := FormalSeries.ext <| funext fun _ => add_comm _ _
  mul f g := ⟨fun n => ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i)⟩
  left_distrib a b c := FormalSeries.ext <| funext fun n => by
    change ∑ i ∈ Finset.range (n + 1), a.coeff i * (b.coeff (n - i) + c.coeff (n - i)) =
      (∑ i ∈ Finset.range (n + 1), a.coeff i * b.coeff (n - i)) +
        ∑ i ∈ Finset.range (n + 1), a.coeff i * c.coeff (n - i)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => left_distrib _ _ _
  right_distrib a b c := FormalSeries.ext <| funext fun n => by
    change ∑ i ∈ Finset.range (n + 1), (a.coeff i + b.coeff i) * c.coeff (n - i) =
      (∑ i ∈ Finset.range (n + 1), a.coeff i * c.coeff (n - i)) +
        ∑ i ∈ Finset.range (n + 1), b.coeff i * c.coeff (n - i)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => right_distrib _ _ _
  zero_mul a := FormalSeries.ext <| funext fun n =>
    show ∑ i ∈ Finset.range (n + 1), (0 : R) * a.coeff (n - i) = 0 from
      Finset.sum_eq_zero fun _ _ => zero_mul _
  mul_zero a := FormalSeries.ext <| funext fun n =>
    show ∑ i ∈ Finset.range (n + 1), a.coeff i * (0 : R) = 0 from
      Finset.sum_eq_zero fun _ _ => mul_zero _
  mul_assoc f g h := FormalSeries.ext <| funext fun n => by
    exact formalSeries_mul_assoc_coeff f g h n
  one := ⟨fun n => if n = 0 then 1 else 0⟩
  one_mul a := FormalSeries.ext <| funext fun n => by
    exact (formalSeries_mul_comm_coeff ⟨fun k => if k = 0 then 1 else 0⟩ a n).trans
      (formalSeries_mul_one_coeff a n)
  mul_one a := FormalSeries.ext <| funext fun n => by
    exact formalSeries_mul_one_coeff a n
  mul_comm f g := FormalSeries.ext <| funext fun n => by
    exact formalSeries_mul_comm_coeff f g n

/-- Coefficient of `X^n` in the zero formal series. -/
@[simp] theorem formalSeries_coeff_zero (n : ℕ) : (0 : FormalSeries R).coeff n = 0 := rfl

/-- Coefficient of `X^n` in the unit formal series `1`. -/
@[simp] theorem formalSeries_coeff_one (n : ℕ) :
    (1 : FormalSeries R).coeff n = if n = 0 then 1 else 0 := rfl

/-- Coefficient of `X^n` in the sum of two formal series. -/
@[simp] theorem formalSeries_coeff_add (f g : FormalSeries R) (n : ℕ) :
    (f + g).coeff n = f.coeff n + g.coeff n := rfl

/-- Coefficient of `X^n` in the negation of a formal series. -/
@[simp] theorem formalSeries_coeff_neg (f : FormalSeries R) (n : ℕ) :
    (-f).coeff n = -f.coeff n := rfl

/-- Coefficient of `X^n` in the difference of two formal series. -/
@[simp] theorem formalSeries_coeff_sub (f g : FormalSeries R) (n : ℕ) :
    (f - g).coeff n = f.coeff n - g.coeff n := rfl

/-- Coefficient of `X^n` in the Cauchy product of two formal series. -/
@[simp] theorem formalSeries_coeff_mul (f g : FormalSeries R) (n : ℕ) :
    (f * g).coeff n = ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i) := rfl

/-- Coefficient of `X^n` in a finite sum of formal series. -/
private theorem formalSeries_coeff_sum {ι : Type*} (s : Finset ι) (F : ι → FormalSeries R) (n : ℕ) :
    (∑ i ∈ s, F i).coeff n = ∑ i ∈ s, (F i).coeff n := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, formalSeries_coeff_zero]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, formalSeries_coeff_add, ih]

/-- For every integral domain `R`, `FormalSeries R` is an integral domain. -/
instance instIsDomainFormalSeries [IsDomain R] : IsDomain (FormalSeries R) := by
  -- Nontriviality follows from comparing constant terms of `0` and `1`.
  have hnt : Nontrivial (FormalSeries R) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h0 := congrArg (fun s : FormalSeries R => s.coeff 0) h
    simp only [formalSeries_coeff_zero, formalSeries_coeff_one, ↓reduceIte] at h0
    exact zero_ne_one h0
  -- No zero divisors: multiply the lowest nonzero terms of `f` and `g`.
  have hnz : NoZeroDivisors (FormalSeries R) := by
    refine ⟨fun {f g} hfg => ?_⟩
    by_contra hne
    push Not at hne
    rcases hne with ⟨hf, hg⟩
    classical
    have hf' : ∃ n, f.coeff n ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf (FormalSeries.ext (funext hall))
    have hg' : ∃ n, g.coeff n ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg (FormalSeries.ext (funext hall))
    let i0 := Nat.find hf'
    let j0 := Nat.find hg'
    have hcoeff : (f * g).coeff (i0 + j0) = f.coeff i0 * g.coeff j0 := by
      rw [formalSeries_coeff_mul, Finset.sum_eq_single i0]
      · simp only [Nat.add_sub_cancel_left]
      · intro i hi hne_i
        have hle : i ≤ i0 + j0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rcases lt_or_gt_of_ne hne_i with hlt | hgt
        · rw [of_not_not fun h => Nat.find_min hf' hlt h, zero_mul]
        · have hjlt : i0 + j0 - i < j0 := by omega
          rw [of_not_not fun h => Nat.find_min hg' hjlt h, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    have hzero : (f * g).coeff (i0 + j0) = 0 := by
      rw [hfg, formalSeries_coeff_zero]
    rw [hcoeff] at hzero
    exact mul_ne_zero (Nat.find_spec hf') (Nat.find_spec hg') hzero
  exact NoZeroDivisors.to_isDomain _

/-- The indeterminate `X` in `FormalSeries R`. -/
@[expose] def seriesX : FormalSeries R :=
  ⟨fun n => if n = 1 then 1 else 0⟩

/-- Coefficient of `X^n` in `seriesX ^ r`. -/
theorem coeff_seriesX_pow (r n : ℕ) :
    (seriesX (R := R) ^ r).coeff n = if n = r then 1 else 0 := by
  induction r generalizing n with
  | zero =>
    rw [pow_zero, formalSeries_coeff_one]
  | succ r ih =>
    rw [pow_succ, formalSeries_coeff_mul]
    by_cases hn : n = r + 1
    · subst hn
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single r]
      · rw [ih r]
        have hsub : r + 1 - r = 1 := by omega
        simp only [↓reduceIte, seriesX, hsub, mul_one]
      · intro i _ hne
        rw [ih i]
        simp only [hne, ↓reduceIte, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
    · simp only [hn, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [ih i]
      by_cases hi : i = r
      · subst hi
        have hsub : n - i ≠ 1 := by omega
        simp only [↓reduceIte, seriesX, hsub, mul_zero]
      · simp only [hi, ↓reduceIte, zero_mul]

/-- Multiplication by `seriesX ^ r` shifts coefficients up by `r` and inserts leading zeros. -/
theorem coeff_seriesX_pow_mul (r : ℕ) (h : FormalSeries R) (n : ℕ) :
    (seriesX ^ r * h).coeff n = if r ≤ n then h.coeff (n - r) else 0 := by
  rw [formalSeries_coeff_mul]
  by_cases hr : r ≤ n
  · simp only [hr, ↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp only [coeff_seriesX_pow, ↓reduceIte, one_mul]
    · intro i _ hne
      simp only [coeff_seriesX_pow, hne, ↓reduceIte, zero_mul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
  · simp only [hr, ↓reduceIte]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hne : i ≠ r := by omega
    simp only [coeff_seriesX_pow, hne, ↓reduceIte, zero_mul]

/-- Injective ring homomorphism embedding `Polynomial R` into `FormalSeries R`. -/
noncomputable def polyToSeries : Polynomial R →+* FormalSeries R where
  toFun p := ⟨p.coeff⟩
  map_one' := FormalSeries.ext <| funext fun _ => Polynomial.coeff_one
  map_mul' p q := by
    ext n
    change (p * q).coeff n = ∑ i ∈ Finset.range (n + 1), p.coeff i * q.coeff (n - i)
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) n]
  map_zero' := FormalSeries.ext <| funext Polynomial.coeff_zero
  map_add' p q := FormalSeries.ext <| funext (Polynomial.coeff_add p q)

/-- Bundled specification of `polyToSeries`: exact coefficient identity, indeterminate
compatibility `polyToSeries X = seriesX`, and injectivity. -/
structure PolyToSeriesSpec (R : Type u) [CommRing R] : Prop where
  /-- Every coefficient of `polyToSeries p` agrees with `p.coeff`. -/
  coeff : ∀ (p : Polynomial R) (n : ℕ), (polyToSeries p).coeff n = p.coeff n
  /-- `polyToSeries` maps `Polynomial.X` to `seriesX`. -/
  map_X : polyToSeries (Polynomial.X : Polynomial R) = seriesX
  /-- `polyToSeries` is injective. -/
  injective : Function.Injective (polyToSeries (R := R))

/-- Coefficient specification, indeterminate compatibility, and injectivity of `polyToSeries`. -/
theorem polyToSeries_spec : PolyToSeriesSpec R where
  coeff _ _ := rfl
  map_X := by
    ext n
    change (Polynomial.X : Polynomial R).coeff n = if n = 1 then 1 else 0
    rw [Polynomial.coeff_X]
  injective p q hpq := by
    ext n
    exact congrArg (fun s => s.coeff n) hpq

/-- Evaluation of a polynomial `P ∈ R[X][Y]` at a formal power series `f ∈ R[[X]]`. -/
@[expose] noncomputable def evalSeriesPoly (P : Polynomial (Polynomial R)) (f : FormalSeries R) :
    FormalSeries R :=
  Polynomial.eval₂ polyToSeries f P

/-- `f ∈ R[[X]]` over an integral domain `R` is algebraic over `R[X]` if `P(X, f(X)) = 0` for
some nonzero `P ∈ R[X][Y]`. -/
-- Integral-domain restriction prevents collapse on rings with zero divisors or nilpotents.
@[expose, nolint unusedArguments] def IsAlgebraicSeries [IsDomain R] (f : FormalSeries R) : Prop :=
  ∃ P : Polynomial (Polynomial R), P ≠ 0 ∧ evalSeriesPoly P f = 0

/-- A formal power series over an integral domain `R` satisfying a trinomial equation
`a(X) * f ^ d + b(X) * f + c(X) = 0` with `d ≥ 2` and `a ≠ 0` is algebraic over `R[X]`. -/
theorem isAlgebraicSeries_of_trinomial_eq [IsDomain R] {a b c : Polynomial R} {d : ℕ}
    (hd : 2 ≤ d) (ha : a ≠ 0)
    {f : FormalSeries R} (heq : polyToSeries a * f ^ d + polyToSeries b * f + polyToSeries c = 0) :
    IsAlgebraicSeries f := by
  let P : Polynomial (Polynomial R) :=
    Polynomial.C a * Polynomial.X ^ d + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hP_ne : P ≠ 0 := fun h0 => ha <| by
    have hcd := congrArg (fun q => q.coeff d) h0
    have hd1 : d ≠ 1 := by omega
    have hd0 : d ≠ 0 := by omega
    dsimp only [P] at hcd
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hcd
    simpa only [hd1, hd0, ↓reduceIte, add_zero] using hcd
  refine ⟨P, hP_ne, ?_⟩
  dsimp only [evalSeriesPoly, P]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X]
  exact heq

end CommRingSeries

/-! ### Exponent dilation, Frobenius identity, and Cartier operators -/

/-- Exponent dilation `f(X^m)` (`m ≠ 0`) inserting zeros at all indices not divisible by `m`. -/
-- Nonzero exponent restricts the public domain so `n / m` never divides by zero.
@[expose, nolint unusedArguments] def seriesDilate {R : Type u} [Zero R] (m : ℕ) [NeZero m]
    (f : FormalSeries R) : FormalSeries R :=
  ⟨fun n => if m ∣ n then f.coeff (n / m) else 0⟩

/-- P. Cartier's section operator `Λ_{q, r}(f) = ∑_{n ≥ 0} f_{q n + r} X^n`. -/
@[expose] def cartierOp {R : Type u} (q r : ℕ) (f : FormalSeries R) : FormalSeries R :=
  ⟨fun n => f.coeff (q * n + r)⟩

/-- Iterated Cartier operator `Λ_{q, k, r}(f) = ∑_{n ≥ 0} f_{q^k n + r} X^n`. -/
@[expose] def cartierIter {R : Type u} (q k r : ℕ) (f : FormalSeries R) : FormalSeries R :=
  ⟨fun n => f.coeff (q ^ k * n + r)⟩

/-- The `q`-kernel of `f : FormalSeries R`: all decimated coefficient sequences
`n ↦ f.coeff (q^k * n + r)` with `k : ℕ` and `r < q^k`. -/
@[expose] def seriesQKernel {R : Type u} (q : ℕ) (f : FormalSeries R) : Set (ℕ → R) :=
  {g : ℕ → R | ∃ k r : ℕ, r < q ^ k ∧ g = fun n => f.coeff (q ^ k * n + r)}

/-- Cartier section of the zero series is zero. -/
theorem cartierOp_zero {R : Type u} [CommRing R] (q r : ℕ) :
    cartierOp q r (0 : FormalSeries R) = 0 :=
  FormalSeries.ext <| funext fun _ => rfl

/-- Cartier section operators commute with finite sums. -/
theorem cartierOp_sum {R : Type u} [CommRing R] {ι : Type*} (s : Finset ι)
    (q r : ℕ) (F : ι → FormalSeries R) :
    cartierOp q r (∑ i ∈ s, F i) = ∑ i ∈ s, cartierOp q r (F i) := by
  ext n
  simp only [cartierOp, formalSeries_coeff_sum]

private theorem coeff_pow_eq_of_eq_le {R : Type u} [CommRing R] (f g : FormalSeries R)
    (m N : ℕ) (hfg : ∀ i ≤ N, f.coeff i = g.coeff i) :
    ∀ i ≤ N, (f ^ m).coeff i = (g ^ m).coeff i := by
  induction m with
  | zero =>
    intro i _
    rw [pow_zero, pow_zero]
  | succ m ih =>
    intro i hi
    rw [pow_succ, pow_succ, formalSeries_coeff_mul, formalSeries_coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [ih j (le_trans hjle hi), hfg (i - j) (le_trans (Nat.sub_le i j) hi)]

private theorem coeff_pow_prime {F : Type u} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (g : FormalSeries F) (n : ℕ) :
    (g ^ p).coeff n = if p ∣ n then (g.coeff (n / p)) ^ p else 0 := by
  -- Truncate `g` to a polynomial of degree `≤ n`, where `g ^ p` agrees with `P ^ p` at `n`.
  let P : Polynomial F := ∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (g.coeff m)
  have hP : ∀ i ≤ n, (polyToSeries P).coeff i = g.coeff i := fun i hi => by
    change P.coeff i = g.coeff i
    rw [coeff_sum_range_monomial]
    simp only [Nat.lt_succ_of_le hi, ↓reduceIte]
  have htrunc := coeff_pow_eq_of_eq_le g (polyToSeries P) p n (fun i hi => (hP i hi).symm) n
    (le_refl n)
  rw [htrunc, ← map_pow]
  change (P ^ p).coeff n = _
  -- Expand `P ^ p` by the Freshman's Dream in characteristic `p`.
  have hPpow : P ^ p = ∑ m ∈ Finset.range (n + 1), Polynomial.monomial (m * p) (g.coeff m ^ p) := by
    dsimp only [P]
    rw [sum_pow_char]
    exact Finset.sum_congr rfl fun _ _ => Polynomial.monomial_pow _ _ _
  rw [hPpow, Polynomial.finsetSum_coeff]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  by_cases hdvd : p ∣ n
  · simp only [hdvd, ↓reduceIte]
    rw [Finset.sum_eq_single (n / p)]
    · have hmul : n / p * p = n := Nat.div_mul_cancel hdvd
      simp only [Polynomial.coeff_monomial_apply, hmul, ↓reduceIte]
    · intro m _ hm
      have hne : m * p ≠ n := fun heq => hm (by rw [← heq, Nat.mul_div_cancel m hp_pos])
      simp only [Polynomial.coeff_monomial_apply, Ne.symm hne, ↓reduceIte]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_self n p))))
  · simp only [hdvd, ↓reduceIte]
    refine Finset.sum_eq_zero fun m _ => ?_
    have hne : m * p ≠ n := fun heq => hdvd ⟨m, by rw [← heq, mul_comm]⟩
    simp only [Polynomial.coeff_monomial_apply, Ne.symm hne, ↓reduceIte]

private theorem coeff_pow_prime_pow {F : Type u} [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (f : FormalSeries F) (t n : ℕ) :
    (f ^ (p ^ t)).coeff n = if p ^ t ∣ n then (f.coeff (n / p ^ t)) ^ (p ^ t) else 0 := by
  induction t generalizing n with
  | zero =>
    simp only [pow_zero, pow_one, one_dvd, ↓reduceIte, Nat.div_one]
  | succ t ih =>
    conv_lhs => rw [pow_succ, pow_mul]
    rw [coeff_pow_prime p]
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    by_cases hpn : p ∣ n
    · simp only [hpn, ↓reduceIte]
      rw [ih (n / p)]
      have hdvd_iff : p ^ t ∣ n / p ↔ p ^ (t + 1) ∣ n := by
        constructor
        · rintro ⟨c, hc⟩
          refine ⟨c, ?_⟩
          calc n = p * (n / p) := (Nat.mul_div_cancel' hpn).symm
            _ = p * (p ^ t * c) := by rw [hc]
            _ = p ^ (t + 1) * c := by rw [pow_succ', mul_assoc]
        · rintro ⟨c, hc⟩
          refine ⟨c, ?_⟩
          have h1 : n = p * (p ^ t * c) := by rw [hc, pow_succ', mul_assoc]
          rw [h1, Nat.mul_div_right _ hp_pos]
      by_cases hpt : p ^ t ∣ n / p
      · have hpt1 : p ^ (t + 1) ∣ n := hdvd_iff.mp hpt
        simp only [hpt, hpt1, ↓reduceIte]
        rw [← pow_mul, ← pow_succ, Nat.div_div_eq_div_mul, mul_comm p (p ^ t), ← pow_succ]
      · have hpt1 : ¬ p ^ (t + 1) ∣ n := fun h => hpt (hdvd_iff.mpr h)
        simp only [hpt, hpt1, ↓reduceIte, zero_pow (Nat.ne_of_gt hp_pos)]
    · have hpt1 : ¬ p ^ (t + 1) ∣ n := fun h =>
        hpn (dvd_trans (dvd_pow_self p (Nat.succ_ne_zero t)) h)
      simp only [hpn, hpt1, ↓reduceIte]

section FiniteFieldSeries

variable {F : Type u} [Field F] [Fintype F]

/-- `f ∈ F[[X]]` satisfies a nontrivial Ore `q`-linearized algebraic relation
`∑_{i = 0}^m c_i(X) f(X)^(q^i) = 0` with `c_i ∈ F[X]` not all zero (`q = Fintype.card F`). -/
@[expose] def IsOreAlgebraicSeries (f : FormalSeries F) : Prop :=
  ∃ (m : ℕ) (c : Fin (m + 1) → Polynomial F),
    (∃ i : Fin (m + 1), c i ≠ 0) ∧
    ∑ i : Fin (m + 1), polyToSeries (c i) * f ^ (Fintype.card F ^ i.val) = 0

private theorem finiteField_pow_card_pow (j : ℕ) (a : F) :
    a ^ (Fintype.card F ^ j) = a := by
  induction j with
  | zero => simp only [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, FiniteField.pow_card]

/-- Iterated Frobenius identity `f(X)^(q^k) = f(X^(q^k))` on `FormalSeries F` over every finite
field `F` of cardinality `q = Fintype.card F` (including non-prime fields `𝔽_{p^e}`) and all
`k : ℕ` (including `k = 0` and `f = 0`). -/
theorem formalSeries_pow_card_pow_eq_dilate (f : FormalSeries F) (k : ℕ) :
    f ^ (Fintype.card F ^ k) = seriesDilate (Fintype.card F ^ k) f := by
  set p := ringChar F
  have : CharP F p := ringChar.charP F
  obtain ⟨e, hp_prime, hcard⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp_prime⟩
  have hqk : Fintype.card F ^ k = p ^ ((e : ℕ) * k) := by
    rw [hcard, pow_mul]
  ext n
  dsimp only [seriesDilate]
  rw [hqk, coeff_pow_prime_pow p f ((e : ℕ) * k) n, ← hqk]
  by_cases hdvd : Fintype.card F ^ k ∣ n
  · simp only [hdvd, ↓reduceIte, finiteField_pow_card_pow]
  · simp only [hdvd, ↓reduceIte]

/-- Iterated Frobenius power is additive on `FormalSeries F`. -/
theorem formalSeries_pow_card_pow_add (u v : FormalSeries F) (t : ℕ) :
    (u + v) ^ (Fintype.card F ^ t) = u ^ (Fintype.card F ^ t) + v ^ (Fintype.card F ^ t) := by
  rw [formalSeries_pow_card_pow_eq_dilate, formalSeries_pow_card_pow_eq_dilate,
    formalSeries_pow_card_pow_eq_dilate]
  ext n
  dsimp only [seriesDilate]
  rw [formalSeries_coeff_add, formalSeries_coeff_add]
  by_cases hd : Fintype.card F ^ t ∣ n
  · simp only [hd, ↓reduceIte]
  · simp only [hd, ↓reduceIte, add_zero]

/-- Iterated Frobenius power commutes with finite sums in `FormalSeries F`. -/
theorem formalSeries_pow_card_pow_sum {ι : Type*} (s : Finset ι) (u : ι → FormalSeries F)
    (t : ℕ) :
    (∑ i ∈ s, u i) ^ (Fintype.card F ^ t) = ∑ i ∈ s, (u i) ^ (Fintype.card F ^ t) := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqt : Fintype.card F ^ t ≠ 0 := pow_ne_zero t (by omega)
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, zero_pow hqt]
  · intro a s' ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, formalSeries_pow_card_pow_add, ih]

/-- Bundled Cartier section decomposition, Frobenius semi-linearity, and LSD composition laws
over a finite field `F` of cardinality `q = Fintype.card F`. -/
structure CartierOpSpec (F : Type u) [Field F] [Fintype F] : Prop where
  /-- One-step `q`-section decomposition `f = ∑_{r < q} X^r * Λ_{q, r}(f)^q`. -/
  section_sum : ∀ f : FormalSeries F,
    f = ∑ r ∈ Finset.range (Fintype.card F),
      seriesX ^ r * cartierOp (Fintype.card F) r f ^ Fintype.card F
  /-- `k`-step `q^k`-section decomposition. -/
  iter_section_sum : ∀ (k : ℕ) (f : FormalSeries F),
    f = ∑ r ∈ Finset.range (Fintype.card F ^ k),
      seriesX ^ r * cartierIter (Fintype.card F) k r f ^ (Fintype.card F ^ k)
  /-- Frobenius semi-linearity `Λ_{q, r}(g^q * h) = g * Λ_{q, r}(h)` for `r < q`. -/
  semilinear : ∀ (r : ℕ), r < Fintype.card F → ∀ g h : FormalSeries F,
    cartierOp (Fintype.card F) r (g ^ Fintype.card F * h) = g * cartierOp (Fintype.card F) r h
  /-- LSD iterated composition law `Λ_{q, s} ∘ Λ_{q, k, r} = Λ_{q, k + 1, q^k s + r}`. -/
  comp_iter : ∀ (k r s : ℕ) (f : FormalSeries F),
    cartierOp (Fintype.card F) s (cartierIter (Fintype.card F) k r f) =
      cartierIter (Fintype.card F) (k + 1) (Fintype.card F ^ k * s + r) f

/-- Exact `q`-section decomposition, Frobenius semi-linearity `Λ_{q, r}(g^q * h) = g * Λ_{q, r}(h)`,
and least-significant-digit iterated composition law for Cartier operators over any finite field
`F` of cardinality `q = Fintype.card F`. -/
theorem cartierOp_section_semilinear_and_iter : CartierOpSpec F := by
  set q := Fintype.card F with hq_def
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq_pos : 0 < q := by omega
  -- Prove the general `k`-step section decomposition by isolating the unique matching residue.
  have hiter_sec : ∀ (k : ℕ) (f : FormalSeries F),
      f = ∑ r ∈ Finset.range (q ^ k), seriesX ^ r * cartierIter q k r f ^ (q ^ k) := by
    intro k f
    have hqk_pos : 0 < q ^ k := pow_pos hq_pos k
    ext n
    rw [formalSeries_coeff_sum, Finset.sum_eq_single (n % q ^ k)]
    · rw [coeff_seriesX_pow_mul, formalSeries_pow_card_pow_eq_dilate]
      have hrem_le : n % q ^ k ≤ n := Nat.mod_le n (q ^ k)
      have hsub_eq : n - n % q ^ k = q ^ k * (n / q ^ k) := by
        have hdm := Nat.div_add_mod n (q ^ k)
        omega
      simp only [hrem_le, ↓reduceIte]
      dsimp only [seriesDilate, cartierIter]
      rw [← hq_def, hsub_eq]
      simp only [dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ hqk_pos, Nat.div_add_mod]
    · intro r hr hne
      have hrlt : r < q ^ k := Finset.mem_range.mp hr
      rw [coeff_seriesX_pow_mul, formalSeries_pow_card_pow_eq_dilate]
      by_cases hle : r ≤ n
      · simp only [hle, ↓reduceIte, seriesDilate]
        rw [← hq_def]
        have hndvd : ¬ q ^ k ∣ n - r := by
          rintro ⟨t, ht⟩
          have hn_eq : n = q ^ k * t + r := by omega
          apply hne
          rw [hn_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hrlt]
        simp only [hndvd, ↓reduceIte]
      · simp only [hle, ↓reduceIte]
    · intro hmem
      exact False.elim (hmem (Finset.mem_range.mpr (Nat.mod_lt n hqk_pos)))
  refine ⟨fun f => by simpa only [pow_one, cartierIter, cartierOp] using hiter_sec 1 f,
    hiter_sec, ?_, ?_⟩
  -- Frobenius semi-linearity: filter the Cauchy sum to indices divisible by `q` and reindex.
  · intro r hr g h
    rw [← hq_def] at hr ⊢
    ext n
    have hgq : g ^ q = seriesDilate q g := by
      simpa only [pow_one, ← hq_def] using formalSeries_pow_card_pow_eq_dilate g 1
    simp only [cartierOp, hgq, formalSeries_coeff_mul]
    have hfilt :
        ∑ i ∈ Finset.range (q * n + r + 1),
            (seriesDilate q g).coeff i * h.coeff (q * n + r - i) =
          ∑ i ∈ (Finset.range (q * n + r + 1)).filter (fun i => q ∣ i),
            (seriesDilate q g).coeff i * h.coeff (q * n + r - i) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [seriesDilate]
      by_cases hd : q ∣ i
      · simp only [hd, ↓reduceIte]
      · simp only [hd, ↓reduceIte, zero_mul]
    rw [hfilt]
    refine Finset.sum_nbij' (fun i => i / q) (fun j => q * j) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, ⟨j, rfl⟩⟩
      have hle : q * j ≤ q * n + r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
      have hjl : j ≤ n := by nlinarith
      rw [Nat.mul_div_right j hq_pos]
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hjl)
    · intro j hj
      have hjl : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ⟨j, rfl⟩⟩
      nlinarith
    · intro i hi
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hi).right
    · intro j _
      exact Nat.mul_div_right j hq_pos
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, ⟨j, rfl⟩⟩
      have hle : q * j ≤ q * n + r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hir)
      have hjl : j ≤ n := by nlinarith
      have hsub : q * n + r - q * j = q * (n - j) + r := by
        have h1 : q * j ≤ q * n := Nat.mul_le_mul_left q hjl
        rw [Nat.mul_sub_left_distrib]
        omega
      simp only [seriesDilate, dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ hq_pos, hsub]
  -- LSD composition law follows directly from expanding `q ^ k * (q * n + s) + r`.
  · intro k r s f
    ext n
    simp only [cartierOp, cartierIter]
    congr 1
    ring

end FiniteFieldSeries

end Cslib.RingTheory.ChristolAutomaticSeries
