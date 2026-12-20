/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.Weighted.Rat
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Algebra.TotalMonoidAlgebra.Defs
public import Mathlib.Computability.Language
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Formal power series semirings, proper star, and Mathlib bridges

Algebraic API for non-commutative formal power series `Cslib.Automata.Weighted.Series F Ω` over an
arbitrary semiring `F`, following Kuich's treatment in the *Handbook of Formal Languages*
[Kuich1997] (Volume 1, Chapter 9, pp. 609–677), and direct comparisons with Mathlib's algebraic
and language-theoretic APIs:

* **Non-commutative total monoid algebra (`TotalMonoidAlgebra F (FreeMonoid Ω)`):** equipping
  `FreeMonoid Ω` with its word-splitting multiplicative antidiagonal
  (`instHasMulAntidiagonalFreeMonoid`) identifies `Series F Ω` with Mathlib's
  `TotalMonoidAlgebra F (FreeMonoid Ω)`, transferring the semiring laws for `Series.mul` and
  `Series.one` without duplicating algebra proofs.
* **Proper (quasiregular) series and star (`Series.IsProper`, `Series.kstar`):** for any proper
  series (`f [] = 0`) over an arbitrary semiring `F`, `Series.kstar f` satisfies both left and
  right star equations, gives the unique solution to linear fixed-point equations (Arden's lemma
  for formal power series), agrees coefficientwise with the locally finite geometric series
  `∑ n ≤ |w|, f ^ n`, and over any ring `F` is the two-sided inverse of `1 - f`.
* **Univariate power series (`PowerSeries F`):** on `Ω = Unit`, `Series.toPowerSeries` identifies
  Cauchy product with multiplication in `PowerSeries F` and, over any ring `F`, identifies proper
  `Series.kstar f` with `PowerSeries.invOfUnit (1 - toPowerSeries f) 1`.
* **Boolean semiring and languages (`BoolSemiring`, `Language Ω`):** `BoolSemiring` carries the
  two-element idempotent commutative semiring `({0, 1}, ∨, ∧, 0, 1)` (distinct from Mathlib's
  `BooleanRing Bool`, whose addition is `xor`), and `Series.supportLang` identifies series
  operations—including `Series.kstar`—with Mathlib's `Language` operations.

## Main definitions

* `Cslib.Automata.Weighted.instHasMulAntidiagonalFreeMonoid`: word-splitting antidiagonal on
  `FreeMonoid Ω` (scoped instance).
* `Cslib.Automata.Weighted.Series.toTotalMonoidAlgebra`: additive equivalence to
  `TotalMonoidAlgebra F (FreeMonoid Ω)`.
* `Cslib.Automata.Weighted.Series.pow`: Cauchy powers of a series.
* `Cslib.Automata.Weighted.Series.IsProper`: proper (quasiregular) series (`f [] = 0`).
* `Cslib.Automata.Weighted.Series.toPowerSeries`: equivalence `Series F Unit ≃+ PowerSeries F`.
* `Cslib.Automata.Weighted.BoolSemiring`: the two-element Boolean semiring `(∨, ∧)`.
* `Cslib.Automata.Weighted.Series.supportLang`, `Cslib.Automata.Weighted.Series.ofLanguage`:
  correspondence between Boolean series and `Language Ω`.

## Main results

* `Series.toTotalMonoidAlgebra_mul`, `Series.toTotalMonoidAlgebra_one`,
  `Series.toTotalMonoidAlgebra_letter`: `Series` Cauchy product and unit match
  `TotalMonoidAlgebra F (FreeMonoid Ω)`.
* `Series.eq_mul_add_iff`, `Series.eq_add_mul_iff`: unique fixed-point (Arden) characterizations
  of proper star over any semiring.
* `Series.kstar_eq_sum_pow`: locally finite geometric-series expansion of proper star.
* `Series.one_sub_mul_kstar`, `Series.kstar_mul_one_sub`: two-sided inversion over any ring.
* `Series.toPowerSeries_kstar`: identification with `PowerSeries.invOfUnit` over any ring.
* `Series.supportLang_mul`, `Series.supportLang_kstar`: identification with `Language` product
  and Kleene star over `BoolSemiring`.

## References

* [W. Kuich, *Semirings and Formal Power Series: Their Relevance to Formal Languages and Automata
  Theory*][Kuich1997], Volume 1, Chapter 9, pp. 609–677.
-/

public section

namespace Cslib.Automata.Weighted

open Finset
open scoped Computability

section Antidiagonal

/-- Scoped `DecidableEq` instance for `FreeMonoid Ω`, avoiding clashes with future Mathlib
instances. -/
scoped instance instDecidableEqFreeMonoid {Ω : Type*} [DecidableEq Ω] :
    DecidableEq (FreeMonoid Ω) :=
  fun a b => decidable_of_iff (a.toList = b.toList) ⟨FreeMonoid.ext, congrArg FreeMonoid.toList⟩

/-- Multiplicative antidiagonal on `FreeMonoid Ω`, enumerating all `(u, v)` with `u * v = w` via
prefix/suffix cuts (scoped instance to avoid clashing with future Mathlib instances). -/
scoped instance instHasMulAntidiagonalFreeMonoid (Ω : Type*) :
    Finset.HasMulAntidiagonal (FreeMonoid Ω) where
  mulAntidiagonal w :=
    (Finset.univ : Finset (Fin (w.toList.length + 1))).map
      ⟨fun k => (FreeMonoid.ofList (w.toList.take k.val), FreeMonoid.ofList (w.toList.drop k.val)),
        fun k₁ k₂ h => by
          have htake : w.toList.take k₁.val = w.toList.take k₂.val :=
            congrArg (fun p => FreeMonoid.toList p.1) h
          have hlen := congrArg List.length htake
          simp only [List.length_take] at hlen
          exact Fin.ext (by omega)⟩
  mem_mulAntidiagonal {w} {p} := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      refine FreeMonoid.ext ?_
      change w.toList.take k.val ++ w.toList.drop k.val = w.toList
      exact List.take_append_drop k.val w.toList
    · intro h
      have hlist : p.1.toList ++ p.2.toList = w.toList := by
        simpa [FreeMonoid.toList_mul] using congrArg FreeMonoid.toList h
      refine ⟨⟨p.1.toList.length, by rw [← hlist, List.length_append]; omega⟩, ?_⟩
      refine Prod.ext (FreeMonoid.ext ?_) (FreeMonoid.ext ?_)
      · change w.toList.take p.1.toList.length = p.1.toList
        rw [← hlist, List.take_left]
      · change w.toList.drop p.1.toList.length = p.2.toList
        rw [← hlist, List.drop_left]

end Antidiagonal

namespace Series

section TotalMonoidAlgebra

variable {F : Type*} [Semiring F] {Ω : Type*}

/-- Additive equivalence between `Series F Ω` and Mathlib's `TotalMonoidAlgebra F (FreeMonoid Ω)`.
-/
@[expose] noncomputable def toTotalMonoidAlgebra :
    Series F Ω ≃+ TotalMonoidAlgebra F (FreeMonoid Ω) where
  toFun f := TotalMonoidAlgebra.ofCoeff (f ∘ FreeMonoid.toList)
  invFun s w := s.coeff (FreeMonoid.ofList w)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] theorem coeff_toTotalMonoidAlgebra (f : Series F Ω) (w : FreeMonoid Ω) :
    (toTotalMonoidAlgebra f).coeff w = f w.toList := rfl

@[simp] theorem toTotalMonoidAlgebra_smul (c : F) (f : Series F Ω) :
    toTotalMonoidAlgebra (c • f) = c • toTotalMonoidAlgebra f := rfl

theorem toTotalMonoidAlgebra_one [DecidableEq Ω] :
    toTotalMonoidAlgebra (Series.one : Series F Ω) = 1 := by
  ext w
  rw [coeff_toTotalMonoidAlgebra, TotalMonoidAlgebra.one_def,
    TotalMonoidAlgebra.coeff_single_apply, Series.one]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · exact FreeMonoid.ext (by simpa [FreeMonoid.toList_one] using h.symm)
  · simpa [FreeMonoid.toList_one] using (congrArg FreeMonoid.toList h).symm

theorem toTotalMonoidAlgebra_mul (f g : Series F Ω) :
    toTotalMonoidAlgebra (Series.mul f g) =
      toTotalMonoidAlgebra f * toTotalMonoidAlgebra g := by
  ext w
  rw [coeff_toTotalMonoidAlgebra, TotalMonoidAlgebra.coeff_mul]
  change ∑ k ∈ range (w.toList.length + 1), f (w.toList.take k) * g (w.toList.drop k) =
    ∑ p ∈ Finset.mulAntidiagonal w, (toTotalMonoidAlgebra f).coeff p.1 *
      (toTotalMonoidAlgebra g).coeff p.2
  rw [Finset.mulAntidiagonal, instHasMulAntidiagonalFreeMonoid, Finset.sum_map]
  exact (Fin.sum_univ_eq_sum_range
    (fun k => f (w.toList.take k) * g (w.toList.drop k)) (w.toList.length + 1)).symm

theorem toTotalMonoidAlgebra_letter [DecidableEq Ω] (a : Ω) :
    toTotalMonoidAlgebra (Series.letter a : Series F Ω) =
      TotalMonoidAlgebra.of F (FreeMonoid Ω) (FreeMonoid.of a) := by
  ext w
  rw [coeff_toTotalMonoidAlgebra, TotalMonoidAlgebra.of_apply,
    TotalMonoidAlgebra.coeff_single_apply, Series.letter]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · exact FreeMonoid.ext (by rw [FreeMonoid.toList_of]; exact h.symm)
  · rw [← h, FreeMonoid.toList_of]

theorem mul_assoc (f g h : Series F Ω) :
    mul (mul f g) h = mul f (mul g h) := by
  apply toTotalMonoidAlgebra.injective
  simp only [toTotalMonoidAlgebra_mul, _root_.mul_assoc]

theorem one_mul (f : Series F Ω) : mul one f = f := by
  classical
  apply toTotalMonoidAlgebra.injective
  rw [toTotalMonoidAlgebra_mul, toTotalMonoidAlgebra_one, _root_.one_mul]

theorem mul_one (f : Series F Ω) : mul f one = f := by
  classical
  apply toTotalMonoidAlgebra.injective
  rw [toTotalMonoidAlgebra_mul, toTotalMonoidAlgebra_one, _root_.mul_one]

theorem zero_mul (f : Series F Ω) : mul 0 f = 0 := by
  apply toTotalMonoidAlgebra.injective
  rw [toTotalMonoidAlgebra_mul, map_zero, MulZeroClass.zero_mul]

theorem mul_zero (f : Series F Ω) : mul f 0 = 0 := by
  apply toTotalMonoidAlgebra.injective
  rw [toTotalMonoidAlgebra_mul, map_zero, MulZeroClass.mul_zero]

theorem add_mul (f g h : Series F Ω) : mul (f + g) h = mul f h + mul g h := by
  apply toTotalMonoidAlgebra.injective
  simp only [toTotalMonoidAlgebra_mul, map_add, _root_.add_mul]

theorem mul_add (f g h : Series F Ω) : mul f (g + h) = mul f g + mul f h := by
  apply toTotalMonoidAlgebra.injective
  simp only [toTotalMonoidAlgebra_mul, map_add, _root_.mul_add]

theorem sum_mul {ι : Type*} (s : Finset ι) (f : ι → Series F Ω) (g : Series F Ω) :
    mul (∑ i ∈ s, f i) g = ∑ i ∈ s, mul (f i) g := by
  apply toTotalMonoidAlgebra.injective
  simp only [toTotalMonoidAlgebra_mul, map_sum, Finset.sum_mul]

theorem mul_sum {ι : Type*} (f : Series F Ω) (s : Finset ι) (g : ι → Series F Ω) :
    mul f (∑ i ∈ s, g i) = ∑ i ∈ s, mul f (g i) := by
  apply toTotalMonoidAlgebra.injective
  simp only [toTotalMonoidAlgebra_mul, map_sum, Finset.mul_sum]

theorem smul_mul (c : F) (f g : Series F Ω) : mul (c • f) g = c • mul f g := by
  funext w
  simp [mul, Finset.mul_sum, _root_.mul_assoc]

theorem mul_const_one (f : Series F Ω) (c : F) (w : List Ω) :
    mul f (c • one) w = f w * c := by
  rw [mul, Finset.sum_eq_single w.length]
  · simp [one]
  · intro k hk hne
    rw [mem_range] at hk
    have hdrop : w.drop k ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_drop, List.length_nil] at this
      omega
    simp [one, hdrop]
  · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self _)) h

/-- Cauchy powers `f ^ n` of a formal power series. -/
@[expose] def pow (f : Series F Ω) : ℕ → Series F Ω
  | 0 => one
  | n + 1 => mul (pow f n) f

theorem toTotalMonoidAlgebra_pow [DecidableEq Ω] (f : Series F Ω) (n : ℕ) :
    toTotalMonoidAlgebra (pow f n) = toTotalMonoidAlgebra f ^ n := by
  induction n with
  | zero => exact toTotalMonoidAlgebra_one
  | succ n ih => rw [pow, toTotalMonoidAlgebra_mul, ih, _root_.pow_succ]

theorem pow_succ_left (f : Series F Ω) (n : ℕ) :
    pow f (n + 1) = mul f (pow f n) := by
  induction n with
  | zero => simp only [pow, one_mul, mul_one]
  | succ n ih =>
    calc pow f (n + 2) = mul (pow f (n + 1)) f := rfl
      _ = mul (mul f (pow f n)) f := by rw [ih]
      _ = mul f (pow f (n + 1)) := by rw [mul_assoc]; rfl

end TotalMonoidAlgebra

section Proper

variable {F : Type*} [Semiring F] {Ω : Type*}

/-- A formal power series is *proper* (Kuich's *quasiregular*) when its constant term vanishes. -/
@[expose] def IsProper (f : Series F Ω) : Prop := f [] = 0

theorem IsProper.nil {f : Series F Ω} (hf : IsProper f) : f [] = 0 := hf

theorem isProper_zero : IsProper (0 : Series F Ω) := rfl

theorem isProper_ne (f : Series F Ω) : IsProper (ne f) := by
  simp [IsProper, ne]

theorem ne_eq_self {f : Series F Ω} (hf : IsProper f) : ne f = f := by
  funext o
  cases o with
  | nil => simp [ne, hf.nil]
  | cons a o => simp [ne]

theorem isProper_letter [DecidableEq Ω] (a : Ω) : IsProper (letter a : Series F Ω) := by
  simp [IsProper, letter]

theorem isProper_add {f g : Series F Ω} (hf : IsProper f) (hg : IsProper g) :
    IsProper (f + g) := by
  simp [IsProper, hf.nil, hg.nil]

theorem isProper_smul (c : F) {f : Series F Ω} (hf : IsProper f) : IsProper (c • f) := by
  simp [IsProper, hf.nil]

theorem isProper_sum {ι : Type*} (s : Finset ι) {f : ι → Series F Ω}
    (hf : ∀ i ∈ s, IsProper (f i)) : IsProper (∑ i ∈ s, f i) := by
  simp only [IsProper, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => (hf i hi).nil

theorem isProper_mul_left {f : Series F Ω} (hf : IsProper f) (g : Series F Ω) :
    IsProper (mul f g) := by
  simp [IsProper, mul_nil, hf.nil]

theorem isProper_mul_right (f : Series F Ω) {g : Series F Ω} (hg : IsProper g) :
    IsProper (mul f g) := by
  simp [IsProper, mul_nil, hg.nil]

theorem kstar_ne (f : Series F Ω) : kstar (ne f) = kstar f := by
  funext o
  induction hn : o.length using Nat.strong_induction_on generalizing o with
  | ind n ih =>
    cases o with
    | nil => simp [kstar_nil]
    | cons a o =>
      rw [kstar_cons, kstar_cons]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      have hlen : (o.drop k).length < n := by
        rw [← hn, List.length_cons, List.length_drop]
        omega
      rw [ih _ hlen (o.drop k) rfl]
      simp [ne]

/-- Left star equation for a proper series over any semiring. -/
theorem kstar_eq_one_add_mul {f : Series F Ω} (hf : IsProper f) :
    kstar f = one + mul f (kstar f) := by
  simpa [ne_eq_self hf] using kstar_eq f

/-- **Arden's lemma (left linear fixed point)** for formal power series over any semiring:
when `f` is proper, `g = f · g + h` has the unique solution `g = f* · h`. -/
theorem eq_mul_add_iff {f g h : Series F Ω} (hf : IsProper f) :
    g = mul f g + h ↔ g = mul (kstar f) h := by
  constructor
  · intro hg
    let g' : Series F Ω := mul (kstar f) h
    have hsol : g' = mul f g' + h := by
      dsimp only [g']
      conv_lhs => rw [kstar_eq_one_add_mul hf, add_mul, one_mul, mul_assoc, add_comm]
    change g = g'
    funext w
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      have h1 := congrFun hg w
      have h2 := congrFun hsol w
      simp only [Pi.add_apply, mul] at h1 h2
      rw [Finset.sum_range_succ'] at h1 h2
      simp only [List.take_zero, List.drop_zero, hf.nil, MulZeroClass.zero_mul, add_zero] at h1 h2
      rw [h1, h2]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [ih (w.drop (k + 1)).length (by simp [← hn]; omega) (w.drop (k + 1)) rfl]
  · rintro rfl
    conv_lhs => rw [kstar_eq_one_add_mul hf, add_mul, one_mul, mul_assoc, add_comm]

/-- Right star equation for a proper series over any semiring. -/
theorem kstar_eq_one_add_kstar_mul {f : Series F Ω} (hf : IsProper f) :
    kstar f = one + mul (kstar f) f := by
  have heq : one + mul (kstar f) f = mul f (one + mul (kstar f) f) + one := by
    calc one + mul (kstar f) f
        = one + mul (one + mul f (kstar f)) f := by rw [← kstar_eq_one_add_mul hf]
      _ = one + (f + mul f (mul (kstar f) f)) := by rw [add_mul, one_mul, mul_assoc]
      _ = (mul f one + mul f (mul (kstar f) f)) + one := by rw [mul_one, add_comm]
      _ = mul f (one + mul (kstar f) f) + one := by rw [← mul_add]
  have h := (eq_mul_add_iff hf).1 heq
  rw [mul_one] at h
  exact h.symm

/-- **Arden's lemma (right linear fixed point)** for formal power series over any semiring:
when `f` is proper, `g = g · f + h` has the unique solution `g = h · f*`. -/
theorem eq_add_mul_iff {f g h : Series F Ω} (hf : IsProper f) :
    g = mul g f + h ↔ g = mul h (kstar f) := by
  constructor
  · intro hg
    let g' : Series F Ω := mul h (kstar f)
    have hsol : g' = mul g' f + h := by
      dsimp only [g']
      conv_lhs => rw [kstar_eq_one_add_kstar_mul hf, mul_add, mul_one, ← mul_assoc, add_comm]
    change g = g'
    funext w
    induction hn : w.length using Nat.strong_induction_on generalizing w with
    | ind n ih =>
      have h1 := congrFun hg w
      have h2 := congrFun hsol w
      simp only [Pi.add_apply, mul] at h1 h2
      rw [Finset.sum_range_succ] at h1 h2
      simp only [List.take_length, List.drop_length, hf.nil, MulZeroClass.mul_zero,
        add_zero] at h1 h2
      rw [h1, h2]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [ih (w.take k).length (by rw [List.length_take]; omega) (w.take k) rfl]
  · rintro rfl
    conv_lhs => rw [kstar_eq_one_add_kstar_mul hf, mul_add, mul_one, ← mul_assoc, add_comm]

theorem pow_eq_zero_of_length_lt {f : Series F Ω} (hf : IsProper f) :
    ∀ {n : ℕ} {w : List Ω}, w.length < n → pow f n w = 0
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, w, h => by
    rw [pow, mul]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [mem_range] at hk
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl | hlt
    · simp [hf.nil]
    · have hlen : (w.take k).length < n := by rw [List.length_take]; omega
      rw [pow_eq_zero_of_length_lt hf hlen, MulZeroClass.zero_mul]

/-- **Locally finite geometric-series expansion**: for a proper series `f`, the coefficient of
`f*` at `w` equals the finite sum `∑ n ≤ N, (f ^ n) w` for every `N ≥ w.length`. -/
theorem kstar_eq_sum_pow {f : Series F Ω} (hf : IsProper f) (w : List Ω) {N : ℕ}
    (hN : w.length ≤ N) :
    kstar f w = ∑ n ∈ range (N + 1), pow f n w := by
  let S : Series F Ω := fun u => ∑ n ∈ range (u.length + 1), pow f n u
  have hstab : ∀ (u : List Ω) {M : ℕ}, u.length ≤ M →
      ∑ n ∈ range (M + 1), pow f n u = S u := fun u M hM => by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hM)) fun n hn hnot => ?_
    rw [mem_range] at hn hnot
    exact pow_eq_zero_of_length_lt hf (by omega)
  have hfix : S = mul f S + one := by
    funext u
    have hmul : mul f S u = ∑ n ∈ range (u.length + 1), pow f (n + 1) u := by
      simp only [mul]
      calc ∑ k ∈ range (u.length + 1), f (u.take k) * S (u.drop k)
          = ∑ k ∈ range (u.length + 1),
              f (u.take k) * ∑ n ∈ range (u.length + 1), pow f n (u.drop k) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hstab (u.drop k) (by simp)]
        _ = ∑ n ∈ range (u.length + 1),
              ∑ k ∈ range (u.length + 1), f (u.take k) * pow f n (u.drop k) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
        _ = ∑ n ∈ range (u.length + 1), pow f (n + 1) u := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [pow_succ_left]; rfl
    rw [Pi.add_apply, hmul, ← hstab u (Nat.le_succ _), Finset.sum_range_succ']
    rfl
  have hS : S = kstar f := by
    have h := (eq_mul_add_iff hf).1 hfix
    rwa [mul_one] at h
  rw [← hS, hstab w hN]

end Proper

section Ring

variable {F : Type*} [Ring F] {Ω : Type*}

/-- Over any ring, `1 - f` has right inverse `f*` in `TotalMonoidAlgebra F (FreeMonoid Ω)` when
`f` is proper. -/
theorem one_sub_mul_kstar [DecidableEq Ω] {f : Series F Ω} (hf : IsProper f) :
    (1 - toTotalMonoidAlgebra f) * toTotalMonoidAlgebra (kstar f) = 1 := by
  rw [sub_mul, _root_.one_mul, ← toTotalMonoidAlgebra_mul, sub_eq_iff_eq_add,
    ← toTotalMonoidAlgebra_one, ← map_add, ← kstar_eq_one_add_mul hf]

/-- Over any ring, `1 - f` has left inverse `f*` in `TotalMonoidAlgebra F (FreeMonoid Ω)` when
`f` is proper. -/
theorem kstar_mul_one_sub [DecidableEq Ω] {f : Series F Ω} (hf : IsProper f) :
    toTotalMonoidAlgebra (kstar f) * (1 - toTotalMonoidAlgebra f) = 1 := by
  rw [mul_sub, _root_.mul_one, ← toTotalMonoidAlgebra_mul, sub_eq_iff_eq_add,
    ← toTotalMonoidAlgebra_one, ← map_add, ← kstar_eq_one_add_kstar_mul hf]

end Ring

section UnivariatePowerSeries

variable {F : Type*}

/-- Additive equivalence between unary formal power series `Series F Unit` and Mathlib's
univariate `PowerSeries F`. -/
@[expose] noncomputable def toPowerSeries [Semiring F] : Series F Unit ≃+ PowerSeries F where
  toFun f := PowerSeries.mk fun n => f (List.replicate n ())
  invFun φ w := PowerSeries.coeff w.length φ
  left_inv f := by
    funext w
    change PowerSeries.coeff w.length (PowerSeries.mk fun n => f (List.replicate n ())) = f w
    rw [PowerSeries.coeff_mk]
    congr 1
    exact (List.eq_replicate_iff.2 ⟨rfl, fun _ _ => rfl⟩).symm
  right_inv φ := by
    ext n
    change PowerSeries.coeff n
      (PowerSeries.mk fun k => PowerSeries.coeff (List.replicate k ()).length φ) = _
    simp
  map_add' f g := by
    ext n
    simp

@[simp] theorem coeff_toPowerSeries [Semiring F] (f : Series F Unit) (n : ℕ) :
    PowerSeries.coeff n (toPowerSeries f) = f (List.replicate n ()) := by
  change PowerSeries.coeff n (PowerSeries.mk fun k => f (List.replicate k ())) = _
  exact PowerSeries.coeff_mk n _

theorem toPowerSeries_one [Semiring F] :
    toPowerSeries (one : Series F Unit) = 1 := by
  ext n
  rw [coeff_toPowerSeries, PowerSeries.coeff_one, one]
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · simpa using congrArg List.length h
  · simp [h]

theorem toPowerSeries_mul [Semiring F] (f g : Series F Unit) :
    toPowerSeries (mul f g) = toPowerSeries f * toPowerSeries g := by
  ext n
  rw [coeff_toPowerSeries, PowerSeries.coeff_mul, mul, List.length_replicate,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      PowerSeries.coeff i (toPowerSeries f) * PowerSeries.coeff j (toPowerSeries g))]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  rw [coeff_toPowerSeries, coeff_toPowerSeries, List.take_replicate, List.drop_replicate,
    Nat.min_eq_left (Nat.le_of_lt_succ hk)]

/-- On a unary alphabet over any ring `F`, the proper star `Series.kstar f` agrees with Mathlib's
`PowerSeries.invOfUnit (1 - toPowerSeries f) 1`. -/
theorem toPowerSeries_kstar [Ring F] {f : Series F Unit} (hf : IsProper f) :
    toPowerSeries (kstar f) = PowerSeries.invOfUnit (1 - toPowerSeries f) 1 := by
  have hconst : PowerSeries.constantCoeff (1 - toPowerSeries f) = ((1 : Fˣ) : F) := by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_toPowerSeries]
    simpa using hf.nil
  have hmul : (1 - toPowerSeries f) * toPowerSeries (kstar f) = 1 := by
    rw [sub_mul, _root_.one_mul, ← toPowerSeries_mul, sub_eq_iff_eq_add,
      ← toPowerSeries_one, ← map_add, ← kstar_eq_one_add_mul hf]
  calc toPowerSeries (kstar f)
      = 1 * toPowerSeries (kstar f) := (_root_.one_mul _).symm
    _ = (PowerSeries.invOfUnit (1 - toPowerSeries f) 1 * (1 - toPowerSeries f)) *
          toPowerSeries (kstar f) := by rw [PowerSeries.invOfUnit_mul _ 1 hconst]
    _ = PowerSeries.invOfUnit (1 - toPowerSeries f) 1 := by
        rw [_root_.mul_assoc, hmul, _root_.mul_one]

end UnivariatePowerSeries

end Series

section BoolSemiring

/-- The two-element Boolean semiring `({0, 1}, ∨, ∧, 0, 1)`, distinct from Mathlib's
`BooleanRing Bool` (whose addition is `xor`). -/
@[ext]
structure BoolSemiring where
  /-- Underlying Boolean truth value. -/
  val : Bool
deriving DecidableEq, Fintype

namespace BoolSemiring

instance : CommSemiring BoolSemiring where
  zero := ⟨false⟩
  one := ⟨true⟩
  add a b := ⟨a.val || b.val⟩
  mul a b := ⟨a.val && b.val⟩
  add_assoc a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  zero_add a := by rcases a with ⟨_ | _⟩ <;> rfl
  add_zero a := by rcases a with ⟨_ | _⟩ <;> rfl
  add_comm a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl
  nsmul n a := if n = 0 then ⟨false⟩ else a
  nsmul_zero _ := rfl
  nsmul_succ n a := by cases n <;> rcases a with ⟨_ | _⟩ <;> rfl
  left_distrib a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  right_distrib a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  zero_mul a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_zero a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_assoc a b c := by
    rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rcases c with ⟨_ | _⟩ <;> rfl
  one_mul a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_one a := by rcases a with ⟨_ | _⟩ <;> rfl
  mul_comm a b := by rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩ <;> rfl

instance : IdemCommSemiring BoolSemiring :=
  { IdemSemiring.ofSemiring (fun a : BoolSemiring => by rcases a with ⟨_ | _⟩ <;> rfl) with
    mul_comm := _root_.mul_comm }

theorem zero_ne_one : (0 : BoolSemiring) ≠ 1 := by
  intro h
  exact Bool.false_ne_true (congrArg BoolSemiring.val h)

theorem eq_zero_or_eq_one (a : BoolSemiring) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

@[simp] theorem add_eq_one_iff {a b : BoolSemiring} : a + b = 1 ↔ a = 1 ∨ b = 1 := by
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
  · exact ⟨fun h => absurd h zero_ne_one,
      fun h => by rcases h with h | h <;> exact absurd h zero_ne_one⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => rfl⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩

@[simp] theorem mul_eq_one_iff {a b : BoolSemiring} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases a with ⟨_ | _⟩ <;> rcases b with ⟨_ | _⟩
  · exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h.1 zero_ne_one⟩
  · exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h.1 zero_ne_one⟩
  · exact ⟨fun h => absurd h zero_ne_one, fun h => absurd h.2 zero_ne_one⟩
  · exact ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl⟩

theorem sum_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    (∑ i ∈ s, f i) = 1 ↔ ∃ i ∈ s, f i = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero_ne_one]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_eq_one_iff, ih]
    simp

end BoolSemiring

namespace Series

/-- The support language `{w | f w = 1}` of a Boolean-valued formal power series. -/
@[expose] def supportLang {Ω : Type*} (f : Series BoolSemiring Ω) : Language Ω :=
  {w | f w = 1}

/-- The Boolean-valued indicator series of a formal language. -/
@[expose] noncomputable def ofLanguage {Ω : Type*} (L : Language Ω) : Series BoolSemiring Ω :=
  open scoped Classical in fun w => if w ∈ L then 1 else 0

@[simp] theorem mem_supportLang {Ω : Type*} {f : Series BoolSemiring Ω} {w : List Ω} :
    w ∈ supportLang f ↔ f w = 1 := Iff.rfl

@[simp] theorem supportLang_ofLanguage {Ω : Type*} (L : Language Ω) :
    supportLang (ofLanguage L) = L := by
  classical
  ext w
  by_cases h : w ∈ L <;> simp [ofLanguage, h, BoolSemiring.zero_ne_one]

@[simp] theorem ofLanguage_supportLang {Ω : Type*} (f : Series BoolSemiring Ω) :
    ofLanguage (supportLang f) = f := by
  classical
  funext w
  rcases BoolSemiring.eq_zero_or_eq_one (f w) with h | h <;>
    simp [ofLanguage, h, BoolSemiring.zero_ne_one]

@[simp] theorem supportLang_zero {Ω : Type*} :
    supportLang (0 : Series BoolSemiring Ω) = 0 := by
  ext w
  exact ⟨fun h => absurd h BoolSemiring.zero_ne_one, False.elim⟩

@[simp] theorem supportLang_one {Ω : Type*} :
    supportLang (one : Series BoolSemiring Ω) = 1 := by
  ext w
  by_cases h : w = [] <;> simp [one, Language.mem_one, h, BoolSemiring.zero_ne_one]

@[simp] theorem supportLang_letter {Ω : Type*} [DecidableEq Ω] (a : Ω) :
    supportLang (letter a : Series BoolSemiring Ω) = {[a]} := by
  ext w
  rw [mem_supportLang, letter]
  change (if w = [a] then (1 : BoolSemiring) else 0) = 1 ↔ w ∈ ({[a]} : Set (List Ω))
  by_cases h : w = [a]
  · simp [h]
  · simp [h, BoolSemiring.zero_ne_one]

@[simp] theorem supportLang_add {Ω : Type*} (f g : Series BoolSemiring Ω) :
    supportLang (f + g) = supportLang f + supportLang g := by
  ext w
  rw [mem_supportLang, Pi.add_apply, BoolSemiring.add_eq_one_iff, Language.mem_add]
  rfl

@[simp] theorem supportLang_mul {Ω : Type*} (f g : Series BoolSemiring Ω) :
    supportLang (mul f g) = supportLang f * supportLang g := by
  ext w
  rw [mem_supportLang, mul, BoolSemiring.sum_eq_one_iff, Language.mem_mul]
  constructor
  · rintro ⟨k, _, hk⟩
    obtain ⟨h1, h2⟩ := BoolSemiring.mul_eq_one_iff.1 hk
    exact ⟨w.take k, h1, w.drop k, h2, List.take_append_drop k w⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    refine ⟨u.length, mem_range.2 (by simp), BoolSemiring.mul_eq_one_iff.2 ⟨?_, ?_⟩⟩
    · simpa using hu
    · simpa using hv

@[simp] theorem supportLang_pow {Ω : Type*} (f : Series BoolSemiring Ω) (n : ℕ) :
    supportLang (pow f n) = (supportLang f) ^ n := by
  induction n with
  | zero => exact supportLang_one
  | succ n ih => rw [pow, _root_.pow_succ, supportLang_mul, ih]

/-- Over `BoolSemiring`, `Series.kstar` matches Mathlib's `Language` Kleene star on every series
(even without properness, because empty factors do not change concatenation). -/
@[simp] theorem supportLang_kstar {Ω : Type*} (f : Series BoolSemiring Ω) :
    supportLang (kstar f) = (supportLang f)∗ := by
  ext w
  constructor
  · intro hw
    rw [mem_supportLang, ← kstar_ne, kstar_eq_sum_pow (isProper_ne f) w le_rfl,
      BoolSemiring.sum_eq_one_iff] at hw
    obtain ⟨n, _, hn⟩ := hw
    have hpow : w ∈ (supportLang (ne f)) ^ n := by rwa [← supportLang_pow]
    have hle : supportLang (ne f) ≤ supportLang f := fun u hu => by
      change ne f u = 1 at hu
      cases u with
      | nil => exact absurd hu BoolSemiring.zero_ne_one
      | cons _ _ => exact hu
    rw [Language.kstar_eq_iSup_pow]
    exact Set.mem_iUnion.2 ⟨n, pow_le_pow_left hle n hpow⟩
  · intro hw
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.1 hw
    clear hw
    induction L with
    | nil => exact kstar_nil f
    | cons u L ih =>
      have hu : u ∈ supportLang f := hL u List.mem_cons_self
      have htail : L.flatten ∈ supportLang (kstar f) :=
        ih fun v hv => hL v (List.mem_cons_of_mem u hv)
      cases u with
      | nil => exact htail
      | cons a u' =>
        have hstep : supportLang (kstar f) = 1 + supportLang (ne f) * supportLang (kstar f) := by
          conv_lhs => rw [kstar_eq f]
          rw [supportLang_add, supportLang_one, supportLang_mul]
        have hne : a :: u' ∈ supportLang (ne f) := by
          rw [mem_supportLang, ne]
          exact hu
        rw [hstep]
        exact Or.inr ⟨a :: u', hne, L.flatten, htail, rfl⟩

end Series

end BoolSemiring

/-- Non-properness boundary witness: when `f = Series.one` over `ℕ`, `f` is not proper and the
linear equation `g = f · g + 1` has no solution in `Series ℕ Unit`. -/
private example : ¬ ∃ g : Series ℕ Unit, g = Series.mul Series.one g + Series.one := by
  rintro ⟨g, hg⟩
  have h0 := congrFun hg []
  simp [Series.one_mul, Series.one] at h0

end Cslib.Automata.Weighted
