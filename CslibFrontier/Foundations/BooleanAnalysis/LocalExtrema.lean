/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local extrema of sums of functions of few coordinates

On a finite set with commuting involutions, count the signs of the differences
from each point to its neighbors. A strict maximum in every direction scores
the number of directions. The second moment of this score is much smaller
when the function is a sum of terms depending on few directions each.

The proof expands the square. Reversing an edge bounds each off-diagonal term
by the variation of the sign of one difference along a second edge. Summing
and applying Cauchy-Schwarz reduces the degree by one. This argument also
handles fixed points and ties, which occur on restrictions to larger alphabets.

## Main definitions

* `Cslib.LocalExtrema.interactions`: real linear span of functions invariant under all but at
  most `k` directions in `A`.
* `Cslib.LocalExtrema.score`: strictly lower minus strictly higher neighbors over `A`.
* `Cslib.LocalExtrema.rmsBound`: recursive upper bound on the root mean square score.

## Main results

* `Cslib.LocalExtrema.sum_score_sq_le` bounds the second moment in terms of
  the number of directions and the degree.
* `Cslib.LocalExtrema.card_le_of_crossings` bounds the number of directions that each
  carry many points into the zero set of a low-degree function.
* `Cslib.LocalExtrema.sum_card_pow_le` counts all qualifying pairs of points
  and functions, including overlaps between the sets of points.
* `Cslib.LocalExtrema.card_le_of_cover` bounds the dimension when each point
  has total score at least the dimension for some member of the family.
-/

public section

namespace Cslib.LocalExtrema

open Finset

variable {Ω J : Type*} (T : J → Ω → Ω) (A : Finset J)

/-- Linear combinations of terms invariant under all but at most `k` of the
directions in `A`. Directions outside `A` are unrestricted. -/
@[expose] noncomputable def interactions (k : ℕ) : Submodule ℝ (Ω → ℝ) :=
  Submodule.span ℝ {g | ∃ s : Finset J, s.card ≤ k ∧
    ∀ i ∈ A, i ∉ s → ∀ x, g (T i x) = g x}

/-- Number of strictly lower neighbors minus number of strictly higher neighbors. -/
@[expose] noncomputable def score (f : Ω → ℝ) (x : Ω) : ℝ :=
  ∑ i ∈ A, Real.sign (f x - f (T i x))

/-- Upper bound on the root mean square score for degree `k` and `r` directions. -/
@[expose] noncomputable def rmsBound (r : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => Real.sqrt (r * (1 + rmsBound r k))

variable {T A} {k r : ℕ} {f : Ω → ℝ}

private theorem rmsBound_nonneg (r k : ℕ) : 0 ≤ rmsBound r k := by
  cases k
  · exact le_rfl
  exact Real.sqrt_nonneg _

private theorem rmsBound_mono {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) (k : ℕ) :
    rmsBound r₁ k ≤ rmsBound r₂ k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    exact Real.sqrt_le_sqrt (mul_le_mul (Nat.cast_le.mpr h) (by linarith)
      (by linarith [rmsBound_nonneg r₁ k]) (Nat.cast_nonneg r₂))

private theorem invariant (hf : f ∈ interactions T A 0) {i : J} (hi : i ∈ A) (x : Ω) :
    f (T i x) = f x := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨s, hs, he⟩ := hg
    exact he i hi (by simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]) x
  | zero => rfl
  | add g h _ _ hg hh => rw [Pi.add_apply, Pi.add_apply, hg, hh]
  | smul a g _ hg => rw [Pi.smul_apply, Pi.smul_apply, hg]

private theorem difference_mem [DecidableEq J]
    (hc : ∀ i ∈ A, ∀ j ∈ A, Function.Commute (T i) (T j))
    (hf : f ∈ interactions T A (k + 1)) {i : J} (hi : i ∈ A) :
    (fun x => f x - f (T i x)) ∈ interactions T (A.erase i) k := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨s, hs, he⟩ := hg
    by_cases his : i ∈ s
    · apply Submodule.subset_span
      refine ⟨s.erase i, ?_, ?_⟩
      · rw [card_erase_of_mem his]
        omega
      intro j hj hjs x
      obtain ⟨hne, hj'⟩ := mem_erase.mp hj
      have h := he j hj' (fun h => hjs (mem_erase.mpr ⟨hne, h⟩))
      simp only [hc i hi j hj' x, h]
    simpa only [he i hi his, sub_self] using! (interactions T (A.erase i) k).zero_mem
  | zero => simpa only [Pi.zero_apply, sub_self] using! (interactions T (A.erase i) k).zero_mem
  | add g h _ _ hg hh =>
    convert (interactions T (A.erase i) k).add_mem hg hh using 1
    funext x
    simp only [Pi.add_apply]
    ring
  | smul a g _ hg =>
    simpa only [Pi.smul_apply, ← smul_sub] using!
      (interactions T (A.erase i) k).smul_mem a hg

private theorem sign_sq_le (x : ℝ) : Real.sign x ^ 2 ≤ 1 := by
  rcases Real.sign_apply_eq x with h | h | h <;> norm_num [h]

private theorem sign_comparison (a b c : ℝ) :
    (Real.sign a - Real.sign b) * Real.sign c ≤
      (Real.sign a - Real.sign b) * Real.sign (a - b) := by
  have mono : Monotone Real.sign := by
    intro x y h
    unfold Real.sign
    split_ifs <;> linarith
  rcases lt_trichotomy a b with h | h | h
  · rw [Real.sign_of_neg (sub_neg.mpr h)]
    apply mul_le_mul_of_nonpos_left _ (sub_nonpos.mpr (mono h.le))
    rcases Real.sign_apply_eq c with e | e | e <;> norm_num [e]
  · rw [h, sub_self, zero_mul, zero_mul]
  rw [Real.sign_of_pos (sub_pos.mpr h)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (mono h.le))
  rcases Real.sign_apply_eq c with e | e | e <;> norm_num [e]

variable [Fintype Ω]

private theorem reverse_edge {t : Ω → Ω} (ht : Function.Involutive t)
    (g h : Ω → ℝ) :
    2 * ∑ x, g x * Real.sign (h x - h (t x)) =
      ∑ x, (g x - g (t x)) * Real.sign (h x - h (t x)) := by
  have he : ∑ x, g x * Real.sign (h x - h (t x)) =
      ∑ x, g (t x) * Real.sign (h (t x) - h (t (t x))) :=
    (Equiv.sum_comp (ht.toPerm t) (fun x => g x * Real.sign (h x - h (t x)))).symm
  have hs (x) : Real.sign (h (t x) - h (t (t x))) = -Real.sign (h x - h (t x)) := by
    rw [ht, ← neg_sub, Real.sign_neg]
  simp only [hs, mul_neg, sum_neg_distrib] at he
  simp only [sub_mul, sum_sub_distrib]
  rw [sub_eq_add_neg, ← he, two_mul]

private theorem correlation_le {t : Ω → Ω} (ht : Function.Involutive t)
    (g h : Ω → ℝ) :
    ∑ x, Real.sign (g x) * Real.sign (h x - h (t x)) ≤
      ∑ x, Real.sign (g x) * Real.sign (g x - g (t x)) := by
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 by norm_num)
  rw [reverse_edge ht (fun x => Real.sign (g x)) h,
    reverse_edge ht (fun x => Real.sign (g x)) g]
  exact sum_le_sum fun x _ => sign_comparison _ _ _

private theorem score_inner_le {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ x, score T A f x ^ 2 ≤ Fintype.card Ω * B ^ 2) :
    ∑ x, Real.sign (f x) * score T A f x ≤ Fintype.card Ω * B := by
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  rw [mul_pow]
  have hs : ∑ x, Real.sign (f x) ^ 2 ≤ (Fintype.card Ω : ℝ) := by
    simpa using sum_le_card_nsmul univ _ 1 (fun x _ => sign_sq_le (f x))
  calc
    _ ≤ (Fintype.card Ω : ℝ) * (Fintype.card Ω * B ^ 2) :=
      mul_le_mul hs h (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

private theorem row_le [DecidableEq J] (ht : ∀ i ∈ A, Function.Involutive (T i))
    {i : J} (hi : i ∈ A) {B : ℝ} (hB : 0 ≤ B)
    (h : ∑ x, score T (A.erase i) (fun z => f z - f (T i z)) x ^ 2 ≤
      Fintype.card Ω * B ^ 2) :
    ∑ x, Real.sign (f x - f (T i x)) * score T A f x ≤
      Fintype.card Ω * (1 + B) := by
  let g (x) := f x - f (T i x)
  have hdiag : ∑ x, Real.sign (g x) * Real.sign (g x) ≤ (Fintype.card Ω : ℝ) := by
    simpa only [sq, sum_const, card_univ, nsmul_eq_mul, mul_one] using
      sum_le_sum (s := univ) (fun x _ => sign_sq_le (g x))
  have hoff := score_inner_le hB h
  simp only [score, mul_sum] at hoff ⊢
  rw [sum_comm] at hoff
  rw [sum_comm, ← add_sum_erase _ _ hi, mul_add, mul_one]
  refine add_le_add hdiag (le_trans ?_ hoff)
  exact sum_le_sum fun j hj => correlation_le (ht j (mem_of_mem_erase hj)) g f

/-- The squared excess of descending over ascending directions in `A` has mean at most
`rmsBound A.card k ^ 2`. This applies even if some involutions coincide or fix points. -/
theorem sum_score_sq_le (ht : ∀ i ∈ A, Function.Involutive (T i))
    (hc : ∀ i ∈ A, ∀ j ∈ A, Function.Commute (T i) (T j))
    (hf : f ∈ interactions T A k) :
    ∑ x, score T A f x ^ 2 ≤ Fintype.card Ω * rmsBound A.card k ^ 2 := by
  classical
  induction k generalizing A f with
  | zero =>
    have h (x) : score T A f x = 0 :=
      sum_eq_zero fun i hi => by rw [invariant hf hi x, sub_self, Real.sign_zero]
    simp [h, rmsBound]
  | succ k ih =>
    have hB := rmsBound_nonneg A.card k
    have row (i) (hi : i ∈ A) :
        ∑ x, Real.sign (f x - f (T i x)) * score T A f x ≤
          Fintype.card Ω * (1 + rmsBound A.card k) := by
      refine row_le (f := f) ht hi hB ((ih (fun j hj => ht j (mem_of_mem_erase hj))
        (fun j hj l hl => hc j (mem_of_mem_erase hj) l (mem_of_mem_erase hl))
        (difference_mem hc hf hi)).trans ?_)
      have hm := rmsBound_mono (card_erase_le (s := A) (a := i)) k
      have hnn := rmsBound_nonneg (A.erase i).card k
      gcongr
    have he (x) : score T A f x ^ 2 =
        ∑ i ∈ A, Real.sign (f x - f (T i x)) * score T A f x := by
      rw [← sum_mul, sq]
      rfl
    simp only [he]
    rw [sum_comm, rmsBound, Real.sq_sqrt (by positivity)]
    refine (sum_le_card_nsmul A _ _ row).trans ?_
    rw [nsmul_eq_mul, mul_left_comm]

variable {D Y : Type*} [Fintype D] [Fintype Y] [Fintype J]

omit [Fintype Ω] in
private theorem score_sq_le_sum (T : D → J → Ω → Ω) (F : Y → Ω → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (x : Ω)
    (hx : ∃ y, t ≤ ∑ d, score (T d) univ (F y) x) :
    t ^ 2 ≤ Fintype.card D * ∑ d, ∑ y, score (T d) univ (F y) x ^ 2 := by
  obtain ⟨y, hy⟩ := hx
  refine (pow_le_pow_left₀ ht hy 2).trans ?_
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : D => (1 : ℝ))
    (fun d => score (T d) univ (F y) x)
  simp only [one_pow, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun d _ => ?_) (by positivity))
  exact single_le_sum (f := fun z => score (T d) univ (F z) x ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ y)

private theorem card_mul_sq_le (T : D → J → Ω → Ω) (F : Y → Ω → ℝ)
    (ht : ∀ d i, Function.Involutive (T d i))
    (hc : ∀ d i j, Function.Commute (T d i) (T d j))
    (hf : ∀ d y, F y ∈ interactions (T d) univ k)
    (X : Finset Ω) {t : ℝ} (hn : 0 ≤ t)
    (hx : ∀ x ∈ X, ∃ y, t ≤ ∑ d, score (T d) univ (F y) x) :
    X.card * t ^ 2 ≤ (Fintype.card D : ℝ) ^ 2 * Fintype.card Y *
      (Fintype.card Ω * rmsBound (Fintype.card J) k ^ 2) := by
  have h (d) (y) : ∑ x, score (T d) univ (F y) x ^ 2 ≤
      Fintype.card Ω * rmsBound (Fintype.card J) k ^ 2 := by
    simpa only [card_univ] using
      sum_score_sq_le (fun i _ => ht d i) (fun i _ j _ => hc d i j) (hf d y)
  rw [← nsmul_eq_mul, ← sum_const]
  refine (sum_le_sum fun x hmem => score_sq_le_sum T F hn x (hx x hmem)).trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [← mul_sum, sum_comm]
  simp_rw [sum_comm (s := (univ : Finset Ω)) (t := (univ : Finset Y))]
  have hs := sum_le_sum (s := univ) fun d _ => sum_le_sum (s := univ) fun y _ => h d y
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul]
  exact le_of_eq (by ring)

private theorem pow_rmsBound_le (hr : r ≠ 0) (k : ℕ) :
    (1 + rmsBound r k) ^ (2 ^ k) * r ≤
      (4 : ℝ) ^ (2 ^ k - 1) * (r : ℝ) ^ (2 ^ k) := by
  induction k with
  | zero => simp [rmsBound]
  | succ k ih =>
    have hB := rmsBound_nonneg r k
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    have h1 : 1 ≤ rmsBound r (k + 1) := by
      apply Real.le_sqrt_of_sq_le
      rw [one_pow]
      exact one_le_mul_of_one_le_of_one_le hr' (le_add_of_nonneg_right hB)
    have hs : (1 + rmsBound r (k + 1)) ^ 2 ≤ 4 * r * (1 + rmsBound r k) := by
      refine (pow_le_pow_left₀ (by linarith) (show 1 + rmsBound r (k + 1) ≤
        2 * rmsBound r (k + 1) by linarith) 2).trans ?_
      rw [mul_pow, rmsBound, Real.sq_sqrt (by positivity)]
      exact le_of_eq (by ring)
    have hd : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
      rw [pow_succ]
      have : 0 < 2 ^ k := by positivity
      omega
    rw [hd, pow_succ', pow_mul]
    calc
      _ ≤ (4 * (r : ℝ) * (1 + rmsBound r k)) ^ (2 ^ k) * r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hs _) (by positivity)
      _ = (4 * (r : ℝ)) ^ (2 ^ k) * ((1 + rmsBound r k) ^ (2 ^ k) * r) := by
        rw [mul_pow, mul_assoc]
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_left ih (by positivity :
          0 ≤ (4 * (r : ℝ)) ^ (2 ^ k))).trans ?_
        rw [pow_add, mul_pow, two_mul, pow_add]
        exact le_of_eq (by ring)

private theorem dimension_le {a b : ℕ} (hr : r ≠ 0)
    (h : (b : ℝ) * r ≤ a * (1 + rmsBound r k)) :
    r * b ^ (2 ^ k) ≤ 4 ^ (2 ^ k - 1) * a ^ (2 ^ k) := by
  have hr' : 0 < (r : ℝ) := by positivity
  have hp := pow_le_pow_left₀ (by positivity) h (2 ^ k)
  rw [mul_pow, mul_pow] at hp
  have hh := calc
    (r : ℝ) * (b : ℝ) ^ (2 ^ k) * (r : ℝ) ^ (2 ^ k)
        = r * ((b : ℝ) ^ (2 ^ k) * (r : ℝ) ^ (2 ^ k)) := mul_assoc _ _ _
    _ ≤ r * ((a : ℝ) ^ (2 ^ k) *
        (1 + rmsBound r k) ^ (2 ^ k)) := mul_le_mul_of_nonneg_left hp hr'.le
    _ = (a : ℝ) ^ (2 ^ k) * ((1 + rmsBound r k) ^ (2 ^ k) * r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_rmsBound_le hr k) (pow_nonneg (Nat.cast_nonneg a) _)
    _ = (4 ^ (2 ^ k - 1) * (a : ℝ) ^ (2 ^ k)) * (r : ℝ) ^ (2 ^ k) := by ring
  exact_mod_cast le_of_mul_le_mul_right hh (by positivity)

private theorem crossing_le (a b : ℝ) :
    (if a ≠ 0 ∧ b = 0 then (1 : ℝ) else 0) ≤
      Real.sign a * Real.sign (Real.sign a - Real.sign b) := by
  simp only [← Real.sign_eq_zero_iff (r := b), Ne, ← Real.sign_eq_zero_iff (r := a)]
  rcases Real.sign_apply_eq a with h | h | h <;>
    rcases Real.sign_apply_eq b with g | g | g <;>
    rw [h, g] <;> norm_num [Real.sign]

omit [Fintype J] in
/-- If each direction carries at least a fraction `1 / m` of the space from the
support of a degree-`k` function to its zero set, the number of directions
is bounded independently of the size of the space. -/
theorem card_le_of_crossings [Nonempty Ω] {m : ℕ}
    (ht : ∀ i ∈ A, Function.Involutive (T i))
    (hc : ∀ i ∈ A, ∀ j ∈ A, Function.Commute (T i) (T j))
    (hf : f ∈ interactions T A k)
    (h : ∀ i ∈ A, Fintype.card Ω ≤ m * #{x | f x ≠ 0 ∧ f (T i x) = 0}) :
    A.card ≤ 4 ^ (2 ^ k - 1) * m ^ (2 ^ k) := by
  by_cases hr : A.card = 0
  · simp [hr]
  have hB := rmsBound_nonneg A.card k
  have hu := score_inner_le hB (sum_score_sq_le ht hc hf)
  simp only [score, mul_sum] at hu
  rw [sum_comm] at hu
  have hl (i) (hi : i ∈ A) :
      (Fintype.card Ω : ℝ) ≤ m *
        ∑ x, Real.sign (f x) * Real.sign (f x - f (T i x)) := by
    refine (Nat.cast_le (α := ℝ)).mpr (h i hi) |>.trans ?_
    rw [Nat.cast_mul, natCast_card_filter]
    refine mul_le_mul_of_nonneg_left (le_trans ?_
      (correlation_le (ht i hi) f (fun x => Real.sign (f x)))) (Nat.cast_nonneg _)
    exact sum_le_sum fun _ _ => crossing_le _ _
  have hs := sum_le_sum hl
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hs
  have hb : (A.card : ℝ) ≤ m * rmsBound A.card k := by
    apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card Ω : ℝ) by positivity)
    rw [mul_assoc, mul_comm (rmsBound _ _)]
    exact hs.trans (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  simpa using dimension_le (b := 1) (a := m) (k := k) hr
    (by rw [Nat.cast_one, one_mul]
        exact hb.trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left zero_le_one) (Nat.cast_nonneg _)))

/-- Count all incidences between a function and the points where its score
reaches the dimension. For fixed degree and number of systems, even the
average fraction of qualifying points per function must decay. -/
theorem sum_card_pow_le (T : D → J → Ω → Ω) (F : Y → Ω → ℝ)
    (ht : ∀ d i, Function.Involutive (T d i))
    (hc : ∀ d i j, Function.Commute (T d i) (T d j))
    (hf : ∀ d y, F y ∈ interactions (T d) univ (k + 1))
    (X : Y → Finset Ω)
    (hx : ∀ y, ∀ x ∈ X y, (Fintype.card J : ℝ) ≤ ∑ d, score (T d) univ (F y) x) :
    Fintype.card J * (∑ y, (X y).card) ^ (2 ^ k) ≤ 4 ^ (2 ^ k - 1) *
      (Fintype.card D ^ 2 * Fintype.card Y * Fintype.card Ω) ^ (2 ^ k) := by
  by_cases hr : Fintype.card J = 0
  · simp [hr]
  have hy (y) := card_mul_sq_le T (fun _ : Unit => F y) ht hc (fun d _ => hf d y)
    (X y) (Nat.cast_nonneg _) fun x h => ⟨(), hx y x h⟩
  have h := sum_le_sum (s := univ) fun y _ => hy y
  have hB := rmsBound_nonneg (Fintype.card J) k
  rw [← sum_mul, sum_const, card_univ, nsmul_eq_mul, Fintype.card_unit,
    rmsBound, Real.sq_sqrt (by positivity)] at h
  apply dimension_le hr
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card J : ℝ) by positivity)
  push_cast
  convert h using 1 <;> ring

omit [Fintype Ω] in
/-- A cover of the space by functions of degree `k + 1` that score at least
the dimension across the systems of directions requires polynomially many
functions in the dimension, for fixed `k` and a fixed number of systems. -/
theorem card_le_of_cover [Finite Ω] [Nonempty Ω] (T : D → J → Ω → Ω) (F : Y → Ω → ℝ)
    (ht : ∀ d i, Function.Involutive (T d i))
    (hc : ∀ d i j, Function.Commute (T d i) (T d j))
    (hf : ∀ d y, F y ∈ interactions (T d) univ (k + 1))
    (hx : ∀ x, ∃ y, (Fintype.card J : ℝ) ≤ ∑ d, score (T d) univ (F y) x) :
    Fintype.card J ≤ 4 ^ (2 ^ k - 1) * (Fintype.card D ^ 2 * Fintype.card Y) ^ (2 ^ k) := by
  let := Fintype.ofFinite Ω
  by_cases hr : Fintype.card J = 0
  · exact hr ▸ Nat.zero_le _
  have h := card_mul_sq_le T F ht hc hf univ (Nat.cast_nonneg _) (fun x _ => hx x)
  have hB := rmsBound_nonneg (Fintype.card J) k
  rw [card_univ, rmsBound, Real.sq_sqrt (by positivity)] at h
  suffices hdim : Fintype.card J * 1 ^ (2 ^ k) ≤
      4 ^ (2 ^ k - 1) * (Fintype.card D ^ 2 * Fintype.card Y) ^ (2 ^ k) by
    simpa using hdim
  apply dimension_le hr
  rw [Nat.cast_one, one_mul]
  apply le_of_mul_le_mul_left _ (show 0 < (Fintype.card Ω : ℝ) * Fintype.card J by positivity)
  push_cast
  convert h using 1 <;> ring

end Cslib.LocalExtrema
