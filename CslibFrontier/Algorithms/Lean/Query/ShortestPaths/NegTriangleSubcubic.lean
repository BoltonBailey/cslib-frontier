/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.MinPlusViaNegTriangle
public import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.NegTriangleFinding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `FreeM Q` subroutine call-count pattern for (min,+) product from negative triangle detection

This module formalizes only the `FreeM Q` subroutine call-count pattern after Vassilevska Williams
and Williams Theorem 4.2 (assembled from the `FreeM Q` halving, blocking, and simultaneous
binary-search steps after Lemmas 4.1–4.2 and Theorem 4.2), with all pure reduction work uncharged.
It is **not** the subcubic Word-RAM running-time theorem; the faithful Word-RAM realization with
charged data movement, in-place edge masking, and bit-length-aware costs remains open in `#3076`.
Weights are `MinTropical (WithTop ℤ)`: integers and `⊤` (no edge).

`Cslib.Query.minPlusViaNegTri det W` uses blocks of size `s = 2 ^ L` with
`L = ⌊⌊log₂ n⌋ / 3⌋`, so `s ^ 3 ≤ n < 8 s ^ 3`, and `t = ⌊n / s⌋ + 1` blocks, padding the graph
with isolated vertices to `t s` vertices per part. It calls the detection subroutine `det` only
on sub-instances with `2 ^ l ≤ s` vertices per part whose `A`, `B` finite entries inherit the
input bound `M` and whose `C` finite entries lie in `[-(W + 1), W]`.

* **Correctness** (`Cslib.Query.eval_minPlusViaNegTri`,
  `Cslib.Query.eval_minPlusViaNegTri_of_bounded`). If the finite entries of `A`, `B` lie in
  `[-M, M]`, the finite entries of `A * B` lie in `[-W, W]`, and `det` decides negative triangles
  on sub-instances with `A'`, `B'` bounded by `M` and `C'` bounded by `W + 1`, the program
  evaluates to `A * B`.
* **Call-cost bound** (`Cslib.Query.cost_minPlusViaNegTri_le_of_det_cost_le`). If the finite
  entries of `A`, `B` lie in `[-M, M]` and every call of `det m` (`m ≠ 0`) on sub-instances with
  `A'`, `B'` bounded by `M` and `C'` bounded by `W + 1` has `FreeM.cost` at most `τ m` (`τ ≥ 0`),
  then `minPlusViaNegTri det W A B` has `FreeM.cost` at most
  `⌈log₂ (2 W + 2)⌉ (t ^ 3 + (t s) ^ 2) (τ 1 + ∑_{l < L} 8 τ (2 ^ l))`.
* **Exponent transfer for call costs** (`Cslib.Query.cost_minPlusViaNegTri_le_rpow_of_det_cost_le`).
  If `τ m = c m ^ (3 - δ)` for `m ≠ 0`, with `c ≥ 0` and `δ ≤ 2`, the `FreeM.cost` is at most
  `544 c ⌈log₂ (2 W + 2)⌉ n ^ (3 - δ / 3)` for `n ≥ 1`, mirroring the call-count term
  `O(n ^ 2 T(n ^ (1 / 3)) log W)` of Theorem 4.2 for `T(n) = n ^ (3 - δ)` (without charging pure
  reduction overhead).

**What is charged.** `FreeM` charges only the calls of `det`. Building sub-instances (including
materializing fresh `s × s` masked matrices in `NegTri.maskedBlock`), the loops, the padding, the
bookkeeping of removed edges and the binary search intervals are pure code and cost `0` in
`FreeM Q`. The bounds hold under every oracle and weight, given nonnegative per-call bounds on the
queried weight range. They transfer the reduction's pattern of detector calls and are not intrinsic
running-time bounds on either problem: in `FreeM Q`, a pure detector that issues no queries
satisfies the hypothesis of `cost_minPlusViaNegTri_le_rpow_of_det_cost_le` with `c = 0`, and
`pure (A * B)` itself has cost `0`. The faithful Word-RAM reduction is tracked in `#3076`.

**Scope.** Vassilevska Williams and Williams allow weights in `{-W, …, W} ∪ {-∞, ∞}`; here there is
no `-∞`. Their `W` is the largest finite weight of the structure, which bounds the inputs, and
their product saturates outside `[-W, W]` (footnote 6). Here weights are added in `ℤ ∪ {⊤}`
without saturation, `M` bounds the finite entries of `A` and `B`, and `W` bounds the finite entries
of `A * B`; inputs bounded by `M` give `W = 2 M` (`Cslib.Query.eval_minPlusViaNegTri_of_bounded`).
The detector is only assumed correct and cost-bounded on sub-instances with `A'`, `B'` bounded by
`M` and `C'` bounded by `W + 1`, matching the weights actually queried.

## Main definitions

* `Cslib.Query.negTriBlockExp`, `Cslib.Query.negTriBlocks`: the block size `2 ^ L` and the number
  of blocks `t`.
* `Cslib.Query.negTriPad`: padding `Fin n` to `Fin t × Fin (2 ^ L)`.
* `Cslib.Query.minPlusViaNegTri`: `FreeM Q` (min,+) product program calling a negative triangle
  detector (after Theorem 4.2).

## Main results

* `Cslib.Query.lt_negTriBlocks_mul`, `Cslib.Query.negTriBlockExp_pow_le`,
  `Cslib.Query.lt_eight_mul_negTriBlockExp_pow`: `n < t 2 ^ L` and
  `(2 ^ L) ^ 3 ≤ n < 8 (2 ^ L) ^ 3`.
* `Cslib.Query.negTriBlocks_calls_le`: the blocking reduction makes
  `t ^ 3 + (t 2 ^ L) ^ 2 ≤ 68 n ^ 2` finder calls.
* `Cslib.Query.findNegTriCost_rpow_le`: algebraic recurrence bound for polynomial call costs.
* `Cslib.Query.eval_minPlusViaNegTri`, `Cslib.Query.eval_minPlusViaNegTri_of_bounded`: `FreeM Q`
  correctness steps for bounded-weight detectors (after Theorem 4.2, `#3076`).
* `Cslib.Query.cost_minPlusViaNegTri_le_of_det_cost_le`: `FreeM Q` call-cost step in terms of
  bounded-weight per-call detector costs (after Theorem 4.2, `#3076`).
* `Cslib.Query.cost_minPlusViaNegTri_le_rpow_of_det_cost_le`: `FreeM Q` call-cost exponent
  `3 - δ / 3` from a bounded-weight detector call-cost bound (after Theorem 4.2, `#3076`).

## References

* [Vassilevska Williams and Williams, *Subcubic Equivalences Between Path, Matrix, and Triangle
  Problems*][VassilevskaWilliamsWilliams2018], Lemma 4.1, Lemma 4.2 and Theorem 4.2.
-/

public section

open MinTropical Cslib.Algorithms.ShortestPaths

namespace Cslib.Query

/-! ### Block sizes and padding -/

/-- The block size exponent `L = ⌊⌊log₂ n⌋ / 3⌋`: blocks have `2 ^ L ≈ n ^ (1 / 3)` vertices. -/
@[expose] def negTriBlockExp (n : ℕ) : ℕ := Nat.log 2 n / 3

/-- The number of blocks `t = ⌊n / 2 ^ L⌋ + 1`, so that `n < t 2 ^ L`. -/
@[expose] def negTriBlocks (n : ℕ) : ℕ := n / 2 ^ negTriBlockExp n + 1

theorem lt_negTriBlocks_mul (n : ℕ) : n < negTriBlocks n * 2 ^ negTriBlockExp n := by
  rw [negTriBlocks, add_mul, one_mul]
  exact Nat.lt_div_mul_add (pow_pos two_pos _)

/-- Pad `Fin n` with isolated vertices to `t` blocks of `2 ^ L` vertices. -/
@[expose] def negTriPad (n : ℕ) :
    Fin (negTriBlocks n) × Fin (2 ^ negTriBlockExp n) ≃
      Fin n ⊕ Fin (negTriBlocks n * 2 ^ negTriBlockExp n - n) :=
  finProdFinEquiv.trans
    ((finCongr (Nat.add_sub_cancel' (lt_negTriBlocks_mul n).le).symm).trans finSumFinEquiv.symm)

theorem negTriBlockExp_pow_le {n : ℕ} (hn : n ≠ 0) : (2 ^ negTriBlockExp n) ^ 3 ≤ n := by
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self _ _)).trans (Nat.pow_log_le_self 2 hn)

theorem lt_eight_mul_negTriBlockExp_pow (n : ℕ) : n < 8 * (2 ^ negTriBlockExp n) ^ 3 := by
  rw [← pow_mul, show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add]
  refine (Nat.lt_pow_succ_log_self one_lt_two n).trans_le (Nat.pow_le_pow_right two_pos ?_)
  rw [negTriBlockExp]
  omega

/-- The number of calls of the finder: `t ^ 3 + (t 2 ^ L) ^ 2 ≤ 68 n ^ 2` for `n ≥ 1`. -/
theorem negTriBlocks_calls_le {n : ℕ} (hn : n ≠ 0) :
    negTriBlocks n ^ 3 + (negTriBlocks n * 2 ^ negTriBlockExp n) ^ 2 ≤ 68 * n ^ 2 := by
  have h1 := negTriBlockExp_pow_le hn
  have h2 := lt_eight_mul_negTriBlockExp_pow n
  have hts : negTriBlocks n * 2 ^ negTriBlockExp n ≤ 2 * n := by
    have := Nat.div_mul_le_self n (2 ^ negTriBlockExp n)
    have : 2 ^ negTriBlockExp n ≤ (2 ^ negTriBlockExp n) ^ 3 := Nat.le_self_pow (by norm_num) _
    rw [negTriBlocks, add_mul, one_mul]
    omega
  generalize negTriBlocks n = t at hts ⊢
  generalize 2 ^ negTriBlockExp n = s at h1 h2 hts ⊢
  have ht3 : t ^ 3 < 64 * n ^ 2 := by
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · positivity
    refine Nat.lt_of_mul_lt_mul_right (a := n) ?_
    calc t ^ 3 * n < t ^ 3 * (8 * s ^ 3) := Nat.mul_lt_mul_of_pos_left h2 (pow_pos ht _)
      _ = 8 * (t * s) ^ 3 := by ring
      _ ≤ 8 * (2 * n) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hts 3)
      _ = 64 * n ^ 2 * n := by ring
  have hts2 : (t * s) ^ 2 ≤ 4 * n ^ 2 := by
    calc (t * s) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hts 2
      _ = 4 * n ^ 2 := by ring
  omega

/-! ### The `FreeM Q` subroutine call-count pattern -/

section Reduction

variable {Q : Type → Type}

private abbrev entryBounded (M : ℕ) (a : MinTropical (WithTop ℤ)) : Prop :=
  ∀ x : ℤ, untrop a = x → |x| ≤ M

private theorem entryBounded_zero (M : ℕ) : entryBounded M 0 :=
  fun _ hx => absurd hx (by rw [untrop_zero]; exact WithTop.top_ne_coe)

/-- Intermediate `FreeM Q` program after Vassilevska Williams–Williams Theorem 4.2 (not a Word-RAM
running-time reduction; pure padding, blocking, masking, and interval bookkeeping are uncharged,
`#3076`): simultaneous binary search, where each round runs the blocking program on the padded
graph with blocks of size `2 ^ L`, finding triangles in blocks by halving with `det`. -/
@[expose] def minPlusViaNegTri
    (det : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool)
    (W : ℕ) {n : ℕ} (A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :
    FreeM Q (Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))) :=
  minPlusViaAPNT W
    (padAPNT (negTriPad n) (allPairsNegTri (findNegTri det (negTriBlockExp n)))) A B

/-- Intermediate `FreeM Q` correctness step after Vassilevska Williams–Williams Theorem 4.2 (not
the Word-RAM running-time theorem, tracked in `#3076`). If the finite entries of `A` and `B` lie
in `[-M, M]`, the finite entries of `A * B` lie in `[-W, W]`, and `det` decides negative triangles
under `oracle` on sub-instances with `FiniteEntriesBounded A' M`, `FiniteEntriesBounded B' M`, and
`FiniteEntriesBounded C' (W + 1)`, then `minPlusViaNegTri det W A B` evaluates to `A * B`. -/
theorem eval_minPlusViaNegTri (oracle : {ι : Type} → Q ι → ι)
    {det : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    {M W n : ℕ} {A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))}
    (hA : FiniteEntriesBounded A M) (hB : FiniteEntriesBounded B M)
    (hAB : FiniteEntriesBounded (A * B) W)
    (hdet : ∀ m A' B' C', FiniteEntriesBounded A' M → FiniteEntriesBounded B' M →
      FiniteEntriesBounded C' (W + 1) →
      (det m A' B' C').eval oracle = decide (HasNegTriangle A' B' C')) :
    (minPlusViaNegTri det W A B).eval oracle = A * B :=
  eval_minPlusViaAPNT oracle hAB fun C hC =>
    padAPNT_eval oracle (negTriPad n) A B C
      (allPairsNegTri_eval oracle (pA := entryBounded M) (pB := entryBounded M)
        (pC := entryBounded (W + 1)) (entryBounded_zero (W + 1))
        (isNegTriangleAnswer_findNegTri oracle (pA := entryBounded M) (pB := entryBounded M)
          (pC := entryBounded (W + 1)) hdet _)
        _ _ _ (hA.padIsolated _ _) (hB.padIsolated _ _) (hC.padIsolated _ _))

/-- Intermediate `FreeM Q` correctness step after Vassilevska Williams–Williams Theorem 4.2 for
bounded-weight inputs (not the Word-RAM running-time theorem, tracked in `#3076`). If the finite
entries of `A` and `B` lie in `[-M, M]` and `det` decides negative triangles under `oracle` on
sub-instances with `FiniteEntriesBounded A' M`, `FiniteEntriesBounded B' M`, and
`FiniteEntriesBounded C' (2 * M + 1)`, then `minPlusViaNegTri det (2 * M) A B` evaluates to
`A * B`. -/
theorem eval_minPlusViaNegTri_of_bounded (oracle : {ι : Type} → Q ι → ι)
    {det : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    {M n : ℕ} {A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))}
    (hA : FiniteEntriesBounded A M) (hB : FiniteEntriesBounded B M)
    (hdet : ∀ m A' B' C', FiniteEntriesBounded A' M → FiniteEntriesBounded B' M →
      FiniteEntriesBounded C' (2 * M + 1) →
      (det m A' B' C').eval oracle = decide (HasNegTriangle A' B' C')) :
    (minPlusViaNegTri det (2 * M) A B).eval oracle = A * B :=
  eval_minPlusViaNegTri oracle hA hB (hA.mul hB) hdet

/-- Intermediate `FreeM Q` call-cost step after Vassilevska Williams–Williams Theorem 4.2 (not a
Word-RAM running-time bound; pure padding, blocking, masking, and interval updates are uncharged,
`#3076`). If the finite entries of `A` and `B` lie in `[-M, M]` and every call of `det m` with
`m ≠ 0` on sub-instances with `FiniteEntriesBounded A' M`, `FiniteEntriesBounded B' M`, and
`FiniteEntriesBounded C' (W + 1)` costs at most `τ m` under `oracle` (`τ ≥ 0`), then
`minPlusViaNegTri det W A B` costs at most
`⌈log₂ (2 W + 2)⌉ (t ^ 3 + (t 2 ^ L) ^ 2) (τ 1 + ∑_{l < L} 8 τ (2 ^ l))`. -/
theorem cost_minPlusViaNegTri_le_of_det_cost_le {T : Type} [AddCommMonoid T] [PartialOrder T]
    [IsOrderedAddMonoid T] (oracle : {ι : Type} → Q ι → ι) (weight : {ι : Type} → Q ι → T)
    {det : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    {M : ℕ} (W : ℕ) {n : ℕ} {A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))}
    (hA : FiniteEntriesBounded A M) (hB : FiniteEntriesBounded B M)
    {τ : ℕ → T} (hτ : ∀ m, 0 ≤ τ m)
    (hdet : ∀ m, m ≠ 0 → ∀ A' B' C', FiniteEntriesBounded A' M → FiniteEntriesBounded B' M →
      FiniteEntriesBounded C' (W + 1) → (det m A' B' C').cost oracle weight ≤ τ m) :
    (minPlusViaNegTri det W A B).cost oracle weight ≤
      Nat.clog 2 (2 * W + 2) • ((negTriBlocks n ^ 3 +
        (negTriBlocks n * 2 ^ negTriBlockExp n) ^ 2) • findNegTriCost τ (negTriBlockExp n)) := by
  refine cost_minPlusViaAPNT_le_of_apnt_cost_le oracle weight W fun C hC => ?_
  rw [cost_padAPNT]
  simpa only [Fintype.card_fin] using cost_allPairsNegTri_le_of_find_cost_le oracle weight
    (pA := entryBounded M) (pB := entryBounded M) (pC := entryBounded (W + 1))
    (entryBounded_zero (W + 1)) (findNegTriCost_nonneg hτ _)
    (cost_findNegTri_le_of_det_cost_le oracle weight (pA := entryBounded M)
      (pB := entryBounded M) (pC := entryBounded (W + 1)) hτ hdet _)
    _ _ _ (hA.padIsolated _ _) (hB.padIsolated _ _) (hC.padIsolated _ _)

/-! ### Algebraic exponent bound for call costs -/

/-- Algebraic recurrence bound for `findNegTriCost` with polynomial per-call bounds
`τ m = c m ^ e` (`c ≥ 0`, `e ≥ 1`), used in the `FreeM Q` call-cost step after Vassilevska
Williams–Williams Lemma 4.1 (not a Word-RAM running-time theorem, `#3076`):
`findNegTriCost τ L ≤ 8 c (2 ^ L) ^ e`. -/
theorem findNegTriCost_rpow_le {c e : ℝ} (hc : 0 ≤ c) (he : 1 ≤ e) (L : ℕ) :
    findNegTriCost (fun m : ℕ => c * (m : ℝ) ^ e) L ≤ 8 * c * ((2 ^ L : ℕ) : ℝ) ^ e := by
  have hx : (2 : ℝ) ≤ (2 : ℝ) ^ e := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he
  have hpow (l : ℕ) : ((2 ^ l : ℕ) : ℝ) ^ e = ((2 : ℝ) ^ e) ^ l := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
  induction L with
  | zero =>
    simp only [findNegTriCost_zero, pow_zero, Nat.cast_one, Real.one_rpow, mul_one]
    linarith
  | succ L ih =>
    rw [findNegTriCost_succ, nsmul_eq_mul, hpow, hpow] at *
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg hc (pow_nonneg (Real.rpow_nonneg zero_le_two e) L)]

/-- Intermediate `FreeM Q` call-cost exponent step after Vassilevska Williams–Williams Theorem 4.2
with `T(n) = n ^ (3 - δ)` (not the subcubic Word-RAM running-time theorem; pure reduction overhead
is uncharged and a pure detector satisfies the hypothesis with `c = 0`, `#3076`). If the finite
entries of `A` and `B` lie in `[-M, M]` and every call of `det m` (`m ≠ 0`) on sub-instances with
`FiniteEntriesBounded A' M`, `FiniteEntriesBounded B' M`, and `FiniteEntriesBounded C' (W + 1)` has
`FreeM.cost` at most `c m ^ (3 - δ)` under `oracle`, with `c ≥ 0` and `δ ≤ 2`, then for `n ≥ 1`,
`minPlusViaNegTri det W A B` has `FreeM.cost` at most
`544 c ⌈log₂ (2 W + 2)⌉ n ^ (3 - δ / 3)`. -/
theorem cost_minPlusViaNegTri_le_rpow_of_det_cost_le (oracle : {ι : Type} → Q ι → ι)
    (weight : {ι : Type} → Q ι → ℝ)
    {det : (m : ℕ) → Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) →
      Matrix (Fin m) (Fin m) (MinTropical (WithTop ℤ)) → FreeM Q Bool}
    {M : ℕ} (W : ℕ) {n : ℕ} (hn : n ≠ 0)
    {A B : Matrix (Fin n) (Fin n) (MinTropical (WithTop ℤ))}
    (hA : FiniteEntriesBounded A M) (hB : FiniteEntriesBounded B M)
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : δ ≤ 2)
    (hdet : ∀ m, m ≠ 0 → ∀ A' B' C', FiniteEntriesBounded A' M → FiniteEntriesBounded B' M →
      FiniteEntriesBounded C' (W + 1) →
      (det m A' B' C').cost oracle weight ≤ c * (m : ℝ) ^ (3 - δ)) :
    (minPlusViaNegTri det W A B).cost oracle weight ≤
      544 * c * Nat.clog 2 (2 * W + 2) * (n : ℝ) ^ (3 - δ / 3) := by
  have he : 1 ≤ 3 - δ := by linarith
  have hτ : ∀ m : ℕ, 0 ≤ c * (m : ℝ) ^ (3 - δ) := fun m => mul_nonneg hc (by positivity)
  refine (cost_minPlusViaNegTri_le_of_det_cost_le oracle weight W hA hB hτ hdet).trans ?_
  set L := negTriBlockExp n
  set F := findNegTriCost (fun m : ℕ => c * (m : ℝ) ^ (3 - δ)) L
  have hF0 : 0 ≤ F := findNegTriCost_nonneg hτ L
  have hF : F ≤ 8 * c * (n : ℝ) ^ ((3 - δ) / 3) := by
    refine (findNegTriCost_rpow_le hc he L).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h3 : (((2 ^ L : ℕ) : ℝ) ^ 3) ≤ n := by exact_mod_cast negTriBlockExp_pow_le hn
    calc ((2 ^ L : ℕ) : ℝ) ^ (3 - δ) = ((((2 ^ L : ℕ) : ℝ) ^ 3) ^ ((3 - δ) / 3)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1
          push_cast
          ring
      _ ≤ (n : ℝ) ^ ((3 - δ) / 3) := Real.rpow_le_rpow (by positivity) h3 (by linarith)
  have hcalls : ((negTriBlocks n ^ 3 + (negTriBlocks n * 2 ^ L) ^ 2 : ℕ) : ℝ) ≤ 68 * (n : ℝ) ^ 2 :=
    by exact_mod_cast negTriBlocks_calls_le hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hexp : (n : ℝ) ^ (3 - δ / 3) = (n : ℝ) ^ 2 * (n : ℝ) ^ ((3 - δ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn']
    congr 1
    push_cast
    ring
  rw [nsmul_eq_mul, nsmul_eq_mul, hexp]
  have hk : (0 : ℝ) ≤ Nat.clog 2 (2 * W + 2) := Nat.cast_nonneg _
  calc (Nat.clog 2 (2 * W + 2) : ℝ) * (((negTriBlocks n ^ 3 + (negTriBlocks n * 2 ^ L) ^ 2 : ℕ) :
          ℝ) * F)
      ≤ (Nat.clog 2 (2 * W + 2) : ℝ) * ((68 * (n : ℝ) ^ 2) * (8 * c * (n : ℝ) ^ ((3 - δ) / 3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hcalls hF hF0 (by positivity)) hk
    _ = 544 * c * Nat.clog 2 (2 * W + 2) * ((n : ℝ) ^ 2 * (n : ℝ) ^ ((3 - δ) / 3)) := by ring

end Reduction

end Cslib.Query
