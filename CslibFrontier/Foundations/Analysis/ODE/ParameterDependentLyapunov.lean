/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `LinearLyapunov.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Feedback
import CslibFrontier.Foundations.Analysis.Normed.Coercive
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A Lyapunov function that depends on constant, unknown gains

A linear system `ẋ = A x + B w`, `v = C x + D w` is closed by `m` scalar gains `h k` that are
constant in time and unknown, each in an interval `[a k, b k]`. A channel `k` is of one of two kinds
(`Cslib.ForMathlib.ParametricLoop`, field `rate`):

* `w k = h k * v k`, the gain multiplies the output (in a circuit, a resistance that deviates from
  its value at the centre);
* `w k = h k * d/dt (C x) k`, the gain multiplies the derivative of a function of the state (a
  capacitance or an inductance that deviates). The entries `D k j` are not used for this kind.

Both are the algebraic relation `w = diag h (C' x + D' w)` with the rows `C'`, `D'` of
`ParametricLoop.signal`: for the second kind they are the rows of `C A` and `C B`.

## The criterion

`ParametricLoop.IsLyapunov` asks for a symmetric matrix `P`, multipliers `τ k ≥ 0` and coefficients
`l k` of either sign such that

* the **decay form**
  `2 xᵀ P (A x + B w) + Σ (2 l w y - τ (w - a z) (w - b z))` is negative at every `(x, w) ≠ 0`, with
  `z = C' x + D' w`, and `y = C (A x + B w)` for the first kind and `y = C x` for the second;
* the **energy form** `xᵀ P x + Σ μ (C x)²` is positive at every `x ≠ 0`, where `μ k` is the least
  value over `[a k, b k]` of `l k` times the *storage gain* `g k`;
* a channel of the first kind with `l k ≠ 0` reads the state and its own input only: `D k j = 0` for
  `j ≠ k`, and `h D k k < 1` at both ends of the range.

The storage gain (`ParametricLoop.storageGain`) is `g = h / (1 - h D k k)` for the first kind, so
that `w k = g (C x) k` once the channel's own feedthrough is eliminated, and `g = h` for the second.
Then `W x = xᵀ P x + Σ l g (C x)²`, which depends on the gains, has along every solution the
derivative `2 xᵀ P (A x + B w) + Σ 2 l w y`. The product `(w - a z) (w - b z) = (h - a) (h - b) z²`
is nonpositive for `h` in `[a, b]`, so the derivative is at most the decay form, for every gain
vector of the box at once. The number of variables of the decay form is `n + m`: it grows linearly
with the number of gains, whereas the vertices of the box number `2 ^ m`.

This is the S-procedure with a Lyapunov function of Lur'e type, for the special case of linear
functions `φ σ = δ σ` ("a system with unknown-but-constant parameters"):
[Boyd, El Ghaoui, Feron and Balakrishnan][BoydElGhaouiFeronBalakrishnan1994], §8.1, the function
(8.3), p. 119, its form `ξᵀ (P + C_qᵀ Δ Λ C_q) ξ` for constant parameters, p. 120, and the matrix
inequality (8.6), p. 120. There `D = 0`, every range is `[0, 1]`, only the first kind of channel
occurs, and `Λ ≥ 0` is asked so that `P ≻ 0` suffices for positivity; here the energy form allows
both signs.

## What it does and does not give

The gains are constant: with `l ≠ 0` nothing is said about gains that vary with time. The criterion
is sufficient: a box without such `P`, `l` and `τ` may still consist of stable systems. That
subdivision then helps is proved in
`CslibFrontier.Algorithms.LinearAlgebra.BoxLyapunovCompleteness`.

## Main definitions

* `Cslib.ForMathlib.ParametricLoop`, `ParametricLoop.signal`, `ParametricLoop.IsSolutionOn`,
  `ParametricLoop.closedLoop`.
* `Cslib.ForMathlib.ParametricLoop.decayForm`, `ParametricLoop.energyForm`,
  `ParametricLoop.IsLyapunov`.

## Main results

* `Cslib.ForMathlib.ParametricLoop.IsLyapunov.isUnit`: the algebraic loop is solvable at every gain
  vector of the box (well-posedness is a conclusion, not a hypothesis).
* `Cslib.ForMathlib.ParametricLoop.IsLyapunov.exists_norm_le_exp`: one pair of constants `M` and
  `α > 0` bounds every solution, at every gain vector of the box.
* `Cslib.ForMathlib.ParametricLoop.isSolutionOn_iff`: the solutions are those of the closed loop.
* `Cslib.ForMathlib.ParametricLoop.exists_isSolutionOn_exp`: a loop that is singular but consistent
  at every state has a nonzero solution that grows exponentially.

## References

* [S. Boyd, L. El Ghaoui, E. Feron and V. Balakrishnan, *Linear Matrix Inequalities in System and
  Control Theory*][BoydElGhaouiFeronBalakrishnan1994], §8.1, pp. 119–120; the S-procedure for
  strict inequalities, §2.6.3, (2.33), p. 24.
-/

public section

open Set Matrix

namespace Cslib.ForMathlib

/-- A linear system `ẋ = A x + B w`, `v = C x + D w` whose inputs are to be closed by one constant
gain per channel, with the kind of each channel: `w k = h k * v k`, or
`w k = h k * d/dt (C x) k` if `rate k` holds. -/
structure ParametricLoop (n m : Type*) extends LTISystem n m m where
  /-- Whether the gain of a channel multiplies the derivative of its output. -/
  rate : m → Bool

namespace ParametricLoop

section Storage

variable {K : Type*} [Field K]

/-- The coefficient `g` in `w = g (C x)` of a channel of the first kind with own feedthrough `d`,
after eliminating `w = h (C x + d w)`; the gain itself for a channel of the second kind. -/
@[expose] def storageGain (rate : Bool) (d h : K) : K := if rate then h else h / (1 - h * d)

variable [LinearOrder K]

/-- The least value of `l * storageGain rate d h` at the two ends `a` and `b` of the range of `h`.
-/
@[expose] def storageBound (rate : Bool) (d l a b : K) : K :=
  min (l * storageGain rate d a) (l * storageGain rate d b)

variable [IsStrictOrderedRing K]

private theorem storageGain_mono {rate : Bool} {d h h' : K} (hd : rate = false → h * d < 1)
    (hd' : rate = false → h' * d < 1) (hh : h ≤ h') :
    storageGain rate d h ≤ storageGain rate d h' := by
  unfold storageGain
  cases rate with
  | true => simpa using hh
  | false =>
    have h₁ := hd rfl
    have h₂ := hd' rfl
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

private theorem mul_lt_one_of_mem {d a b h : K} (ha : a * d < 1) (hb : b * d < 1)
    (h₁ : a ≤ h) (h₂ : h ≤ b) : h * d < 1 := by
  rcases le_total 0 d with hd | hd
  · exact (mul_le_mul_of_nonneg_right h₂ hd).trans_lt hb
  · exact (mul_le_mul_of_nonpos_right h₁ hd).trans_lt ha

/-- The storage of a channel at a gain between `a` and `b` is at least its `storageBound`. -/
private theorem storageBound_le {rate : Bool} {d l a b h : K}
    (hd : l ≠ 0 → rate = false → a * d < 1 ∧ b * d < 1) (h₁ : a ≤ h) (h₂ : h ≤ b) :
    storageBound rate d l a b ≤ l * storageGain rate d h := by
  by_cases hl : l = 0
  · simp [storageBound, hl]
  have hh := fun hr => mul_lt_one_of_mem (hd hl hr).1 (hd hl hr).2 h₁ h₂
  have ha := storageGain_mono (fun hr => (hd hl hr).1) hh h₁
  have hb := storageGain_mono hh (fun hr => (hd hl hr).2) h₂
  rcases le_total 0 l with h0 | h0
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ha h0)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hb h0)

end Storage

variable {n m : Type*} [Fintype n] [Fintype m] (L : ParametricLoop n m)

/-- The system from the inputs `w` to the signals `z` that the gains multiply: `z k = v k`, or
`z k = (C (A x + B w)) k` for a channel of the second kind. -/
@[expose] def signal : LTISystem n m m where
  A := L.A
  B := L.B
  C := fun k => if L.rate k then (L.C * L.A) k else L.C k
  D := fun k => if L.rate k then (L.C * L.B) k else L.D k

/-- The signal of channel `k`. -/
theorem signal_apply (x : n → ℝ) (w : m → ℝ) (k : m) :
    (L.signal.C *ᵥ x + L.signal.D *ᵥ w) k = if L.rate k then (L.C *ᵥ (L.A *ᵥ x + L.B *ᵥ w)) k
      else (L.C *ᵥ x + L.D *ᵥ w) k := by
  rw [mulVec_add, mulVec_mulVec, mulVec_mulVec]
  simp only [signal, Pi.add_apply, mulVec]
  split_ifs <;> rfl

/-- The inputs `w` and the states `x` solve the loop closed by the gains `h` on the time set `s`:
`ẋ = A x + B w`, and `w = diag h z` for the signals `z` of `signal`. -/
@[expose] def IsSolutionOn [DecidableEq m] (h : m → ℝ) (w : ℝ → m → ℝ) (x : ℝ → n → ℝ)
    (s : Set ℝ) : Prop :=
  L.toLTISystem.IsSolutionOn w x s ∧
    ∀ t ∈ s, w t = diagonal h *ᵥ (L.signal.C *ᵥ x t + L.signal.D *ᵥ w t)

/-- The quadratic form in `(x, w)` that bounds the derivative of the energy: the derivative of
`xᵀ P x`, the derivatives `2 l w y` of the terms `l g (C x)²`, and the multiples `τ` of the
products `(w - a z) (w - b z)`, which are nonpositive for gains in `[a, b]`. -/
@[expose] def decayForm (a b : m → ℝ) (P : Matrix n n ℝ) (l τ : m → ℝ) (x : n → ℝ) (w : m → ℝ) :
    ℝ :=
  2 * (P *ᵥ x ⬝ᵥ (L.A *ᵥ x + L.B *ᵥ w)) + ∑ k,
    (2 * l k * w k * (if L.rate k then (L.C *ᵥ x) k else (L.C *ᵥ (L.A *ᵥ x + L.B *ᵥ w)) k) -
      τ k * ((w k - a k * (L.signal.C *ᵥ x + L.signal.D *ᵥ w) k) *
        (w k - b k * (L.signal.C *ᵥ x + L.signal.D *ᵥ w) k)))

/-- The decay form is homogeneous of degree two. -/
theorem decayForm_smul {a b : m → ℝ} {P : Matrix n n ℝ} {l τ : m → ℝ} (c : ℝ) (x : n → ℝ)
    (w : m → ℝ) :
    L.decayForm a b P l τ (c • x) (c • w) = c ^ 2 * L.decayForm a b P l τ x w := by
  simp only [decayForm, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Pi.smul_apply, mul_add, Finset.mul_sum, ← smul_add]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring

/-- A lower bound of the energy over the box: `xᵀ P x + Σ μ (C x)²`, with the bounds `μ` of
`storageBound`. -/
@[expose] noncomputable def energyForm (a b : m → ℝ) (P : Matrix n n ℝ) (l : m → ℝ)
    (x : n → ℝ) : ℝ :=
  P *ᵥ x ⬝ᵥ x + ∑ k, storageBound (L.rate k) (L.D k k) (l k) (a k) (b k) * (L.C *ᵥ x) k ^ 2

/-- **The certificate conditions** for the box `[a, b]` of gains: `P`, `l` and `τ` define an energy
that is positive and decreasing at every gain vector of the box; see the module documentation. -/
structure IsLyapunov (a b : m → ℝ) (P : Matrix n n ℝ) (l τ : m → ℝ) : Prop where
  /-- `P` is symmetric. -/
  symm : Pᵀ = P
  /-- The multipliers of the ranges are nonnegative. -/
  nonneg : ∀ k, 0 ≤ τ k
  /-- A channel of the first kind with `l k ≠ 0` has only its own feedthrough `d = D k k`, with
  `a k * d < 1` and `b k * d < 1`, so that `1 - h * d` is positive on the whole range. -/
  decoupled : ∀ k, l k ≠ 0 → L.rate k = false →
    (∀ j, j ≠ k → L.D k j = 0) ∧ a k * L.D k k < 1 ∧ b k * L.D k k < 1
  /-- The energy is positive at every gain of the box. -/
  energy : ∀ x, x ≠ 0 → 0 < L.energyForm a b P l x
  /-- The energy decreases at every gain of the box. -/
  decay : ∀ x w, x ≠ 0 ∨ w ≠ 0 → L.decayForm a b P l τ x w < 0

namespace IsLyapunov

variable {L} [DecidableEq m] {a b : m → ℝ} {P : Matrix n n ℝ} {l τ : m → ℝ} {h : m → ℝ}

/-- In a channel with `l k ≠ 0` whose gain multiplies the output, the input is the storage gain
times the state functional `C x`. -/
private theorem eq_storageGain_mul (H : L.IsLyapunov a b P l τ) (hh : h ∈ Icc a b) {x : n → ℝ}
    {w : m → ℝ} (hw : w = diagonal h *ᵥ (L.signal.C *ᵥ x + L.signal.D *ᵥ w)) {k : m}
    (hl : l k ≠ 0) (hr : L.rate k = false) :
    w k = storageGain (L.rate k) (L.D k k) (h k) * (L.C *ᵥ x) k := by
  obtain ⟨hD, ha, hb⟩ := H.decoupled k hl hr
  have hlt := mul_lt_one_of_mem ha hb (hh.1 k) (hh.2 k)
  have hk := congrFun hw k
  have hDk : (L.D *ᵥ w) k = L.D k k * w k :=
    Finset.sum_eq_single_of_mem k (Finset.mem_univ k) fun j _ hj => by simp [hD j hj]
  rw [mulVec_diagonal, signal_apply, hr] at hk
  simp only [Bool.false_eq_true, ↓reduceIte, Pi.add_apply, hDk] at hk
  rw [hr, storageGain]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [div_mul_eq_mul_div, eq_div_iff (by linarith)]
  linarith

/-- The product of the two sector terms is nonpositive at a gain of the range. -/
private theorem multiplier_nonpos (hh : h ∈ Icc a b) {x : n → ℝ} {w : m → ℝ}
    (hw : w = diagonal h *ᵥ (L.signal.C *ᵥ x + L.signal.D *ᵥ w)) (k : m) :
    (w k - a k * (L.signal.C *ᵥ x + L.signal.D *ᵥ w) k) *
      (w k - b k * (L.signal.C *ᵥ x + L.signal.D *ᵥ w) k) ≤ 0 := by
  have hk := congrFun hw k
  rw [mulVec_diagonal] at hk
  set z := (L.signal.C *ᵥ x + L.signal.D *ᵥ w) k
  rw [hk, ← sub_mul, ← sub_mul]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 (hh.1 k)) (sub_nonneg.2 (hh.2 k)))
    (mul_self_nonneg z)]

/-- The energy at the gains `h`: `xᵀ P x + Σ l g (C x)²` with the storage gains `g`. -/
private noncomputable def energyAt (L : ParametricLoop n m) (P : Matrix n n ℝ) (l h : m → ℝ)
    (x : n → ℝ) : ℝ :=
  x ⬝ᵥ P *ᵥ x + ∑ k, l k * storageGain (L.rate k) (L.D k k) (h k) * (L.C *ᵥ x) k ^ 2

/-- The derivative of `energyAt` along a solution is at most the decay form. -/
private theorem slope_le (H : L.IsLyapunov a b P l τ) (hh : h ∈ Icc a b) {x : n → ℝ}
    {w : m → ℝ} (hw : w = diagonal h *ᵥ (L.signal.C *ᵥ x + L.signal.D *ᵥ w)) :
    2 * (P *ᵥ x ⬝ᵥ (L.A *ᵥ x + L.B *ᵥ w)) + ∑ k, l k * storageGain (L.rate k) (L.D k k) (h k) *
        (2 * (L.C *ᵥ x) k * (L.C *ᵥ (L.A *ᵥ x + L.B *ᵥ w)) k) ≤ L.decayForm a b P l τ x w := by
  refine add_le_add_right (Finset.sum_le_sum fun k _ => ?_) _
  have hm := multiplier_nonpos hh hw k
  have ht := H.nonneg k
  have hz : l k * storageGain (L.rate k) (L.D k k) (h k) *
      (2 * (L.C *ᵥ x) k * (L.C *ᵥ (L.A *ᵥ x + L.B *ᵥ w)) k) =
      2 * l k * w k *
        (if L.rate k then (L.C *ᵥ x) k else (L.C *ᵥ (L.A *ᵥ x + L.B *ᵥ w)) k) := by
    by_cases hl : l k = 0
    · simp [hl]
    cases hr : L.rate k with
    | true =>
      have hk := congrFun hw k
      rw [mulVec_diagonal, signal_apply, hr] at hk
      simp only [↓reduceIte] at hk ⊢
      rw [hk, storageGain]
      simp only [↓reduceIte]
      ring
    | false =>
      have := H.eq_storageGain_mul hh hw hl hr
      rw [hr] at this
      rw [this]
      simp only [Bool.false_eq_true, ↓reduceIte]
      ring
  rw [hz]
  nlinarith [mul_nonneg ht (neg_nonneg.2 hm)]

/-- **Well-posedness at every gain of the box**: the algebraic loop has only the zero solution at
the zero state, where the energy has derivative zero. -/
theorem isUnit (H : L.IsLyapunov a b P l τ) (hh : h ∈ Icc a b) :
    IsUnit (1 - diagonal h * L.signal.D) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hw
  have := (H.slope_le hh (x := 0) (w := w) (by
    rwa [mulVec_zero, zero_add, mulVec_mulVec])).trans_lt (H.decay 0 w (Or.inr hw0))
  simp at this

omit [DecidableEq m] in
private theorem energyForm_le (H : L.IsLyapunov a b P l τ) (hh : h ∈ Icc a b) (x : n → ℝ) :
    L.energyForm a b P l x ≤ energyAt L P l h x := by
  rw [energyForm, energyAt, dotProduct_comm]
  refine add_le_add_right (Finset.sum_le_sum fun k _ => ?_) _
  exact mul_le_mul_of_nonneg_right (storageBound_le (fun hl hr => (H.decoupled k hl hr).2)
    (hh.1 k) (hh.2 k)) (sq_nonneg _)

omit [DecidableEq m] in
private theorem energyAt_le (H : L.IsLyapunov a b P l τ) (hh : h ∈ Icc a b) (x : n → ℝ) :
    energyAt L P l h x ≤ -L.energyForm a b (-P) (-l) x := by
  have : energyAt L P l h x = -energyAt L (-P) (-l) h x := by
    simp [energyAt, neg_mulVec, Finset.sum_neg_distrib]
    ring
  rw [this, neg_le_neg_iff, energyForm, energyAt, dotProduct_comm]
  refine add_le_add_right (Finset.sum_le_sum fun k _ => ?_) _
  exact mul_le_mul_of_nonneg_right (storageBound_le
    (fun hl hr => (H.decoupled k (by simpa using hl) hr).2) (hh.1 k) (hh.2 k)) (sq_nonneg _)

omit [DecidableEq m] in
private theorem energyForm_smul (P : Matrix n n ℝ) (l : m → ℝ) (c : ℝ) (x : n → ℝ) :
    L.energyForm a b P l (c • x) = c ^ 2 * L.energyForm a b P l x := by
  simp only [energyForm, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Pi.smul_apply, mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun k _ => by ring

omit [DecidableEq m] in
private theorem continuous_energyForm : Continuous (L.energyForm a b P l) := by
  unfold energyForm
  fun_prop

omit [DecidableEq m] in
private theorem continuous_decayForm :
    Continuous fun y : (n → ℝ) × (m → ℝ) => L.decayForm a b P l τ y.1 y.2 := by
  unfold decayForm
  refine .add (by fun_prop) (continuous_finsetSum _ fun k _ => .sub (.mul (by fun_prop) ?_)
    (by fun_prop))
  split_ifs <;> fun_prop

/-- The inputs are bounded by the state, uniformly over the box. -/
private theorem exists_norm_input_le (H : L.IsLyapunov a b P l τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ h ∈ Icc a b, ∀ (x : EuclideanSpace ℝ n) (w : EuclideanSpace ℝ m),
      w.ofLp = diagonal h *ᵥ (L.signal.C *ᵥ x.ofLp + L.signal.D *ᵥ w.ofLp) → ‖w‖ ≤ K * ‖x‖ := by
  let T : Set ((m → ℝ) × EuclideanSpace ℝ n × EuclideanSpace ℝ m) :=
    (Icc a b ×ˢ Metric.sphere 0 1) ∩
      {q | q.2.2.ofLp = diagonal q.1 *ᵥ (L.signal.C *ᵥ q.2.1.ofLp + L.signal.D *ᵥ q.2.2.ofLp)}
  have hT : IsCompact T := (isCompact_Icc.prod (isCompact_sphere _ _)).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))
  obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ q ∈ T, δ ≤ ‖q.2.1‖ := by
    rcases T.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨q, hq, hmin⟩ := hT.exists_isMinOn hne (f := fun q => ‖q.2.1‖) (by fun_prop)
      refine ⟨‖q.2.1‖, norm_pos_iff.2 fun h0 => ?_, fun q' hq' => hmin hq'⟩
      obtain ⟨⟨hqh, hqs⟩, hqw⟩ := hq
      have hker : (1 - diagonal q.1 * L.signal.D) *ᵥ q.2.2.ofLp = 0 := by
        rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_eq_zero]
        simpa [h0] using hqw
      have hw0 : q.2.2.ofLp = 0 := by
        have hu := ((Matrix.isUnit_iff_isUnit_det _).1 (H.isUnit hqh)).ne_zero
        exact Matrix.mulVec_injective_of_det_ne_zero hu (hker.trans (mulVec_zero _).symm)
      have : q.2 = 0 := Prod.ext h0 ((WithLp.ofLp_injective 2) hw0)
      simp [this] at hqs
  refine ⟨δ⁻¹, by positivity, fun h hh x w hw => ?_⟩
  by_cases hy : ((x, w) : EuclideanSpace ℝ n × EuclideanSpace ℝ m) = 0
  · obtain ⟨rfl, rfl⟩ := Prod.mk_eq_zero.1 hy
    simp
  have hn := norm_pos_iff.2 hy
  set r := ‖((x, w) : EuclideanSpace ℝ n × EuclideanSpace ℝ m)‖
  have hs := mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hy)
  have := hle (h, r⁻¹ • (x, w)) ⟨⟨hh, hs⟩, by
    change r⁻¹ • w.ofLp = diagonal h *ᵥ (L.signal.C *ᵥ (r⁻¹ • x.ofLp) +
      L.signal.D *ᵥ (r⁻¹ • w.ofLp))
    rw [mulVec_smul, mulVec_smul, ← smul_add, mulVec_smul, ← hw]⟩
  rw [Prod.smul_mk, norm_smul, norm_inv, Real.norm_of_nonneg hn.le, inv_mul_eq_div,
    le_div_iff₀ hn] at this
  rw [inv_mul_eq_div, le_div_iff₀ hδ]
  calc ‖w‖ * δ ≤ r * δ := by gcongr; exact norm_snd_le (x, w)
    _ = δ * r := mul_comm _ _
    _ ≤ ‖x‖ := this

omit [DecidableEq m] in
private theorem hasDerivWithinAt_energyAt (H : L.IsLyapunov a b P l τ) {x : ℝ → n → ℝ}
    {x' : n → ℝ} {s : Set ℝ} {t : ℝ} (hx : HasDerivWithinAt x x' s t) :
    HasDerivWithinAt (fun t => energyAt L P l h (x t))
      (2 * (P *ᵥ x t ⬝ᵥ x') + ∑ k, l k * storageGain (L.rate k) (L.D k k) (h k) *
        (2 * (L.C *ᵥ x t) k * (L.C *ᵥ x') k)) s t := by
  have h₁ := hasDerivWithinAt_dotProduct_mulVec_of_hasDerivWithinAt (P := P) hx
  refine (h₁.add (HasDerivWithinAt.fun_sum fun k _ =>
    ((hasDerivWithinAt_pi.1 (Matrix.hasDerivWithinAt_mulVec L.C hx) k).fun_pow 2).const_mul
      (l k * storageGain (L.rate k) (L.D k k) (h k)))).congr_deriv ?_
  congr 1
  · have : x t ⬝ᵥ P *ᵥ x' = P *ᵥ x t ⬝ᵥ x' := by
      rw [dotProduct_mulVec, ← mulVec_transpose, H.symm]
    rw [this, dotProduct_comm x']
    ring
  · exact Finset.sum_congr rfl fun k _ => by push_cast; ring

/-- **Exponential decay with the same constants for the whole box.** There are `M` and `α > 0`
such that at every gain vector of the box every solution on `[0, ∞)` satisfies
`‖x t‖ ≤ M exp (-α t) ‖x 0‖` and `‖w t‖ ≤ M ‖x t‖`, in the Euclidean norms. -/
theorem exists_norm_le_exp (H : L.IsLyapunov a b P l τ) :
    ∃ M α : ℝ, 0 < α ∧ ∀ h ∈ Icc a b, ∀ w x, L.IsSolutionOn h w x (Ici 0) → ∀ t ≥ 0,
      ‖WithLp.toLp 2 (x t)‖ ≤ M * Real.exp (-(α * t)) * ‖WithLp.toLp 2 (x 0)‖ ∧
        ‖WithLp.toLp 2 (w t)‖ ≤ M * ‖WithLp.toLp 2 (x t)‖ := by
  obtain ⟨K, hK, hw⟩ := H.exists_norm_input_le
  obtain ⟨c, hc, hlow⟩ := exists_pos_forall_mul_sq_norm_le (E := EuclideanSpace ℝ n)
    (f := fun y => L.energyForm a b P l y.ofLp) (by
      have := continuous_energyForm (L := L) (a := a) (b := b) (P := P) (l := l); fun_prop)
    (fun r y => energyForm_smul P l r y.ofLp) fun y hy => H.energy _ (by simpa using hy)
  obtain ⟨ε, hε, hdec⟩ := exists_pos_forall_mul_sq_norm_le
    (E := EuclideanSpace ℝ n × EuclideanSpace ℝ m)
    (f := fun y => -L.decayForm a b P l τ y.1.ofLp y.2.ofLp) (by
      have := continuous_decayForm (L := L) (a := a) (b := b) (P := P) (l := l) (τ := τ)
      exact (this.comp (f := fun y : EuclideanSpace ℝ n × EuclideanSpace ℝ m =>
        (y.1.ofLp, y.2.ofLp)) (by fun_prop)).neg)
    (fun r y => by
      rw [mul_neg, ← decayForm_smul]
      rfl) fun y hy => neg_pos.2 (H.decay _ _ (by
        by_contra! h0
        exact hy (Prod.ext (by simpa using h0.1) (by simpa using h0.2))))
  obtain ⟨C, hC, hup⟩ := exists_pos_forall_le_mul_sq_norm (E := EuclideanSpace ℝ n)
    (f := fun y => -L.energyForm a b (-P) (-l) y.ofLp) (by
      have := continuous_energyForm (L := L) (a := a) (b := b) (P := -P) (l := -l); fun_prop)
    fun r y => by rw [WithLp.ofLp_smul, energyForm_smul, mul_neg]
  refine ⟨max (Real.sqrt (C / c)) K, ε / (2 * C), by positivity, fun h hh w x hx t ht => ⟨?_, ?_⟩⟩
  swap
  · exact (hw h hh (WithLp.toLp 2 (x t)) (WithLp.toLp 2 (w t)) (hx.2 t ht)).trans
      (by gcongr; exact le_max_right _ _)
  have hV := le_exp_mul_sub_mul_of_hasDerivWithinAt (V := fun t => energyAt L P l h (x t))
    (K := -(ε / C)) (fun τ hτ => H.hasDerivWithinAt_energyAt (h := h) (hx.1 τ hτ))
    (fun τ hτ => by
      have h1 := H.slope_le hh (hx.2 τ hτ)
      have h2 := hdec (WithLp.toLp 2 (x τ), WithLp.toLp 2 (w τ))
      have h3 : ‖WithLp.toLp 2 (x τ)‖ ^ 2 ≤ ‖(WithLp.toLp 2 (x τ), WithLp.toLp 2 (w τ))‖ ^ 2 := by
        gcongr
        exact norm_fst_le (WithLp.toLp 2 (x τ), WithLp.toLp 2 (w τ))
      have h4 := (H.energyAt_le hh (x τ)).trans (hup (WithLp.toLp 2 (x τ)))
      have h5 : ε / C * energyAt L P l h (x τ) ≤ ε * ‖WithLp.toLp 2 (x τ)‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq (by field_simp))
      have h6 := mul_le_mul_of_nonneg_left h3 hε.le
      linarith) ht
  simp only [sub_zero] at hV
  have h1 := (hlow (WithLp.toLp 2 (x t))).trans (H.energyForm_le hh (x t))
  have h2 := (H.energyAt_le hh (x 0)).trans (hup (WithLp.toLp 2 (x 0)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (Real.exp_pos _).le) (norm_nonneg _))
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  have he : ((2 : ℕ) : ℝ) * -(ε / (2 * C) * t) = -(ε / C) * t := by push_cast; field_simp
  rw [he]
  calc ‖WithLp.toLp 2 (x t)‖ ^ 2 = c * ‖WithLp.toLp 2 (x t)‖ ^ 2 / c := by field_simp
    _ ≤ Real.exp (-(ε / C) * t) * (C * ‖WithLp.toLp 2 (x 0)‖ ^ 2) / c :=
        div_le_div_of_nonneg_right (h1.trans (hV.trans
          (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))) hc.le
    _ = C / c * Real.exp (-(ε / C) * t) * ‖WithLp.toLp 2 (x 0)‖ ^ 2 := by ring

end IsLyapunov

/-! ### The closed loop -/

variable {L} [DecidableEq m] {h : m → ℝ}

/-- The closed loop at the gains `h`, for a solvable algebraic loop: static feedback
`w = diag h z + r` around `signal`. -/
@[expose] noncomputable def closedLoop (L : ParametricLoop n m) (h : m → ℝ)
    (hu : IsUnit (1 - diagonal h * L.signal.D)) : LTISystem n m m :=
  LTISystem.closeLoop L.signal (diagonal h) hu

/-- The equations of the algebraic loop, solved for the terms in `w`. -/
theorem eq_diagonal_mulVec_iff {x : n → ℝ} {w : m → ℝ} :
    w = diagonal h *ᵥ (L.signal.C *ᵥ x + L.signal.D *ᵥ w) ↔
      (1 - diagonal h * L.signal.D) *ᵥ w = diagonal h *ᵥ (L.signal.C *ᵥ x) := by
  rw [sub_mulVec, one_mulVec, mulVec_add, mulVec_mulVec _ _ L.signal.D, sub_eq_iff_eq_add]

/-- **The solutions of the loop are those of the closed loop**, with the inputs that the state
determines. -/
theorem isSolutionOn_iff (hu : IsUnit (1 - diagonal h * L.signal.D)) {w : ℝ → m → ℝ}
    {x : ℝ → n → ℝ} {s : Set ℝ} :
    L.IsSolutionOn h w x s ↔ (∀ t ∈ s, HasDerivWithinAt x ((L.closedLoop h hu).A *ᵥ x t) s t) ∧
      ∀ t ∈ s, w t = (1 - diagonal h * L.signal.D)⁻¹ *ᵥ (diagonal h *ᵥ (L.signal.C *ᵥ x t)) := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have key : ∀ (y : n → ℝ) (v : m → ℝ),
      v = diagonal h *ᵥ (L.signal.C *ᵥ y + L.signal.D *ᵥ v) ↔
        v = (1 - diagonal h * L.signal.D)⁻¹ *ᵥ (diagonal h *ᵥ (L.signal.C *ᵥ y)) := fun y v => by
    rw [eq_diagonal_mulVec_iff]
    constructor
    · intro e
      rw [← e, mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
    · intro e
      rw [e, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hA : ∀ y : n → ℝ, (L.closedLoop h hu).A *ᵥ y = L.A *ᵥ y +
      L.B *ᵥ ((1 - diagonal h * L.signal.D)⁻¹ *ᵥ (diagonal h *ᵥ (L.signal.C *ᵥ y))) := fun y => by
    simp only [closedLoop, LTISystem.closeLoop, add_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    have h2' := fun t ht => (key _ _).1 (h2 t ht)
    exact ⟨fun t ht => by rw [hA, ← h2' t ht]; exact h1 t ht, h2'⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun t ht => by have := h1 t ht; rwa [hA, ← h2 t ht] at this,
      fun t ht => (key _ _).2 (h2 t ht)⟩

/-- **An unsolvable loop has growing solutions.** If the algebraic loop is singular at the gains `h`
but its equations have a solution `w` for every state `x`, the loop has a nonzero solution that
grows exponentially. -/
theorem exists_isSolutionOn_exp (hu : ¬IsUnit (1 - diagonal h * L.signal.D))
    (hC : ∀ x, ∃ w, w = diagonal h *ᵥ (L.signal.C *ᵥ x + L.signal.D *ᵥ w)) :
    ∃ l > (0 : ℝ), ∃ x w, (x ≠ 0 ∨ w ≠ 0) ∧ ∀ s,
      L.IsSolutionOn h (fun t => Real.exp (l * t) • w) (fun t => Real.exp (l * t) • x) s := by
  classical
  set N := 1 - diagonal h * L.signal.D with hN
  set C := diagonal h * L.signal.C with hC'
  have hloop : ∀ {x w}, w = diagonal h *ᵥ (L.signal.C *ᵥ x + L.signal.D *ᵥ w) ↔
      N *ᵥ w = C *ᵥ x := by
    simp only [eq_diagonal_mulVec_iff, hN, hC', mulVec_mulVec, implies_true]
  -- the inputs can be chosen as `K x`, plus any multiple of `w₀`
  choose K hK using fun j => hC (Pi.single j 1)
  have hK' : ∀ x, N *ᵥ ((of K)ᵀ *ᵥ x) = C *ᵥ x := fun x => by
    rw [mulVec_mulVec, show N * (of K)ᵀ = C from Matrix.ext_of_mulVec_single fun j => by
      rw [← mulVec_mulVec, ← hloop.1 (hK j), mulVec_single_one]; rfl]
  obtain ⟨w₀, hw₀, hNw⟩ := Matrix.exists_mulVec_eq_zero_iff.2
    (not_not.1 fun h => hu ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h)))
  set A := L.A + L.B * (of K)ᵀ with hA
  obtain ⟨l, hl, hl0⟩ := ((Polynomial.eventually_atTop_not_isRoot
    A.charpoly_monic.ne_zero).and (Filter.eventually_gt_atTop 0)).exists
  rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hl
  set x := (scalar n l - A)⁻¹ *ᵥ (L.B *ᵥ w₀) with hx
  have hlx : L.A *ᵥ x + L.B *ᵥ ((of K)ᵀ *ᵥ x + w₀) = l • x := by
    have : (scalar n l - A) *ᵥ x = L.B *ᵥ w₀ := by
      rw [hx, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hl), one_mulVec]
    rw [sub_mulVec, sub_eq_iff_eq_add, hA, add_mulVec, ← mulVec_mulVec] at this
    rw [mulVec_add, ← add_assoc, add_comm, ← this]
    ext
    simp [mulVec_diagonal]
  refine ⟨l, hl0, x, (of K)ᵀ *ᵥ x + w₀, ?_, fun s => ⟨fun t _ => ?_, fun t _ => ?_⟩⟩
  · by_contra! h0
    exact hw₀ (by simpa [h0.1] using h0.2)
  · refine (((hasDerivAt_id t).const_mul l).exp.smul_const x).hasDerivWithinAt.congr_deriv ?_
    simp only [mulVec_smul]
    rw [← smul_add, hlx, smul_smul, id_eq, mul_one]
  · refine hloop.2 ?_
    rw [mulVec_smul, mulVec_smul, mulVec_add, hK', hNw, add_zero]

end ParametricLoop

end Cslib.ForMathlib
