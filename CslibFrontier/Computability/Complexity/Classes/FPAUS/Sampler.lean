/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.FPAUS.Counting
public import CslibFrontier.Languages.Probabilistic.Retry
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Data.Nat.Size
import CslibFrontier.Probability.PMF.EventBind

/-!
# Approximate counting gives almost uniform sampling for self-reducible families

For a one-bit self-reducible witness family (`Cslib.Complexity.SelfReducible`), a randomized
approximate counter yields an almost uniform sampler [Jerrum, Valiant and
Vazirani][JerrumValiantVazirani1986], [Sinclair, Lecture 4, Section 4.2.3][Sinclair2025]. This file
builds the sampler from a counter `A` (with `A y p t` an estimate `num / den` of `|W y|`) and proves
that its **output law** is within statistical distance `2 ^ (-q)` of the uniform law on the
witnesses.

## The construction

Let `ℓ = R.len x` be the witness length. The sampler estimates `|W x|` once
(`Cslib.Complexity.SelfReducible.nodeEstimate`, exact at witness length `0`), then runs up to
`trials q = 6 (q + 2)` independent trials (`Cslib.OracleComp.retry`) and returns the first
witness found, or `none`. A trial (`Cslib.Complexity.SelfReducible.trial`) walks down the
self-reduction tree. At a node with estimate `a / b` it estimates both children (`a_c / b_c`) and
moves to child `c` with probability about `(1 - 1 / m) (a_c / b_c) / (a / b)`, rejecting with the
remaining probability. Here the damping is `m = 2 ℓ + 2`, and the coin consists of `precision ℓ q`
extra fair bits beyond the size of the common denominator. The counter is called with relative
error `1 / (4 ℓ + 3)` and confidence parameter `precision ℓ q = q + ℓ + 4`.

Because the leaf estimates are exact, the probability of reaching a witness telescopes to about
`(1 - 1 / m) ^ ℓ · b / a` for the root estimate `a / b`, the same for every witness. This spreads
the single final rejection step of Sinclair's sketch over the levels, so no path probability needs
to be recorded. With good estimates a trial succeeds with probability at least `1 / 8`. Estimates
that miss their accuracy (probability at most `2 ^ (-t)` each) and coin rounding only lower the
pointwise bounds, and pointwise lower bounds `(1 - ε) / |W x|` suffice for closeness
(`Cslib.Complexity.closeTo_uniformWitness_of_le`).

## Main definitions

* `Cslib.Complexity.SelfReducible.walk`, `Cslib.Complexity.SelfReducible.trial`: one walk down the
  tree, with a branching coin `Cslib.Complexity.SelfReducible.choose` at each level.
* `Cslib.Complexity.SelfReducible.sampler`: the counting-to-sampling sampler.
* `Cslib.Complexity.SelfReducible.GoodEstimate`: an estimate within relative error `1 / p`, exact
  at witness length `0`.
* `Cslib.Complexity.SelfReducible.CounterAccurate`: a counter within relative error `1 / p` with
  probability at least `1 - 2 ^ (-t)` on every instance.

## Main results

* `Cslib.Complexity.SelfReducible.eval_walk_le`, `Cslib.Complexity.SelfReducible.le_eval_walk`:
  upper and lower bounds on the probability that a walk returns a given witness.
* `Cslib.Complexity.SelfReducible.eval_trial_none_le`: at a good root estimate, a trial rejects
  with probability at most `7 / 8`.
* `Cslib.Complexity.SelfReducible.le_eval_retry`: the retry loop's pointwise lower bound.
* `Cslib.Complexity.SelfReducible.closeTo_sampler`: **approximate counting gives almost uniform
  sampling**: the sampler's output law is within statistical distance `2 ^ (-q)` of
  `Cslib.Complexity.uniformWitness (W x)`.
* `Cslib.Complexity.SelfReducible.closeTo_sampler_of_isFPRAS`: the same for an FPRAS.

## Scope

* This file proves validity of every successful output and a total-variation bound. The
  pointwise JVV guarantee follows by increasing precision by the witness length in
  `Cslib.Complexity.SelfReducible.isFPAUS_of_isFPRAS` in
  `CslibFrontier.Computability.Complexity.Classes.FPAUS.OfFPRAS`. The sampler makes at most
  `1 + 2 ℓ · trials q` counter calls, linear in `q`.
* The self-reduction fixes one bit per step (`Cslib.Complexity.SelfReducible`).
* The counter must be accurate to relative error `1 / (4 ℓ + 3)` on every intermediate instance,
  as in Sinclair's sketch (accuracy `1 + O(1 / ℓ)`). Sinclair and Jerrum's weighted random walk,
  which tolerates polynomial errors [Sinclair and Jerrum][SinclairJerrum1989], is not formalized.

## References

* [M. R. Jerrum, L. G. Valiant, V. V. Vazirani, *Random generation of combinatorial structures from
  a uniform distribution*][JerrumValiantVazirani1986]
* [A. Sinclair, *CS294 Partition Functions*, Lecture 4, Section 4.2.3][Sinclair2025]
* [A. Sinclair, M. Jerrum, *Approximate counting, uniform generation and rapidly mixing Markov
  chains*][SinclairJerrum1989]
-/

public section

namespace Cslib.Complexity.SelfReducible

open Cslib.Probability Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool} {W : α → Finset (List Bool)}

/-! ### The sampler -/

/-- The inverse relative error `p = 4 ℓ + 3` requested from the counter, for witness length
`ℓ`. -/
@[expose]
def counterAccuracy (ℓ : ℕ) : ℕ := 4 * ℓ + 3

/-- The precision `q + ℓ + 4`: the counter's confidence parameter, and the number of extra bits of
each branching coin. -/
@[expose]
def precision (ℓ q : ℕ) : ℕ := q + ℓ + 4

/-- The number of trials, `6 (q + 2)`. -/
@[expose]
def trials (q : ℕ) : ℕ := 6 * (q + 2)

/-- The damping denominator `m = 2 ℓ + 2`: every level continues with probability about
`1 - 1 / m`. -/
@[expose]
def damping (ℓ : ℕ) : ℕ := 2 * ℓ + 2

/-- The estimate of the number of witnesses of `y`, as a fraction `(num, den)`: exact at witness
length `0`, otherwise the counter's answer with relative error `1 / p` and confidence `t`. -/
@[expose]
noncomputable def nodeEstimate (R : SelfReducible enc W) (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ))
    (p t : ℕ) (y : α) : ProbComp (ℕ × ℕ) :=
  if R.len y = 0 then pure (if [] ∈ W y then 1 else 0, 1) else A y p t

/-- The outcome of the branching coin for the draw `r`: `some true` below `g₁`, `some false` from
`g₁` to `g₁ + g₀`, and `none` above. -/
@[expose]
def coinOutcome (g₀ g₁ r : ℕ) : Option Bool :=
  if r < g₁ then some true else if r < g₁ + g₀ then some false else none

/-- One draw of `k` fair bits, compared with the thresholds `g₁` and `g₁ + g₀`: `some true` with
probability `min g₁ 2ᵏ / 2ᵏ`, `some false` with probability `g₀ / 2ᵏ` when `g₀ + g₁ ≤ 2ᵏ`, and
`none` otherwise. -/
@[expose]
noncomputable def branch (k g₀ g₁ : ℕ) : ProbComp (Option Bool) :=
  coinOutcome g₀ g₁ <$> ProbComp.sampleBinaryNat k

/-- The branching weight of the child `c` at a node with estimate `e = a / b` whose children have
estimates `e₀ = a₀ / b₀` and `e₁ = a₁ / b₁`: together with `total`, the child `c` is to be chosen
with probability `weight / total = (1 - 1 / m) (a_c / b_c) / (a / b)`. -/
@[expose]
def weight (m : ℕ) (e e₀ e₁ : ℕ × ℕ) (c : Bool) : ℕ :=
  (m - 1) * (cond c e₁ e₀).1 * (cond c e₀ e₁).2 * e.2

/-- The common denominator `m a b₀ b₁` of the branching weights. -/
@[expose]
def total (m : ℕ) (e e₀ e₁ : ℕ × ℕ) : ℕ :=
  m * e.1 * e₀.2 * e₁.2

/-- The number of fair bits of the branching coin: the size of `total` plus `extra`. -/
@[expose]
def coinWidth (m extra : ℕ) (e e₀ e₁ : ℕ × ℕ) : ℕ :=
  (total m e e₀ e₁).size + extra

/-- The branching coin at a node, with `extra` bits of precision beyond the size of `total`:
child `c` with probability about `weight c / total`, otherwise reject. -/
@[expose]
noncomputable def choose (m extra : ℕ) (e e₀ e₁ : ℕ × ℕ) : ProbComp (Option Bool) :=
  branch (coinWidth m extra e e₀ e₁)
    (weight m e e₀ e₁ false * 2 ^ coinWidth m extra e e₀ e₁ / total m e e₀ e₁)
    (weight m e e₀ e₁ true * 2 ^ coinWidth m extra e e₀ e₁ / total m e e₀ e₁)

/-- Continue after the branching coin: reject on `none`, and on `some c` run `next c` and prefix
its result with `c`. -/
@[expose]
noncomputable def descend (next : Bool → ProbComp (Option (List Bool))) :
    Option Bool → ProbComp (Option (List Bool))
  | none => pure none
  | some c => Option.map (c :: ·) <$> next c

/-- One walk down `n` levels from `y`, whose current estimate is `e`: estimate both children,
branch (or reject), and continue in the chosen child. At witness length `0` it returns the empty
word exactly when it is a witness. -/
@[expose]
noncomputable def walk (R : SelfReducible enc W) (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ))
    (p t m extra : ℕ) : ℕ → α → ℕ × ℕ → ProbComp (Option (List Bool))
  | 0, y, _ => pure (if [] ∈ W y then some [] else none)
  | n + 1, y, e => do
    let e₀ ← R.nodeEstimate A p t (R.child y false)
    let e₁ ← R.nodeEstimate A p t (R.child y true)
    let c ← choose m extra e e₀ e₁
    descend (fun c => walk R A p t m extra n (R.child y c) (cond c e₁ e₀)) c

/-- One trial of the sampler for accuracy `q` from the root `x` with estimate `e`: a walk down all
`R.len x` levels with counter accuracy `counterAccuracy`, confidence `precision`, damping
`damping`, and `precision` extra bits per branching coin. -/
@[expose]
noncomputable def trial (R : SelfReducible enc W) (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)) (x : α)
    (q : ℕ) (e : ℕ × ℕ) : ProbComp (Option (List Bool)) :=
  R.walk A (counterAccuracy (R.len x)) (precision (R.len x) q) (damping (R.len x))
    (precision (R.len x) q) (R.len x) x e

/-- **The counting-to-sampling sampler** with total-variation error `2 ^ (-q)`: estimate the
number of witnesses of `x` once, then run at most `trials q` independent trials from `x` and return
the first witness found, or `none`. -/
@[expose]
noncomputable def sampler (R : SelfReducible enc W) (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)) (x : α)
    (q : ℕ) : ProbComp (Option (List Bool)) := do
  let e ← R.nodeEstimate A (counterAccuracy (R.len x)) (precision (R.len x) q) x
  Option.join <$> OracleComp.retry (fun o : Option (List Bool) => o.isSome) (R.trial A x q e)
    (trials q)

/-! ### The branching coin -/

section Branch

private theorem eval_branch_apply (k g₀ g₁ : ℕ) (c : Bool) :
    ProbComp.eval (branch k g₀ g₁) (some c) =
      ((cond c (min (2 ^ k) g₁) (min (2 ^ k) (g₁ + g₀) - min (2 ^ k) g₁) : ℕ) : ENNReal) /
        (2 ^ k : ℕ) := by
  rw [branch, ProbComp.eval_map, ProbComp.eval_sampleBinaryNat, PMF.map_comp,
    PMF.uniformOfFintype_map_apply, Fintype.card_fin]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  cases c
  · dsimp only [Bool.cond_false]
    rw [← Fin.card_filter_val_lt, ← Fin.card_filter_val_lt,
      ← Finset.card_sdiff_of_subset (fun i hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.lt_of_lt_of_le (Finset.mem_filter.1 hi).2
          (Nat.le_add_right _ _)⟩)]
    refine congrArg Finset.card (Finset.ext fun i => ?_)
    rw [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Function.comp_apply, coinOutcome]
    split_ifs <;> simp_all
  · dsimp only [Bool.cond_true]
    rw [← Fin.card_filter_val_lt]
    refine congrArg Finset.card (Finset.ext fun i => ?_)
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Function.comp_apply, coinOutcome]
    split_ifs <;> simp_all

/-- The branching coin picks `c` with probability at most `g_c / 2 ᵏ`. -/
theorem eval_branch_le (k g₀ g₁ : ℕ) (c : Bool) :
    ProbComp.eval (branch k g₀ g₁) (some c) ≤ ((cond c g₁ g₀ : ℕ) : ENNReal) / (2 ^ k : ℕ) := by
  rw [eval_branch_apply]
  gcongr
  cases c <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

/-- When `g₀ + g₁ ≤ 2 ᵏ` the branching coin picks `c` with probability exactly `g_c / 2 ᵏ`. -/
theorem eval_branch_eq {k g₀ g₁ : ℕ} (h : g₀ + g₁ ≤ 2 ^ k) (c : Bool) :
    ProbComp.eval (branch k g₀ g₁) (some c) = ((cond c g₁ g₀ : ℕ) : ENNReal) / (2 ^ k : ℕ) := by
  rw [eval_branch_apply]
  congr 2
  cases c <;> simp only [Bool.cond_false, Bool.cond_true] <;> omega

end Branch

/-! ### The choice at a node -/

section Choose

private theorem natCast_div_div_le (u D K : ℕ) :
    (((u * K / D : ℕ) : ℝ) / (K : ℝ)) ≤ (u : ℝ) / D := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp only [Nat.cast_zero, div_zero]
    positivity
  · rw [div_le_iff₀ (Nat.cast_pos.2 hK)]
    exact Nat.cast_div_le.trans_eq (by rw [Nat.cast_mul, mul_div_right_comm])

private theorem le_natCast_div_div {u D s x : ℕ} (hD : 0 < D) (hs : D < 2 ^ s) (hu : 1 ≤ u) :
    (1 - (1 / 2 : ℝ) ^ x) * ((u : ℝ) / D) ≤
      (((u * 2 ^ (s + x) / D : ℕ) : ℝ) / ((2 ^ (s + x) : ℕ) : ℝ)) := by
  generalize hN : u * 2 ^ (s + x) = N
  rw [le_div_iff₀ (by positivity)]
  have key : (1 - (1 / 2 : ℝ) ^ x) * ((u : ℝ) / D) * ((2 ^ (s + x) : ℕ) : ℝ) =
      ((N : ℝ) - u * 2 ^ s) / D := by
    rw [← hN, pow_add, one_div_pow]
    push_cast
    field_simp
  rw [key, div_le_iff₀ (Nat.cast_pos.2 hD)]
  cast_nlinarith [Nat.lt_div_mul_add (a := N) hD]

/-- The choice at a node picks the child `c` with probability at most `weight c / total`. -/
theorem eval_choose_le (m extra : ℕ) (e e₀ e₁ : ℕ × ℕ) (c : Bool) :
    ProbComp.eval (choose m extra e e₀ e₁) (some c) ≤
      ENNReal.ofReal ((weight m e e₀ e₁ c : ℝ) / total m e e₀ e₁) := by
  refine (eval_branch_le _ _ _ c).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  cases c <;> exact ENNReal.ofReal_le_ofReal (natCast_div_div_le _ _ _)

/-- When the weights fit (`weight false + weight true ≤ total`), the choice at a node picks a child
`c` of positive weight with probability at least `(1 - 2 ^ (-extra)) weight c / total`. -/
theorem le_eval_choose {m extra : ℕ} {e e₀ e₁ : ℕ × ℕ}
    (hfit : weight m e e₀ e₁ false + weight m e e₀ e₁ true ≤ total m e e₀ e₁) {c : Bool}
    (hc : 1 ≤ weight m e e₀ e₁ c) :
    ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ extra) *
        ((weight m e e₀ e₁ c : ℝ) / total m e e₀ e₁)) ≤
      ProbComp.eval (choose m extra e e₀ e₁) (some c) := by
  have hD : 0 < total m e e₀ e₁ := by cases c <;> omega
  have hsum : weight m e e₀ e₁ false * 2 ^ coinWidth m extra e e₀ e₁ / total m e e₀ e₁ +
      weight m e e₀ e₁ true * 2 ^ coinWidth m extra e e₀ e₁ / total m e e₀ e₁ ≤
        2 ^ coinWidth m extra e e₀ e₁ := by
    refine Nat.div_add_div_le_add_div.trans (Nat.div_le_of_le_mul ?_)
    rw [← add_mul]
    exact Nat.mul_le_mul_right _ hfit
  rw [choose, eval_branch_eq hsum, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  cases c <;> exact ENNReal.ofReal_le_ofReal (le_natCast_div_div hD (Nat.lt_size_self _) hc)

end Choose

/-! ### One step of the walk -/

section Step

private theorem eval_bind_descend_some_cons (μ : PMF (Option Bool))
    (next : Bool → ProbComp (Option (List Bool))) (c : Bool) (v : List Bool) :
    (μ.bind fun o => ProbComp.eval (descend next o)) (some (c :: v)) =
      μ (some c) * ProbComp.eval (next c) (some v) := by
  rw [PMF.bind_apply, tsum_eq_single (some c)]
  · simp only [descend, ProbComp.eval_map]
    exact congrArg (μ (some c) * ·)
      (Probability.PMF.map_apply_of_injective _ (Option.map_injective List.cons_injective) (some v))
  · rintro (_ | b) hb
    · simp [descend]
    · have hne : b ≠ c := fun h => hb (congrArg some h)
      simp only [descend, ProbComp.eval_map]
      exact mul_eq_zero_of_right _ (Probability.PMF.map_apply_eq_zero_of_forall_ne _
        fun o _ ho => by cases o <;> simp_all)

private theorem eval_bind_descend_some_nil (μ : PMF (Option Bool))
    (next : Bool → ProbComp (Option (List Bool))) :
    (μ.bind fun o => ProbComp.eval (descend next o)) (some []) = 0 :=
  Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero μ fun o _ => by
    cases o <;> simp [descend, ProbComp.eval_map]

/-- One level of a walk: estimate both children, run the branching coin, and descend. -/
theorem eval_walk_succ (R : SelfReducible enc W) (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ))
    (p t m extra n : ℕ) (y : α) (e : ℕ × ℕ) :
    ProbComp.eval (R.walk A p t m extra (n + 1) y e) =
      (ProbComp.eval (R.nodeEstimate A p t (R.child y false))).bind fun e₀ =>
        (ProbComp.eval (R.nodeEstimate A p t (R.child y true))).bind fun e₁ =>
          (ProbComp.eval (choose m extra e e₀ e₁)).bind fun o =>
            ProbComp.eval (descend
              (fun c => R.walk A p t m extra n (R.child y c) (cond c e₁ e₀)) o) := by
  simp only [walk, ProbComp.eval_bind]

/-- At witness length `0` a walk returns the empty word exactly when it is a witness. -/
theorem eval_walk_zero (R : SelfReducible enc W) (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ))
    (p t m extra : ℕ) (y : α) (e : ℕ × ℕ) (v : List Bool) :
    ProbComp.eval (R.walk A p t m extra 0 y e) (some v) = if v = [] ∧ [] ∈ W y then 1 else 0 := by
  rw [walk, ProbComp.eval_pure, PMF.pure_apply]
  by_cases hv : v = [] <;> by_cases hy : [] ∈ W y <;> simp [hv, hy]

/-- A walk only returns witnesses. -/
theorem eval_walk_eq_zero (R : SelfReducible enc W) (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ))
    (p t m extra : ℕ) :
    ∀ n y, R.len y = n → ∀ e v, v ∉ W y → ProbComp.eval (R.walk A p t m extra n y e) (some v) = 0
  | 0, y, _, _, v, hv => by
    rw [eval_walk_zero, ite_eq_right fun h : v = [] ∧ [] ∈ W y => hv (h.1 ▸ h.2)]
  | n + 1, y, hy, _, v, hv => by
    have hpos : 0 < R.len y := by omega
    rw [eval_walk_succ]
    refine Probability.PMF.bind_apply_of_forall _ fun _ =>
      Probability.PMF.bind_apply_of_forall _ fun _ => ?_
    cases v with
    | nil => exact eval_bind_descend_some_nil _ _
    | cons c w =>
      rw [eval_bind_descend_some_cons, eval_walk_eq_zero R A p t m extra n (R.child y c)
        (by rw [R.len_child y hpos]; omega) _ w fun h => hv ((R.cons_mem_iff y hpos c w).2 h),
        mul_zero]

end Step

/-! ### Bounds for one walk -/

section Walk

/-- The per-level continuation factor `1 - 1 / m = (m - 1) / m` of a walk with damping `m`. -/
noncomputable def levelFactor (m : ℕ) : ℝ := ((m - 1 : ℕ) : ℝ) / m

/-- The inverse `b / a` of an estimate `a / b`. -/
noncomputable def invEstimate (e : ℕ × ℕ) : ℝ := (e.2 : ℝ) / e.1

/-- The level factor is nonnegative. -/
theorem levelFactor_nonneg (m : ℕ) : 0 ≤ levelFactor m :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The inverse of an estimate is nonnegative. -/
theorem invEstimate_nonneg (e : ℕ × ℕ) : 0 ≤ invEstimate e :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- With positive child estimates, choosing a child and continuing with its inverse estimate loses
exactly the level factor. -/
theorem weight_div_total_mul_eq (m : ℕ) (e e₀ e₁ : ℕ × ℕ) (c : Bool)
    (ha : (cond c e₁ e₀).1 ≠ 0) (hb : (cond c e₁ e₀).2 ≠ 0) (hb' : (cond c e₀ e₁).2 ≠ 0) :
    (weight m e e₀ e₁ c : ℝ) / total m e e₀ e₁ * invEstimate (cond c e₁ e₀) =
      levelFactor m * invEstimate e := by
  have ha' : ((cond c e₁ e₀).1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha
  have hb'' : ((cond c e₁ e₀).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb
  have hb''' : ((cond c e₀ e₁).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb'
  rcases eq_or_ne m 0 with rfl | hm
  · simp [weight, total, levelFactor]
  rcases eq_or_ne e.1 0 with he | he
  · simp [total, invEstimate, he]
  cases c <;> simp only [weight, total, invEstimate, levelFactor, Bool.cond_false, Bool.cond_true,
    Nat.cast_mul] at ha' hb'' hb''' ⊢ <;> field_simp

/-- Choosing a child and continuing with its inverse estimate loses at most the level factor. -/
theorem weight_div_total_mul_le (m : ℕ) (e e₀ e₁ : ℕ × ℕ) (c : Bool) :
    (weight m e e₀ e₁ c : ℝ) / total m e e₀ e₁ * invEstimate (cond c e₁ e₀) ≤
      levelFactor m * invEstimate e := by
  by_cases h : (cond c e₁ e₀).1 = 0 ∨ (cond c e₁ e₀).2 = 0 ∨ (cond c e₀ e₁).2 = 0
  · rcases h with h | h | h <;>
      simp only [weight, invEstimate, h, mul_zero, zero_mul, Nat.cast_zero, zero_div] <;>
      exact mul_nonneg (levelFactor_nonneg m) (invEstimate_nonneg e)
  · push Not at h
    exact (weight_div_total_mul_eq m e e₀ e₁ c h.1 h.2.1 h.2.2).le

/-- **Upper bound for one walk.** From a node at witness length `n` with estimate `e` (exact if
`n = 0`), a walk returns a given word with probability at most `(1 - 1 / m) ^ n · b / a`. -/
theorem eval_walk_le (R : SelfReducible enc W) (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ))
    (p t m extra : ℕ) :
    ∀ n y, R.len y = n → ∀ e,
      (R.len y = 0 → e ∈ (ProbComp.eval (R.nodeEstimate A p t y)).support) → ∀ v,
      ProbComp.eval (R.walk A p t m extra n y e) (some v) ≤
        ENNReal.ofReal (levelFactor m ^ n * invEstimate e)
  | 0, y, hy, e, he, v => by
    rw [eval_walk_zero]
    split_ifs with h
    · obtain rfl : e = (1, 1) := by simpa [nodeEstimate, hy, h.2] using he hy
      simp [invEstimate]
    · exact zero_le
  | n + 1, y, hy, e, _, v => by
    have hpos : 0 < R.len y := by omega
    rw [eval_walk_succ]
    refine Probability.PMF.bind_apply_le_on_support _ fun e₀ he₀ =>
      Probability.PMF.bind_apply_le_on_support _ fun e₁ he₁ => ?_
    cases v with
    | nil => exact (eval_bind_descend_some_nil _ _).trans_le zero_le
    | cons c w =>
      rw [eval_bind_descend_some_cons]
      have hw := eval_walk_le R A p t m extra n _ (by rw [R.len_child y hpos c]; omega)
        (cond c e₁ e₀) (fun _ => by cases c; exacts [he₀, he₁]) w
      refine (mul_le_mul' (eval_choose_le _ _ _ _ _ c) hw).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_left_comm, pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left (weight_div_total_mul_le m e e₀ e₁ c)
        (pow_nonneg (levelFactor_nonneg m) n)

/-- The counter `A` is **accurate** for relative error `1 / p` and confidence `t` when, on every
instance `y`, its estimate of `|W y|` is within relative error `1 / p` with probability at least
`1 - 2 ^ (-t)`. For all `p > 0` and `t` this is the correctness clause of `IsFPRAS`. -/
@[expose]
def CounterAccurate (W : α → Finset (List Bool)) (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)) (p t : ℕ) :
    Prop :=
  ∀ y, 1 - (1 / 2 : ℝ) ^ t ≤
    ((ProbComp.eval (A y p t)).toOuterMeasure {out | ApproxWithin (W y).card p out.1 out.2}).toReal

/-- An estimate `a / b` of the number of witnesses of `y` is **good** when it is within relative
error `1 / p` and, at witness length `0`, exact. -/
def GoodEstimate (R : SelfReducible enc W) (p : ℕ) (y : α) (e : ℕ × ℕ) : Prop :=
  ApproxWithin (W y).card p e.1 e.2 ∧ (R.len y = 0 → (e.1 : ℝ) = (W y).card * e.2)

/-- A node's estimate is good with probability at least `1 - 2 ^ (-t)`: at witness length `0` it
is exact, otherwise it is the counter's answer. -/
theorem nodeEstimate_good (R : SelfReducible enc W) {A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)} {p t : ℕ}
    (hA : CounterAccurate W A p t) (y : α) :
    1 - (1 / 2 : ℝ) ^ t ≤
      ((ProbComp.eval (R.nodeEstimate A p t y)).toOuterMeasure
        {e | R.GoodEstimate p y e}).toReal := by
  by_cases hy : R.len y = 0
  · have hgood : R.GoodEstimate p y (if [] ∈ W y then 1 else 0, 1) := by
      rcases Finset.subset_singleton_iff.1 (R.subset_singleton_nil hy) with h | h <;>
        simp [GoodEstimate, ApproxWithin, h]
    simp only [nodeEstimate, hy, ↓reduceIte, ProbComp.eval_pure, PMF.toOuterMeasure_pure_apply,
      Set.mem_ofPred_eq, hgood, ENNReal.toReal_one]
    exact sub_le_self _ (by positivity)
  · simpa only [nodeEstimate, hy, ↓reduceIte, GoodEstimate, IsEmpty.forall_iff, and_true] using
      hA y

private theorem lower_of_approx {c p num den : ℕ} (h : ApproxWithin c p num den) :
    (c : ℝ) * (1 - 1 / p) * den ≤ num := by
  rw [← le_div_iff₀ (Nat.cast_pos.2 h.1), mul_sub, mul_one, mul_one_div]
  linarith only [(abs_le.1 h.2).1]

private theorem upper_of_approx {c p num den : ℕ} (h : ApproxWithin c p num den) :
    (num : ℝ) ≤ (c : ℝ) * (1 + 1 / p) * den := by
  rw [← div_le_iff₀ (Nat.cast_pos.2 h.1), mul_add, mul_one, mul_one_div]
  linarith only [(abs_le.1 h.2).2]

private theorem pos_of_approx {c p num den : ℕ} (h : ApproxWithin c p num den) (hc : 1 ≤ c)
    (hp : 2 ≤ p) : 0 < num := by
  have hinv : (1 : ℝ) / p ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  have h1 : (1 : ℝ) / 2 ≤ c * (1 - 1 / p) := by cast_nlinarith
  have h2 : (0 : ℝ) < num := by cast_nlinarith [h.1, lower_of_approx h]
  exact_mod_cast h2

private theorem fit_of_approx {m p N N₀ N₁ : ℕ} {e e₀ e₁ : ℕ × ℕ} (hm : 1 ≤ m)
    (hp : 2 * m - 1 ≤ p) (hN : N = N₀ + N₁) (he : ApproxWithin N p e.1 e.2)
    (he₀ : ApproxWithin N₀ p e₀.1 e₀.2) (he₁ : ApproxWithin N₁ p e₁.1 e₁.2) :
    weight m e e₀ e₁ false + weight m e e₀ e₁ true ≤ total m e e₀ e₁ := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have hkey : ((m - 1 : ℕ) : ℝ) * (1 + 1 / p) ≤ m * (1 - 1 / p) := by
    rw [Nat.cast_sub hm, Nat.cast_one, ← sub_nonneg,
      show (m : ℝ) * (1 - 1 / p) - ((m : ℝ) - 1) * (1 + 1 / p) =
        1 - (2 * (m : ℝ) - 1) / p by ring, sub_nonneg, div_le_one hp']
    cast_linarith [Nat.le_add_of_sub_le hp]
  rw [← Nat.cast_le (α := ℝ)]
  simp only [weight, total, Bool.cond_false, Bool.cond_true, Nat.cast_add, Nat.cast_mul]
  calc ((m - 1 : ℕ) : ℝ) * e₀.1 * e₁.2 * e.2 + ((m - 1 : ℕ) : ℝ) * e₁.1 * e₀.2 * e.2
      ≤ ((m - 1 : ℕ) : ℝ) * (N₀ * (1 + 1 / p) * e₀.2) * e₁.2 * e.2 +
          ((m - 1 : ℕ) : ℝ) * (N₁ * (1 + 1 / p) * e₁.2) * e₀.2 * e.2 := by
        gcongr
        · exact upper_of_approx he₀
        · exact upper_of_approx he₁
    _ = ((m - 1 : ℕ) : ℝ) * (1 + 1 / p) * ((N : ℝ) * e.2 * e₀.2 * e₁.2) := by
        rw [hN, Nat.cast_add]
        ring
    _ ≤ m * (1 - 1 / p) * (N * e.2 * e₀.2 * e₁.2) := by gcongr
    _ = m * (N * (1 - 1 / p) * e.2) * e₀.2 * e₁.2 := by ring
    _ ≤ m * e.1 * e₀.2 * e₁.2 := by
        gcongr
        exact lower_of_approx he

private theorem one_sub_half_pow_nonneg (t : ℕ) : 0 ≤ 1 - (1 / 2 : ℝ) ^ t :=
  sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))

/-- The per-level success factor `(1 - 2 ^ (-t)) ^ 2 (1 - 2 ^ (-extra))`: both child estimates
are good, and the branching coin is accurate. -/
noncomputable def stepFactor (t extra : ℕ) : ℝ :=
  (1 - (1 / 2 : ℝ) ^ t) ^ 2 * (1 - (1 / 2 : ℝ) ^ extra)

/-- **Lower bound for one walk.** If the counter is accurate with probability `1 - 2 ^ (-t)` and
`p ≥ 2 m - 1`, then from a node at witness length `n` with a good estimate `e`, a walk returns each
witness with probability at least `stepFactor ^ n · (1 - 1 / m) ^ n · b / a`. -/
theorem le_eval_walk (R : SelfReducible enc W) {A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)}
    {p t m extra : ℕ} (hm : 2 ≤ m) (hp : 2 * m - 1 ≤ p)
    (hA : CounterAccurate W A p t) :
    ∀ n y, R.len y = n → ∀ e, R.GoodEstimate p y e → ∀ v ∈ W y,
      ENNReal.ofReal (stepFactor t extra ^ n * levelFactor m ^ n * invEstimate e) ≤
        ProbComp.eval (R.walk A p t m extra n y e) (some v)
  | 0, y, hy, e, he, v, hv => by
    have hW := R.eq_singleton_nil hy (Finset.card_pos.2 ⟨v, hv⟩)
    obtain rfl : v = [] := Finset.mem_singleton.1 (hW ▸ hv)
    have hexact : (e.1 : ℝ) = e.2 := by simpa [hW] using he.2 hy
    rw [eval_walk_zero, ite_eq_left ⟨rfl, hW ▸ Finset.mem_singleton_self _⟩, pow_zero, pow_zero,
      one_mul, one_mul, invEstimate, ← hexact]
    exact ENNReal.ofReal_le_one.2 (div_self_le_one _)
  | n + 1, y, hy, e, he, v, hv => by
    have hpos : 0 < R.len y := by omega
    cases v with
    | nil => exact absurd (R.length_eq y [] hv) (by simp [hy])
    | cons c w =>
      have hw : w ∈ W (R.child y c) := (R.cons_mem_iff y hpos c w).1 hv
      have hδ := one_sub_half_pow_nonneg t
      have hgood (b : Bool) : ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ t) ≤
          (ProbComp.eval (R.nodeEstimate A p t (R.child y b))).toOuterMeasure
            {e' | R.GoodEstimate p (R.child y b) e'} :=
        (ENNReal.ofReal_le_iff_le_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)).2
          (nodeEstimate_good R hA _)
      rw [eval_walk_succ]
      refine le_of_le_of_eq ?_ (PMF.toOuterMeasure_apply_singleton _ _)
      have hfact : ENNReal.ofReal (stepFactor t extra ^ (n + 1) * levelFactor m ^ (n + 1) *
            invEstimate e) =
          ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ t) * (ENNReal.ofReal (1 - (1 / 2 : ℝ) ^ t) *
            ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ extra) * stepFactor t extra ^ n *
              levelFactor m ^ (n + 1) * invEstimate e)) := by
        rw [← ENNReal.ofReal_mul hδ, ← ENNReal.ofReal_mul hδ, pow_succ (stepFactor t extra),
          stepFactor]
        congr 1
        ring
      rw [hfact]
      refine Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal _ _ _ _ (hgood false)
        fun e₀ _ he₀ =>
        Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal _ _ _ _ (hgood true)
        fun e₁ _ he₁ => ?_
      rw [PMF.toOuterMeasure_apply_singleton, eval_bind_descend_some_cons]
      have gc : R.GoodEstimate p (R.child y c) (cond c e₁ e₀) := by cases c <;> assumption
      have hbc' : 0 < (cond c e₀ e₁).2 := by cases c; exacts [he₁.1.1, he₀.1.1]
      have hac := pos_of_approx gc.1 (Finset.card_pos.2 ⟨w, hw⟩) (by omega)
      have hfit := fit_of_approx (by omega) hp (R.card_eq_add hpos) he.1 he₀.1 he₁.1
      have hwc : 1 ≤ weight m e e₀ e₁ c :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hac) hbc') he.1.1
      have heq := weight_div_total_mul_eq m e e₀ e₁ c hac.ne' gc.1.1.ne' hbc'.ne'
      have hrec := le_eval_walk (extra := extra) R hm hp hA n (R.child y c)
        (by rw [R.len_child y hpos]; omega) _ gc w hw
      refine le_trans ?_ (mul_le_mul' (le_eval_choose hfit hwc) hrec)
      rw [← ENNReal.ofReal_mul (mul_nonneg (one_sub_half_pow_nonneg extra) (by positivity))]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      linear_combination
        (-(1 - (1 / 2 : ℝ) ^ extra) * stepFactor t extra ^ n * levelFactor m ^ n) * heq

end Walk

/-! ### The constants -/

section Constants

private theorem precision_aux (ℓ q : ℕ) :
    ((3 * ℓ + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ precision ℓ q ≤ (1 / 2 : ℝ) ^ q / 4 := by
  have h1 : ((3 * ℓ + 1 : ℕ) : ℝ) ≤ 4 * (2 : ℝ) ^ ℓ := by
    cast_linarith [Nat.lt_two_pow_self (n := ℓ)]
  calc ((3 * ℓ + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ precision ℓ q
      ≤ 4 * (2 : ℝ) ^ ℓ * (1 / 2 : ℝ) ^ precision ℓ q := by gcongr
    _ = (1 / 2 : ℝ) ^ q / 4 := by
        rw [precision, pow_add, pow_add, one_div_pow, one_div_pow, one_div_pow]
        field_simp
        ring

private theorem bernoulli_precision (ℓ q : ℕ) :
    1 - (1 / 2 : ℝ) ^ q / 4 ≤ (1 - (1 / 2 : ℝ) ^ precision ℓ q) ^ (3 * ℓ + 1) := by
  have hδ1 : (1 / 2 : ℝ) ^ precision ℓ q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hbern := one_add_mul_le_pow (a := -(1 / 2 : ℝ) ^ precision ℓ q) (by linarith) (3 * ℓ + 1)
  have haux := precision_aux ℓ q
  rw [← sub_eq_add_neg, mul_neg] at hbern
  cast_linarith

private theorem half_le_stepFactor_pow (ℓ q : ℕ) :
    1 / 2 ≤ stepFactor (precision ℓ q) (precision ℓ q) ^ ℓ := by
  have hq : (1 / 2 : ℝ) ^ q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h1 : (1 - (1 / 2 : ℝ) ^ precision ℓ q) ^ (3 * ℓ + 1) ≤
      (1 - (1 / 2 : ℝ) ^ precision ℓ q) ^ (3 * ℓ) :=
    pow_le_pow_of_le_one (one_sub_half_pow_nonneg _)
      (sub_le_self _ (by positivity)) (Nat.le_succ _)
  have heq : stepFactor (precision ℓ q) (precision ℓ q) ^ ℓ =
      (1 - (1 / 2 : ℝ) ^ precision ℓ q) ^ (3 * ℓ) := by
    rw [stepFactor, show (1 - (1 / 2 : ℝ) ^ precision ℓ q) ^ 2 *
      (1 - (1 / 2 : ℝ) ^ precision ℓ q) = (1 - (1 / 2 : ℝ) ^ precision ℓ q) ^ 3 by ring, ← pow_mul]
  linarith [bernoulli_precision ℓ q, h1, heq]

private theorem half_le_levelFactor_pow (ℓ : ℕ) : 1 / 2 ≤ levelFactor (damping ℓ) ^ ℓ := by
  have hpos : (0 : ℝ) < ((2 * ℓ + 2 : ℕ) : ℝ) := by positivity
  have hm : levelFactor (damping ℓ) = 1 + -(1 / ((2 * ℓ + 2 : ℕ) : ℝ)) := by
    rw [levelFactor, damping, Nat.add_succ_sub_one]
    push_cast
    field_simp
    ring
  have hle : 1 / ((2 * ℓ + 2 : ℕ) : ℝ) ≤ 1 := (div_le_one hpos).2 (by cast_linarith)
  have hbern := one_add_mul_le_pow (a := -(1 / ((2 * ℓ + 2 : ℕ) : ℝ))) (by linarith) ℓ
  have hfrac : (ℓ : ℝ) * (1 / ((2 * ℓ + 2 : ℕ) : ℝ)) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_div_iff₀ hpos two_pos]
    cast_linarith
  rw [← hm, mul_neg] at hbern
  linarith

private theorem final_aux (ℓ q : ℕ) :
    1 - (1 / 2 : ℝ) ^ q ≤ (1 - (1 / 2 : ℝ) ^ precision ℓ q) *
      stepFactor (precision ℓ q) (precision ℓ q) ^ ℓ * (1 - (7 / 8 : ℝ) ^ trials q) := by
  have hA : 1 - (1 / 2 : ℝ) ^ q / 4 ≤ (1 - (1 / 2 : ℝ) ^ precision ℓ q) *
      stepFactor (precision ℓ q) (precision ℓ q) ^ ℓ := by
    convert bernoulli_precision ℓ q using 1
    rw [stepFactor, show (1 - (1 / 2 : ℝ) ^ precision ℓ q) ^ 2 *
      (1 - (1 / 2 : ℝ) ^ precision ℓ q) = (1 - (1 / 2 : ℝ) ^ precision ℓ q) ^ 3 by ring,
      ← pow_mul, ← pow_succ']
  have hc : (7 / 8 : ℝ) ^ trials q ≤ (1 / 2) ^ q / 4 := by
    rw [trials, pow_mul, show (1 / 2 : ℝ) ^ q / 4 = (1 / 2) ^ (q + 2) by rw [pow_add]; ring]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hq1 : (1 / 2 : ℝ) ^ q ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) q]

end Constants

/-! ### One trial -/

section Trial

/-- A trial only returns witnesses. -/
theorem eval_trial_eq_zero (R : SelfReducible enc W) (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)) (x : α)
    (q : ℕ) (e : ℕ × ℕ) {v : List Bool} (hv : v ∉ W x) :
    ProbComp.eval (R.trial A x q e) (some v) = 0 :=
  eval_walk_eq_zero R A _ _ _ _ _ x rfl e v hv

/-- The rejection probability of a trial and its probabilities of the witnesses add up to `1`. -/
theorem eval_trial_none_add_sum (R : SelfReducible enc W) (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ))
    (x : α) (q : ℕ) (e : ℕ × ℕ) :
    ProbComp.eval (R.trial A x q e) none +
      ∑ w ∈ W x, ProbComp.eval (R.trial A x q e) (some w) = 1 := by
  have h := (ProbComp.eval (R.trial A x q e)).tsum_coe
  rwa [Probability.tsum_option_eq,
    tsum_eq_sum (s := W x) (fun _ => R.eval_trial_eq_zero A x q e)] at h

private theorem le_eval_trial_toReal (R : SelfReducible enc W)
    {A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)} {x : α} {q : ℕ}
    (hA : CounterAccurate W A (counterAccuracy (R.len x)) (precision (R.len x) q))
    {e : ℕ × ℕ} (he : R.GoodEstimate (counterAccuracy (R.len x)) x e) {w : List Bool}
    (hw : w ∈ W x) :
    stepFactor (precision (R.len x) q) (precision (R.len x) q) ^ R.len x *
        (levelFactor (damping (R.len x)) ^ R.len x * invEstimate e) ≤
      (ProbComp.eval (R.trial A x q e) (some w)).toReal := by
  have h := le_eval_walk (p := counterAccuracy (R.len x)) (m := damping (R.len x))
    (extra := precision (R.len x) q) R (by rw [damping]; omega)
    (by rw [damping, counterAccuracy]; omega) hA (R.len x) x rfl e he w hw
  rw [mul_assoc] at h
  exact (ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _)).1 h

private theorem one_eighth_le {N ℓ q : ℕ} {e : ℕ × ℕ} (hN : 0 < N)
    (he : ApproxWithin N (counterAccuracy ℓ) e.1 e.2) :
    1 / 8 ≤ (N : ℝ) * (stepFactor (precision ℓ q) (precision ℓ q) ^ ℓ *
      (levelFactor (damping ℓ) ^ ℓ * invEstimate e)) := by
  have h3p : 3 ≤ counterAccuracy ℓ := Nat.le_add_left 3 _
  have ha' : (0 : ℝ) < e.1 := Nat.cast_pos.2 (pos_of_approx he hN (by omega))
  have hinv : (1 : ℝ) / counterAccuracy ℓ ≤ 1 / 3 :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h3p)
  have hu : (e.1 : ℝ) ≤ N * (1 + 1 / 3) * e.2 := (upper_of_approx he).trans (by gcongr)
  have h3 : (3 / 4 : ℝ) ≤ N * invEstimate e := by
    rw [invEstimate, mul_div_assoc', le_div_iff₀ ha']
    linarith
  have h5 : (1 / 4 : ℝ) ≤
      stepFactor (precision ℓ q) (precision ℓ q) ^ ℓ * levelFactor (damping ℓ) ^ ℓ := by
    nlinarith [half_le_stepFactor_pow ℓ q, half_le_levelFactor_pow ℓ]
  nlinarith

/-- **The acceptance probability of a trial.** If the counter is accurate and the root estimate
`e` is good, then a trial from an instance with at least one witness rejects with probability at
most `7 / 8`, so it returns a witness with probability at least `1 / 8`. -/
theorem eval_trial_none_le (R : SelfReducible enc W) {A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)} {x : α}
    {q : ℕ}
    (hA : CounterAccurate W A (counterAccuracy (R.len x)) (precision (R.len x) q))
    {e : ℕ × ℕ} (he : R.GoodEstimate (counterAccuracy (R.len x)) x e) (hW : (W x).Nonempty) :
    ProbComp.eval (R.trial A x q e) none ≤ 7 / 8 := by
  have hsl := Finset.card_nsmul_le_sum (W x) (fun w => (ProbComp.eval (R.trial A x q e)
    (some w)).toReal) _ fun w hw => le_eval_trial_toReal R hA he hw
  rw [nsmul_eq_mul] at hsl
  have htot : (ProbComp.eval (R.trial A x q e) none).toReal +
      ∑ w ∈ W x, (ProbComp.eval (R.trial A x q e) (some w)).toReal = 1 := by
    ennreal_to_real using eval_trial_none_add_sum R A x q e
  ennreal_to_real
  linarith [hsl, one_eighth_le (q := q) (Finset.card_pos.2 hW) he.1, htot]

end Trial

/-! ### The output law of the sampler -/

section Sampler

private theorem retry_bound {P f L U κ' c : ℝ} {N T : ℕ} (hN : 0 < N) (hL : L = κ' * U)
    (hκ' : 0 ≤ κ') (hP : L ≤ P) (hf0 : 0 ≤ f) (hfs : N * L ≤ 1 - f) (hfu : 1 - f ≤ N * U)
    (h8 : 1 / 8 ≤ N * L) (hc : c = (7 / 8 : ℝ) ^ T) :
    κ' * (1 - c) / N ≤ P * ∑ i ∈ Finset.range T, f ^ i := by
  set g := ∑ i ∈ Finset.range T, f ^ i
  have hg0 : 0 ≤ g := Finset.sum_nonneg fun i _ => pow_nonneg hf0 i
  have hfT : f ^ T ≤ c := hc ▸ pow_le_pow_left₀ hf0 (by linarith) T
  have h1 : 1 - c ≤ N * U * g := by nlinarith [geom_sum_mul_neg f T]
  rw [div_le_iff₀' (Nat.cast_pos.2 hN)]
  nlinarith [mul_le_mul_of_nonneg_left h1 hκ', mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hg0]

/-- **The retry loop at a good root estimate.** With the sampler's parameters, a good root
estimate `e` makes the retry loop return each witness with probability at least
`(1 - 2 ^ (-t)) ^ (3 ℓ) (1 - (7 / 8) ^ T) / |W x|`, where `t = precision ℓ q`, `ℓ = R.len x` and
`T = trials q`. -/
theorem le_eval_retry (R : SelfReducible enc W) {A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)} {x : α} {q : ℕ}
    (hA : CounterAccurate W A (counterAccuracy (R.len x)) (precision (R.len x) q))
    {e : ℕ × ℕ}
    (hsupp : R.len x = 0 → e ∈ (ProbComp.eval (R.nodeEstimate A (counterAccuracy (R.len x))
      (precision (R.len x) q) x)).support)
    (he : R.GoodEstimate (counterAccuracy (R.len x)) x e) {v : List Bool} (hv : v ∈ W x) :
    ENNReal.ofReal (stepFactor (precision (R.len x) q) (precision (R.len x) q) ^ R.len x *
        (1 - (7 / 8 : ℝ) ^ trials q) / (W x).card) ≤
      ProbComp.eval (Option.join <$> OracleComp.retry (fun o : Option (List Bool) => o.isSome)
        (R.trial A x q e) (trials q)) (some v) := by
  have hN : 0 < (W x).card := Finset.card_pos.2 ⟨v, hv⟩
  have htotr : (ProbComp.eval (R.trial A x q e) none).toReal +
      ∑ w ∈ W x, (ProbComp.eval (R.trial A x q e) (some w)).toReal = 1 := by
    ennreal_to_real using eval_trial_none_add_sum R A x q e
  have hsl := Finset.card_nsmul_le_sum (W x) (fun w => (ProbComp.eval (R.trial A x q e)
    (some w)).toReal) _ fun w hw => le_eval_trial_toReal R hA he hw
  have hsu := Finset.sum_le_card_nsmul (W x) (fun w => (ProbComp.eval (R.trial A x q e)
    (some w)).toReal) (levelFactor (damping (R.len x)) ^ R.len x * invEstimate e) fun w _ =>
    ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (pow_nonneg (levelFactor_nonneg _) _) (invEstimate_nonneg e))
      (eval_walk_le R A _ _ _ _ (R.len x) x rfl e hsupp w)
  rw [nsmul_eq_mul] at hsl hsu
  have hnone : {o : Option (List Bool) | ¬ o.isSome = true} = {none} := by ext (_ | _) <;> simp
  rw [ProbComp.eval_map]
  refine le_trans ?_ (Probability.PMF.le_map_apply _ Option.join (some (some v)))
  rw [ProbComp.eval_eq_evalWith, OracleComp.evalWith_retry_some, ← ProbComp.eval_eq_evalWith,
    hnone, PMF.toOuterMeasure_apply_singleton]
  simp only [Option.isSome_some, ↓reduceIte]
  ennreal_to_real
  exact retry_bound hN rfl (by linarith [half_le_stepFactor_pow (R.len x) q])
    (le_eval_trial_toReal R hA he hv) ENNReal.toReal_nonneg
    (by linarith) (by linarith) (one_eighth_le hN he.1) rfl

/-- Every successful output of the counting-to-sampling algorithm is a witness, even if
the counter makes an inaccurate estimate. -/
theorem sampler_eq_zero_of_notMem (R : SelfReducible enc W) (A : α → ℕ → ℕ → ProbComp (ℕ × ℕ))
    (x : α) (q : ℕ) {v : List Bool} (hv : v ∉ W x) :
    ProbComp.eval (R.sampler A x q) (some v) = 0 := by
  rw [sampler, ProbComp.eval_bind]
  refine Probability.PMF.bind_apply_eq_zero_of_forall_eq_zero _ fun e _ => ?_
  rw [ProbComp.eval_map]
  refine Probability.PMF.map_apply_eq_zero_of_forall_ne _ fun
    | none, _, h | some none, _, h => by simp at h
    | some (some w), hw, h => by
      obtain rfl : w = v := by simpa using h
      exact hw (by rw [ProbComp.eval_eq_evalWith, OracleComp.evalWith_retry_some,
        ← ProbComp.eval_eq_evalWith, eval_trial_eq_zero R A x q e hv]; simp)

/-- **Approximate counting gives almost uniform sampling** (output law). If `A` estimates the
number of witnesses within relative error `1 / p` with probability at least `1 - 2 ^ (-t)`, for
all `p > 0` and `t` (`CounterAccurate`), then
the sampler built from `A` has output law within statistical distance `2 ^ (-q)` of the uniform law
on the witnesses of `x`. -/
theorem closeTo_sampler (R : SelfReducible enc W) {A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hA : ∀ p t, 0 < p → CounterAccurate W A p t) (x : α) (q : ℕ) :
    Probability.CloseTo (ProbComp.eval (R.sampler A x q)) (uniformWitness (W x))
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ q)) := by
  have hA' := hA (counterAccuracy (R.len x)) (precision (R.len x) q)
    (by rw [counterAccuracy]; omega)
  refine closeTo_uniformWitness_of_le (by positivity) (fun v hv => ?_) (fun hW v =>
    R.sampler_eq_zero_of_notMem A x q (by simp [hW]))
  rw [sampler, ProbComp.eval_bind]
  refine le_of_le_of_eq ?_ (PMF.toOuterMeasure_apply_singleton _ _)
  refine le_trans ?_ (Probability.PMF.toOuterMeasure_bind_ge_mul_ennreal _ _
    {e | R.GoodEstimate (counterAccuracy (R.len x)) x e} _
    ((ENNReal.ofReal_le_iff_le_toReal (Probability.PMF.toOuterMeasure_ne_top _ _)).2
      (nodeEstimate_good R hA' x)) fun e hsupp he => by
    rw [PMF.toOuterMeasure_apply_singleton]
    exact le_eval_retry R hA' (fun _ => hsupp) he hv)
  rw [← ENNReal.ofReal_mul (one_sub_half_pow_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', ← mul_assoc]
  exact div_le_div_of_nonneg_right (final_aux (R.len x) q) (Nat.cast_nonneg _)

/-- **Additive approximation to uniform sampling.** The sampler built from a fully polynomial
randomized approximation scheme for the number of witnesses has output law within statistical
distance `2 ^ (-q)` of the uniform law on the witnesses, for every instance and accuracy `q`. This
additive estimate gives pointwise relative accuracy at increased precision. -/
theorem closeTo_sampler_of_isFPRAS (R : SelfReducible enc W) {A : α → ℕ → ℕ → ProbComp (ℕ × ℕ)}
    (hA : IsFPRAS enc (fun x => (W x).card) A) (x : α) (q : ℕ) :
    Probability.CloseTo (ProbComp.eval (R.sampler A x q)) (uniformWitness (W x))
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ q)) :=
  R.closeTo_sampler (fun p t hp x => hA.2 x p t hp) x q

end Sampler

end Cslib.Complexity.SelfReducible
