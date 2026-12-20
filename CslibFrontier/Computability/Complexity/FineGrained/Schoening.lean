/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.Flip
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.InformationTheory.Hamming
public import CslibFrontier.Probability.PMF
import CslibFrontier.Foundations.Combinatorics.BinomialTail
import CslibFrontier.Foundations.Data.BitString.Hamming
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Tactic.LinarithCast

/-!
# Schöning's random walk for k-SAT

Schöning's algorithm searches for a satisfying assignment of a CNF formula by local search with
restarts. One *trial* draws a uniformly random assignment and then performs `3 n` steps, where `n`
is the number of variables. Each step stops if the formula is satisfied. Otherwise it takes the
first unsatisfied clause, chooses one of its literal occurrences uniformly, and flips that
variable (`Cslib.Complexity.Schoening.walk`, `Cslib.Complexity.Schoening.trial`)
[Schöning][Schoening1999].

For `k ≥ 3` and a satisfiable formula whose clauses have at most `k` literals, a trial succeeds
with probability at least `((k - 1)/k)^{k - 3} (k / (2(k - 1)))^n / (3 n + 1)`
(`Cslib.Complexity.Schoening.trial_success_of_length_le`); for `k = 3` this is
`(3 / 4) ^ n / (3 n + 1)` (`Cslib.Complexity.Schoening.trial_success`). So about
`(2 - 2/k)^n` independent trials find a satisfying assignment with high probability, exponentially
faster than the `2 ^ n` assignments of brute force. Schöning states the bound up to a polynomial
factor; the factors `((k - 1)/k)^{k - 3}` and `1 / (3 n + 1)` are this file's explicit constants.

The proof compares the walk with a biased random walk on distances. Fix a satisfying assignment
`σ⋆`. A step changes the Hamming distance to `σ⋆` by one. Since `σ⋆` satisfies the chosen clause
and the current assignment does not, at least one of its at most `k` literals moves toward `σ⋆`.
Let `hit k t d` be the probability that a walk on `ℕ`, stepping down with probability `1 / k` and
up with probability `(k - 1) / k`, reaches `0` from `d` within `t` steps
(`Cslib.Complexity.Schoening.hit`). It is antitone in `d` (`hit_succ_le`), so by induction on `t`
the trial walk succeeds with probability at least `hit k t (dist σ σ⋆)` (`hit_le_succeedProb`).
No coupling is needed.

Write `d = (k - 2) i + e` with `e < k - 2`. A path of `i + d` down-steps and `i` up-steps reaches
`0` from `d` within `ki + e ≤ 3d` steps (`choose_mul_le_hit`). The middle weight
`C(ki, i) (k - 1)^{ki - i}` is the largest of the `ki + 1` terms of `((k - 1) + 1)^{ki}`
(`pow_le_choose_mul`), which gives `hit k (3 d) d ≥ ((k - 1)/k)^{k - 3} (k - 1)^{-d} / (3 d + 1)`
(`inv_le_hit`). Averaging `(k - 1)^{-dist}` over a uniform start gives `(k / (2(k - 1)))^n`, a
product over the coordinates (`sum_pow_hammingDist`).

## Main definitions

* `Cslib.Complexity.Schoening.walk`: `t` steps of the local search from an assignment.
* `Cslib.Complexity.Schoening.trial`: a uniform start followed by `3 n` steps.
* `Cslib.Complexity.Schoening.hit`: hitting probabilities of the biased walk.

## Main results

* `Cslib.Complexity.Schoening.hit_le_succeedProb`: the local search dominates the biased walk.
* `Cslib.Complexity.Schoening.choose_mul_le_hit`: path counting for the biased walk.
* `Cslib.Complexity.Schoening.pow_le_choose_mul`: `k^{ki} ≤ C(ki, i) (k - 1)^{ki - i} (ki + 1)`.
* `Cslib.Complexity.Schoening.inv_le_hit`: the hitting bound from distance `d` within `3 d` steps.
* `Cslib.Complexity.Schoening.trial_success_of_length_le`: Schöning's bound for k-SAT.
* `Cslib.Complexity.Schoening.trial_success`: a trial for 3-SAT succeeds with probability at
  least `(3 / 4) ^ n / (3 n + 1)`.

## References

* [U. Schöning, *A probabilistic algorithm for k-SAT and constraint satisfaction
  problems*][Schoening1999]
-/

@[expose] public section

namespace Cslib.Complexity.Schoening

open Cslib.BitString Cslib.Logic.PL Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The algorithm -/

/-- The first clause of `φ` that `σ` falsifies, if any. -/
def firstUnsat (φ : CNF V) (σ : V → Bool) : Option (Clause V) :=
  φ.find? fun c => !c.eval σ

/-- Flip the variable of a uniformly chosen literal occurrence of `c`. The empty clause, which no
assignment satisfies, leaves the assignment unchanged. -/
noncomputable def flipStep (c : Clause V) (σ : V → Bool) : PMF (V → Bool) :=
  if h : c.length = 0 then PMF.pure σ else
    haveI : NeZero c.length := ⟨h⟩
    (Probability.PMF.uniformOfFintype (Fin c.length)).map fun i => flipOn {(c.get i).1} σ

/-- **Schöning's local search**: `t` steps from `σ`. Each step stops if `φ` is satisfied, and
otherwise flips a uniformly chosen variable of the first unsatisfied clause. -/
noncomputable def walk (φ : CNF V) : ℕ → (V → Bool) → PMF (V → Bool)
  | 0, σ => PMF.pure σ
  | t + 1, σ =>
    match firstUnsat φ σ with
    | none => PMF.pure σ
    | some c => (flipStep c σ).bind (walk φ t)

/-- **One trial of Schöning's algorithm**: a uniformly random assignment followed by `3 n` steps of
local search, where `n` is the number of variables. -/
noncomputable def trial (φ : CNF V) : PMF (V → Bool) :=
  (Probability.PMF.uniformOfFintype (V → Bool)).bind (walk φ (3 * Fintype.card V))

/-- The probability that `μ` produces an assignment satisfying `φ`. -/
noncomputable def succeedProb (φ : CNF V) (μ : PMF (V → Bool)) : ℝ :=
  (μ.toOuterMeasure {σ | φ.eval σ = true}).toReal

/-! ### The biased walk -/

/-- The probability that a walk on `ℕ` that steps down with probability `1 / k` and up with
probability `(k - 1) / k` reaches `0` from `d` within `t` steps. -/
noncomputable def hit (k : ℕ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | t + 1, d + 1 => (hit k t d + ((k : ℝ) - 1) * hit k t (d + 2)) / k

variable {k : ℕ}

@[simp] theorem hit_zero_right (k t : ℕ) : hit k t 0 = 1 := by cases t <;> rfl

@[simp] theorem hit_zero_succ (k d : ℕ) : hit k 0 (d + 1) = 0 := rfl

theorem hit_succ_succ (k t d : ℕ) :
    hit k (t + 1) (d + 1) = (hit k t d + ((k : ℝ) - 1) * hit k t (d + 2)) / k :=
  rfl

theorem hit_nonneg (hk : 1 ≤ k) (t d : ℕ) : 0 ≤ hit k t d := by
  have : (0 : ℝ) ≤ (k : ℝ) - 1 := by cast_linarith
  induction t generalizing d with
  | zero => cases d <;> simp [hit_zero_right, hit_zero_succ]
  | succ t ih =>
    cases d with
    | zero => norm_num
    | succ d =>
      have := ih d
      have := ih (d + 2)
      rw [hit_succ_succ]
      positivity

theorem hit_le_one (hk : 1 ≤ k) (t d : ℕ) : hit k t d ≤ 1 := by
  induction t generalizing d with
  | zero => cases d <;> simp [hit_zero_right, hit_zero_succ]
  | succ t ih =>
    cases d with
    | zero => norm_num
    | succ d =>
      rw [hit_succ_succ, div_le_one (by cast_linarith)]
      cast_nlinarith [ih d, ih (d + 2)]

/-- Hitting `0` is less likely from farther away. -/
theorem hit_succ_le (hk : 1 ≤ k) (t d : ℕ) : hit k t (d + 1) ≤ hit k t d := by
  have : (0 : ℝ) ≤ (k : ℝ) - 1 := by cast_linarith
  induction t generalizing d with
  | zero => cases d <;> simp [hit_zero_right, hit_zero_succ]
  | succ t ih =>
    cases d with
    | zero => exact hit_le_one hk _ _
    | succ d =>
      rw [hit_succ_succ, hit_succ_succ]
      gcongr <;> exact ih _

theorem hit_antitone (hk : 1 ≤ k) (t : ℕ) : Antitone (hit k t) :=
  antitone_nat_of_succ_le (hit_succ_le hk t)

/-- Hitting `0` is more likely with more time. -/
theorem hit_le_hit_succ (hk : 1 ≤ k) (t d : ℕ) : hit k t d ≤ hit k (t + 1) d := by
  have : (0 : ℝ) ≤ (k : ℝ) - 1 := by cast_linarith
  induction t generalizing d with
  | zero => cases d <;> simp [hit_nonneg hk]
  | succ t ih =>
    cases d with
    | zero => simp
    | succ d =>
      rw [hit_succ_succ, hit_succ_succ]
      gcongr <;> exact ih _

theorem hit_monotone (hk : 1 ≤ k) (d : ℕ) : Monotone fun t => hit k t d :=
  monotone_nat_of_le_succ fun t => hit_le_hit_succ hk t d

/-- A single binomial weight is at most one. -/
private theorem choose_mul_pow_le_one (hk : 1 ≤ k) (a b : ℕ) :
    ((a + b).choose a : ℝ) * (1 / k) ^ b * (((k : ℝ) - 1) / k) ^ a ≤ 1 := by
  have : (0 : ℝ) ≤ (k : ℝ) - 1 := by cast_linarith
  have hle := single_le_sum
    (f := fun i => (((k : ℝ) - 1) / k) ^ i * (1 / k) ^ (a + b - i) * ((a + b).choose i : ℝ))
    (fun _ _ => by positivity) (mem_range.mpr (by omega : a < a + b + 1))
  rw [← add_pow, ← add_div, sub_add_cancel, div_self (by cast_linarith), one_pow,
    Nat.add_sub_cancel_left] at hle
  linarith

/-- **Path counting.** Any sequence of `b` down-steps and `a` up-steps with `d + a ≤ b` reaches `0`
from `d`, so the biased walk reaches `0` from `d` within `a + b` steps with probability at least
`C(a + b, a) (1/k)^b ((k - 1)/k)^a`. -/
theorem choose_mul_le_hit (hk : 1 ≤ k) (a b d : ℕ) (h : d + a ≤ b) :
    ((a + b).choose a : ℝ) * (1 / k) ^ b * (((k : ℝ) - 1) / k) ^ a ≤ hit k (a + b) d := by
  have hkm : (0 : ℝ) ≤ (k : ℝ) - 1 := by cast_linarith
  induction hm : a + b generalizing a b d with
  | zero =>
    obtain ⟨rfl, rfl, rfl⟩ : a = 0 ∧ b = 0 ∧ d = 0 := by omega
    simp
  | succ m ih =>
    cases d with
    | zero => simpa [← hm] using choose_mul_pow_le_one hk a b
    | succ d =>
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [hit_succ_succ, le_div_iff₀ (by cast_linarith)]
      cases a with
      | zero =>
        refine (le_add_of_le_of_nonneg (ih 0 b d (by omega) (by omega))
          (mul_nonneg hkm (hit_nonneg hk m (d + 2)))).trans_eq' ?_
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one, pow_succ]
        field_simp
      | succ a =>
        refine (add_le_add (ih (a + 1) b d (by omega) (by omega))
          (mul_le_mul_of_nonneg_left (ih a (b + 1) (d + 2) (by omega) (by omega)) hkm)).trans_eq' ?_
        rw [Nat.choose_succ_succ, Nat.cast_add, pow_succ _ b, pow_succ _ a]
        field_simp
        ring

/-! ### The middle binomial weight -/

/-- **The middle binomial weight**: `k^{ki} ≤ C(ki, i) (k - 1)^{ki - i} (ki + 1)`, since the middle
weight is the largest of the `ki + 1` weights of `((k - 1) + 1)^{ki}`. -/
theorem pow_le_choose_mul (hk : 1 ≤ k) (i : ℕ) :
    k ^ (k * i) ≤ (k * i).choose i * (k - 1) ^ (k * i - i) * (k * i + 1) := by
  have hk0 : (0 : ℝ) < k := by cast_linarith
  have hi : i ≤ k * i := Nat.le_mul_of_pos_left i hk
  have hsum : (1 : ℝ) ≤ (k * i + 1 : ℕ) *
      (((k * i).choose i : ℝ) * (1 / k) ^ i * (1 - 1 / k) ^ (k * i - i)) :=
    (sum_choose_mul_pow_eq_one (k * i) (1 / k)).symm.trans_le <|
      (sum_le_sum fun a ha => choose_mul_pow_le_mode (p := 1 / k) hi
        (by rw [Nat.cast_mul, mul_one_div, mul_div_cancel_left₀ _ hk0.ne'])
        (by positivity) (div_le_one_of_le₀ (by cast_linarith) hk0.le)
        (Nat.lt_succ_iff.mp (mem_range.mp ha))).trans_eq
          (by rw [sum_const, card_range, nsmul_eq_mul])
  rw [show (1 : ℝ) - 1 / k = ((k - 1 : ℕ) : ℝ) / k by
      rw [Nat.cast_sub hk, Nat.cast_one, sub_div, div_self hk0.ne'],
    div_pow, div_pow, one_pow] at hsum
  field_simp at hsum
  rw [← pow_add, Nat.add_sub_cancel' hi] at hsum
  exact (Nat.cast_le (α := ℝ)).mp (by cast_linarith)

/-- From distance `d`, the biased walk reaches `0` within `3 d` steps with probability at least
`((k - 1)/k)^{k - 3} (k - 1)^{-d} / (3 d + 1)`, for `k ≥ 3`. Write `d = (k - 2) i + e` with
`e < k - 2`; the paths with `i` up-steps and `i + d` down-steps have length `ki + e ≤ 3d`. -/
theorem inv_le_hit (hk : 3 ≤ k) (d : ℕ) :
    (((k : ℝ) - 1) / k) ^ (k - 3) * (1 / ((k : ℝ) - 1)) ^ d / (3 * d + 1) ≤ hit k (3 * d) d := by
  set i := d / (k - 2)
  set e := d % (k - 2)
  have hdie : (k - 2) * i + e = d := Nat.div_add_mod d (k - 2)
  have he : e < k - 2 := Nat.mod_lt d (by omega)
  have hlen : i + (i + d) = k * i + e := by
    have := Nat.mul_le_mul_right i hk
    rw [← hdie, Nat.sub_mul] at *
    omega
  have hle3 : k * i + e ≤ 3 * d := by
    have := Nat.div_le_self d (k - 2)
    omega
  refine le_trans ?_ ((choose_mul_le_hit (by omega) i (i + d) d (by omega)).trans
    (hit_monotone (by omega) d (by omega)))
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  have hk0 : (0 : ℝ) < k := by cast_linarith
  have hpow : (((k : ℝ) - 1) / k) ^ (k - 3) ≤ (((k : ℝ) - 1) / k) ^ e :=
    pow_le_pow_of_le_one (by positivity) ((div_le_one hk0).mpr (by linarith)) (by omega)
  refine le_trans (by gcongr : _ ≤ (((k : ℝ) - 1) / k) ^ e * _ / _) ?_
  have hnat : (k - 1) ^ e * k ^ (i + d + i) ≤
      k ^ e * (k - 1) ^ (d + i) * (3 * d + 1) * (i + (i + d)).choose i := by
    rw [show i + d + i = k * i + e by omega, show d + i = (k * i - i) + e by omega,
      pow_add, pow_add]
    have hmid := (pow_le_choose_mul (by omega) i).trans <|
      Nat.mul_le_mul (Nat.mul_le_mul_right _
        (hlen.symm ▸ Nat.choose_le_choose i (Nat.le_add_right _ _)))
        (show k * i + 1 ≤ 3 * d + 1 by omega)
    exact ((Nat.mul_le_mul_left ((k - 1) ^ e * k ^ e) hmid).trans_eq' (by ring)).trans_eq (by ring)
  have hreal : ((k : ℝ) - 1) ^ e * (k : ℝ) ^ (i + d + i) ≤
      (k : ℝ) ^ e * ((k : ℝ) - 1) ^ (d + i) * (3 * d + 1) * ((i + (i + d)).choose i : ℝ) := by
    rw [← Nat.cast_one, ← Nat.cast_sub (by omega)]
    exact_mod_cast hnat
  simp only [div_pow, one_pow]
  field_simp
  rw [pow_add (k : ℝ), pow_add ((k : ℝ) - 1)] at hreal
  linarith

/-! ### The local search dominates the biased walk -/

omit [Fintype V] [DecidableEq V] in
theorem succeedProb_pure (φ : CNF V) (σ : V → Bool) :
    succeedProb φ (PMF.pure σ) = if φ.eval σ = true then 1 else 0 := by
  rw [succeedProb, PMF.toOuterMeasure_pure_apply]
  split_ifs <;> simp_all

omit [Fintype V] [DecidableEq V] in
theorem succeedProb_nonneg (φ : CNF V) (μ : PMF (V → Bool)) : 0 ≤ succeedProb φ μ :=
  ENNReal.toReal_nonneg

omit [Fintype V] in
/-- The success probability of one step followed by `t` more is the average over the literal
occurrences of the chosen clause. -/
private theorem succeedProb_flipStep_bind (φ : CNF V) {c : Clause V} (hc : c.length ≠ 0)
    (σ : V → Bool) (μ : (V → Bool) → PMF (V → Bool)) :
    haveI : NeZero c.length := ⟨hc⟩
    succeedProb φ ((flipStep c σ).bind μ) =
      ∑ i : Fin c.length, (c.length : ℝ)⁻¹ * succeedProb φ (μ (flipOn {(c.get i).1} σ)) := by
  have : NeZero c.length := ⟨hc⟩
  simp only [flipStep, hc, ↓reduceDIte]
  rw [PMF.bind_map, succeedProb, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Function.comp_apply, succeedProb]

/-- **The local search dominates the biased walk.** If `σ⋆` satisfies `φ` and every clause of `φ`
has at most `k ≥ 1` literals, then `t` steps from `σ` reach a satisfying assignment with probability
at least `hit k t (dist σ σ⋆)`. -/
theorem hit_le_succeedProb (hk : 1 ≤ k) {φ : CNF V} {σs : V → Bool} (hs : φ.eval σs = true)
    (h3 : ∀ c ∈ φ, c.length ≤ k) (t : ℕ) (σ : V → Bool) :
    hit k t (hammingDist σ σs) ≤ succeedProb φ (walk φ t σ) := by
  induction t generalizing σ with
  | zero =>
    rw [walk, succeedProb_pure]
    cases hd : hammingDist σ σs with
    | zero => simp [hammingDist_eq_zero.mp hd, hs]
    | succ d => split_ifs <;> simp
  | succ t ih =>
    rw [walk]
    cases hfu : firstUnsat φ σ with
    | none =>
      have hsat : φ.eval σ = true :=
        (CNF.eval_eq_true_iff _ _).2 fun c hc => by simpa using List.find?_eq_none.mp hfu c hc
      simpa only [succeedProb_pure, hsat, ite_true] using hit_le_one hk _ _
    | some c =>
      have hc : c ∈ φ := List.mem_of_find?_eq_some hfu
      have hnsat : ¬c.eval σ = true := by simpa using List.find?_some hfu
      obtain ⟨l, hl, hls⟩ :=
        (Clause.eval_eq_true_iff σs c).mp ((CNF.eval_eq_true_iff σs φ).mp hs c hc)
      have hne : σ l.1 ≠ σs l.1 := fun h =>
        hnsat ((Clause.eval_eq_true_iff σ c).mpr ⟨l, hl, h.trans hls⟩)
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero fun h =>
        hne (congrFun (hammingDist_eq_zero.mp h) _)
      have hlen : c.length ≠ 0 := (List.length_pos_of_mem hl).ne'
      have : NeZero c.length := ⟨hlen⟩
      rw [hd, hit_succ_succ, succeedProb_flipStep_bind φ hlen, ← mul_sum, inv_mul_eq_div]
      refine le_trans (b := (hit k t d + ((c.length : ℝ) - 1) * hit k t (d + 2)) / c.length) ?_
        (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      · rw [div_le_div_iff₀ (by cast_linarith) (by cast_linarith [Nat.pos_of_ne_zero hlen])]
        cast_nlinarith [hit_antitone hk t (by omega : d ≤ d + 2), h3 c hc]
      · obtain ⟨i₀, hi₀⟩ := List.get_of_mem hl
        rw [← add_sum_erase _ _ (mem_univ i₀)]
        refine add_le_add ?_ ((sum_le_sum (f := fun _ => hit k t (d + 2)) fun i _ =>
            (hit_antitone hk t ?_).trans (ih _)).trans_eq' ?_)
        · simpa only [hi₀, hammingDist_flip, hd, ite_eq_right hne, Nat.succ_sub_one] using
            ih (flipOn {(c.get i₀).1} σ)
        · rw [hammingDist_flip, hd]
          split_ifs <;> omega
        · simp [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hlen)]

/-! ### Schöning's bound -/

omit [DecidableEq V] in
/-- Averaging `q^{dist(σ, τ)}` over all assignments `σ` gives `(1 + q)^n`, a product over the
coordinates. -/
theorem sum_pow_hammingDist [DecidableEq V] (q : ℝ) (τ : V → Bool) :
    ∑ σ : V → Bool, q ^ hammingDist σ τ = (1 + q) ^ Fintype.card V := by
  have hprod (σ : V → Bool) : q ^ hammingDist σ τ = ∏ i, if σ i = τ i then 1 else q := by
    simp [prod_ite, hammingDist]
  have hb (i : V) : ∑ b : Bool, (if b = τ i then (1 : ℝ) else q) = 1 + q := by
    cases τ i <;> simp [add_comm]
  simp only [hprod, ← Fintype.prod_sum (fun i b => if b = τ i then (1 : ℝ) else q), hb,
    prod_const, card_univ]

/-- **Schöning's theorem for k-SAT, one trial.** For `k ≥ 3` and a satisfiable CNF formula on `n`
variables whose clauses have at most `k` literals, one trial of Schöning's algorithm finds a
satisfying assignment with probability at least
`((k - 1)/k)^{k - 3} (k / (2 (k - 1)))^n / (3 n + 1)`. -/
theorem trial_success_of_length_le (hk : 3 ≤ k) {φ : CNF V} (hφ : φ.Satisfiable)
    (hlen : ∀ c ∈ φ, c.length ≤ k) :
    (((k : ℝ) - 1) / k) ^ (k - 3) * ((k : ℝ) / (2 * ((k : ℝ) - 1))) ^ Fintype.card V /
        (3 * Fintype.card V + 1) ≤ succeedProb φ (trial φ) := by
  obtain ⟨σs, hs⟩ := hφ
  let n := Fintype.card V
  have hk1 : (1 : ℝ) < (k : ℝ) - 1 := by cast_linarith
  set c := (((k : ℝ) - 1) / k) ^ (k - 3)
  have hlow (σ : V → Bool) : c * (1 / ((k : ℝ) - 1)) ^ hammingDist σ σs / (3 * n + 1) ≤
      succeedProb φ (walk φ (3 * n) σ) :=
    have hd : hammingDist σ σs ≤ n := hammingDist_le_card_fintype
    (by gcongr : c * (1 / ((k : ℝ) - 1)) ^ hammingDist σ σs / (3 * (n : ℝ) + 1) ≤
        c * (1 / ((k : ℝ) - 1)) ^ hammingDist σ σs / (3 * (hammingDist σ σs : ℝ) + 1)).trans <|
      (inv_le_hit hk _).trans <|
        (hit_monotone (by omega) _ (by omega)).trans (hit_le_succeedProb (by omega) hs hlen _ σ)
  rw [trial, succeedProb, Cslib.Probability.PMF.toOuterMeasure_bind_toReal]
  simp only [Cslib.Probability.PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Fintype.card_fun,
    Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  refine le_of_eq_of_le ?_
    (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hlow σ) (by positivity))
  rw [← mul_sum, ← sum_div, ← mul_sum, sum_pow_hammingDist,
    show 1 + 1 / ((k : ℝ) - 1) = k / ((k : ℝ) - 1) by
      rw [one_add_div (by linarith), sub_add_cancel],
    div_pow, div_pow, mul_pow]
  dsimp only [n]
  field_simp

/-- **Schöning's theorem for 3-SAT, one trial.** For a satisfiable CNF formula on `n` variables
whose clauses have at most three literals, one trial of Schöning's algorithm finds a satisfying
assignment with probability at least `(3 / 4) ^ n / (3 n + 1)`. -/
theorem trial_success {φ : CNF V} (hφ : φ.Satisfiable) (h3 : ∀ c ∈ φ, c.length ≤ 3) :
    (3 / 4 : ℝ) ^ Fintype.card V / (3 * Fintype.card V + 1) ≤ succeedProb φ (trial φ) :=
  (trial_success_of_length_le le_rfl hφ h3).trans' (by norm_num)

end Cslib.Complexity.Schoening
