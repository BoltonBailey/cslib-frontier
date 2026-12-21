/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Simplex.KleeMinty
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# The Avis–Chvátal exponential lower bound for Bland's rule

This module proves the exponential pivot lower bound of
[Avis and Chvátal][AvisChvatal1978] for Bland's smallest-index pivoting rule
(`Cslib.Algorithms.Lean.Simplex.Dictionary.run`): on the `n`-dimensional perturbed cube with
ratio parameter `0 < α` and right-hand-side base `β > 2 * α` (`n ≥ 1`, over any linearly ordered
field `K`), started from its slack dictionary, Bland's rule takes **exactly**
`2 * Nat.fib (n + 1) - 1` pivots before stopping at the optimal dictionary.

## The programs

For parameters `α, β : K`, the `n`-dimensional perturbed-cube program (`avisChvatalMatrix α n`,
`avisChvatalRhs β n`, `avisChvatalObj α n`) and its closed-form vertex dictionary family
(`AvisChvatal.dict α β n N`) live in `CslibFrontier.Algorithms.Lean.Simplex.KleeMinty` (which
specializes them to `α = 10`, `β = 100` for Dantzig's rule). Two important cases are:
* `α = ε` (`0 < ε < 1 / 2`) and `β = 1` (all-ones right-hand side `fun _ => 1`, the original
  [AvisChvatal1978] unit-RHS formulation, whose optimum for `n + 1` variables is `1`);
* `α = 10` and `β = 100`, which is definitionally the Klee–Minty program.

## Proof outline

Building on the general toggle pivot theorem (`AvisChvatal.pivot_dict_toggle`) and ratio test
(`AvisChvatal.blandLeaving_dict`) from `KleeMinty.lean`:

1. **Bland trajectory (`AvisChvatal.nextBit`):**
   Since original variables `x_p = castAdd n p` precede slack variables `w_k = natAdd n k` in
   `Fin (n + n)`, Bland's rule either enters the smallest `p < n` whose bits `p` and `p + 1` are
   both `0` (complementing `0..p` via `toggle N p`), or—when no such `p` exists—enters the slack
   of the lowest zero bit `j`, moving to `toggle N j = N + 1`.
2. **Fibonacci recurrence:**
   Mutual induction on `m ≥ 1` tracks `(nextBit m false)^[k] 0` (`2 * Nat.fib (m + 1) - 1` steps)
   and `(nextBit m true)^[k] 0` (`2 * Nat.fib (m + 2) - 3` steps), giving both the exact pivot
   count `2 * Nat.fib (n + 1) - 1` and the bounds `2 ^ (n / 2) ≤ 2 * Nat.fib (n + 1) - 1` and
   `Real.goldenRatio ^ n ≤ 2 * Nat.fib (n + 1) - 1` (`n ≥ 2`).

## Main definitions

* `Cslib.Algorithms.Lean.Simplex.AvisChvatal.nextBit`: next vertex reached by Bland's rule inside
  `Fin m` when bit `m` has fixed value `high`.

## Main results

* `Cslib.Algorithms.Lean.Simplex.blandRun_avisChvatalGen`,
  `Cslib.Algorithms.Lean.Simplex.blandRun_avisChvatal`,
  `Cslib.Algorithms.Lean.Simplex.blandRun_kleeMinty`: exact vertex trajectory and
  `2 * Nat.fib (n + 1) - 1` pivot count for Bland's rule.
* `Cslib.Algorithms.Lean.Simplex.exists_run_avisChvatal_eq_outOfFuel_iff`,
  `Cslib.Algorithms.Lean.Simplex.exists_run_kleeMinty_eq_outOfFuel_iff`: exact `outOfFuel` iff
  `f < 2 * Nat.fib (n + 1) - 1`.
* `Cslib.Algorithms.Lean.Simplex.isGreatest_avisChvatalGen`,
  `Cslib.Algorithms.Lean.Simplex.isGreatest_avisChvatal`: optimum `β ^ n` (and `1` for `β = 1`).
* `Cslib.Algorithms.Lean.Simplex.AvisChvatal.objConst_dict_lt_of_run`,
  `Cslib.Algorithms.Lean.Simplex.AvisChvatal.pairwise_distinct_bases_run`: strictly increasing
  objective values and pairwise distinct bases along the run.
* `Cslib.Algorithms.Lean.Simplex.two_pow_half_le_two_mul_fib_sub_one`,
  `Cslib.Algorithms.Lean.Simplex.goldenRatio_pow_le_two_mul_fib_sub_one`: exponential
  `2^{Ω(n)}` / `φ^n` lower bounds on `2 * Nat.fib (n + 1) - 1`.

## References

* [D. Avis and V. Chvátal, *Notes on Bland's Pivoting Rule*][AvisChvatal1978]
* [R. G. Bland, *New finite pivoting rules for the simplex method*][Bland1977]
* [V. Chvátal, *Linear Programming*][Chvatal1983]
* [V. Klee and G. J. Minty, *How good is the simplex algorithm?*][KleeMinty1972]
-/

public section

namespace Cslib.Algorithms.Lean.Simplex

open Matrix

namespace AvisChvatal

open KleeMinty (flipped pair isX var Basic pair_castAdd pair_natAdd isX_castAdd pair_var
  not_basic_var_not)

section BitCombinatorics

private theorem testBit_two_pow_add_of_lt {M m l : ℕ} (hM : M < 2 ^ m) :
    (2 ^ m + M).testBit l = if l < m then M.testBit l else decide (l = m) := by
  rw [← mul_one (2 ^ m), Nat.testBit_two_pow_mul_add _ hM]
  split_ifs with hl
  · rfl
  · cases h : l - m with
    | zero => simp [show l = m by omega]
    | succ k => simp [Nat.testBit_succ, show l ≠ m by omega]

private theorem toggle_two_pow_add {M m j : ℕ} (hM : M < 2 ^ m) (hj : j < m) :
    toggle (2 ^ m + M) j = 2 ^ m + toggle M j :=
  Nat.eq_of_testBit_eq fun l => by
    rw [testBit_toggle, testBit_two_pow_add_of_lt hM,
      testBit_two_pow_add_of_lt (toggle_lt_two_pow hM hj), testBit_toggle]
    split_ifs <;> first | rfl | omega

/-- Alternating-bit integer sequence `0, 1, 2, 5, 10, 21, 42, …` reached during Case A toggles. -/
private def altSeq : ℕ → ℕ
  | 0 => 0
  | k + 1 => toggle (altSeq k) k

private theorem testBit_altSeq (k l : ℕ) :
    (altSeq k).testBit l = if l < k then decide (l % 2 ≠ k % 2) else false := by
  induction k generalizing l with
  | zero => simp [altSeq]
  | succ k ih =>
    rw [altSeq, testBit_toggle, ih]
    rcases lt_trichotomy l k with hlk | rfl | hkl
    · simp only [show l ≤ k by omega, ↓reduceIte, hlk, show l < k + 1 by omega]
      cases h : decide (l % 2 ≠ k % 2) <;> simp at h ⊢ <;> omega
    · simp [Nat.add_mod]
      omega
    · simp [show ¬l ≤ k by omega, show ¬l < k by omega, show ¬l < k + 1 by omega]

private theorem altSeq_lt_two_pow (k : ℕ) : altSeq k < 2 ^ k := by
  induction k with
  | zero => simp [altSeq]
  | succ k ih =>
    exact toggle_lt_two_pow (ih.trans (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)))
      (Nat.lt_succ_self k)

private theorem altSeq_add_one_eq_two_pow_add {m : ℕ} (hm : 1 ≤ m) :
    altSeq (m + 1) = 2 ^ m + altSeq (m - 1) :=
  Nat.eq_of_testBit_eq fun l => by
    rw [testBit_altSeq, testBit_two_pow_add_of_lt
      ((altSeq_lt_two_pow (m - 1)).trans_le (Nat.pow_le_pow_right (by omega) (by omega))),
      testBit_altSeq]
    rcases lt_trichotomy l (m - 1) with h1 | rfl | h1
    · simp [h1, show l < m by omega, show l < m + 1 by omega]
      omega
    · simp [show m - 1 < m by omega, show m - 1 < m + 1 by omega]
      omega
    · by_cases hlm : l = m
      · subst hlm
        simp [Nat.add_mod]
        omega
      · simp [show ¬l < m by omega, hlm, show ¬l < m + 1 by omega]

private theorem altSeq_lt_succ (k : ℕ) : altSeq k < altSeq (k + 1) := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp [altSeq, toggle]
  · rw [altSeq_add_one_eq_two_pow_add hk]
    have := altSeq_lt_two_pow k
    omega

/-- Next vertex reached by Bland's rule inside `Fin m` when bit `m` has fixed value `high`. -/
noncomputable def nextBit (m : ℕ) (high : Bool) (M : ℕ) : ℕ :=
  open Classical in
  if h : ∃ p, p < m ∧ M.testBit p = false ∧
      (if p + 1 = m then high else M.testBit (p + 1)) = false then
    toggle M (Nat.find h)
  else M + 1

private theorem nextBit_eq_succ_of_not_exists {m : ℕ} {high : Bool} {M : ℕ}
    (h : ¬∃ p < m, M.testBit p = false ∧
      (if p + 1 = m then high else M.testBit (p + 1)) = false) :
    nextBit m high M = M + 1 :=
  dite_eq_right_of_eq_false (eq_false h)

private theorem nextBit_altSeq {m k : ℕ} (hk : k < m) :
    nextBit m false (altSeq k) = altSeq (k + 1) := by
  have hk0 : (altSeq k).testBit k = false := by simp [testBit_altSeq]
  have hk1 : (if k + 1 = m then false else (altSeq k).testBit (k + 1)) = false := by
    split_ifs <;> simp [testBit_altSeq]
  unfold nextBit
  split_ifs with ex
  · rw [altSeq]
    refine congrArg (toggle (altSeq k))
      ((Nat.find_eq_iff ex).2 ⟨⟨hk, hk0, hk1⟩, fun l hl ⟨_, h0, h1⟩ => ?_⟩)
    simp only [testBit_altSeq, hl, ↓reduceIte, decide_eq_false_iff_not, not_not] at h0
    simp only [testBit_altSeq, show l + 1 ≠ m by omega, show l + 1 < k by omega,
      ↓reduceIte, decide_eq_false_iff_not, not_not] at h1
    omega
  · exact absurd ⟨k, hk, hk0, hk1⟩ ex

private theorem nextBit_congr_add {m₁ m₂ : ℕ} {h₁ h₂ : Bool} {M₁ M₂ c : ℕ}
    (hpred : ∀ p, (p < m₁ ∧ M₁.testBit p = false ∧
        (if p + 1 = m₁ then h₁ else M₁.testBit (p + 1)) = false) ↔
      (p < m₂ ∧ M₂.testBit p = false ∧
        (if p + 1 = m₂ then h₂ else M₂.testBit (p + 1)) = false))
    (htog : ∀ p < m₂, M₂.testBit p = false →
      (if p + 1 = m₂ then h₂ else M₂.testBit (p + 1)) = false →
      toggle M₁ p = c + toggle M₂ p)
    (hsucc : M₁ + 1 = c + (M₂ + 1)) :
    nextBit m₁ h₁ M₁ = c + nextBit m₂ h₂ M₂ := by
  classical
  unfold nextBit
  split_ifs with ex1 ex2 ex2
  · rw [le_antisymm (Nat.find_min' ex1 ((hpred _).2 (Nat.find_spec ex2)))
      (Nat.find_min' ex2 ((hpred _).1 (Nat.find_spec ex1)))]
    exact htog _ (Nat.find_spec ex2).1 (Nat.find_spec ex2).2.1 (Nat.find_spec ex2).2.2
  · exact absurd (let ⟨p, hp⟩ := ex1; ⟨p, (hpred p).1 hp⟩) ex2
  · exact absurd (let ⟨p, hp⟩ := ex2; ⟨p, (hpred p).2 hp⟩) ex1
  · exact hsucc

private theorem nextBit_succ_add_two_pow (b : Bool) {m M : ℕ} (hM : M < 2 ^ m - 1) :
    nextBit (m + 1) b (2 ^ m + M) = 2 ^ m + nextBit m true M := by
  have hMlt : M < 2 ^ m := hM.trans_le (Nat.sub_le _ _)
  refine nextBit_congr_add (fun p => ?_) (fun p hp _ _ => toggle_two_pow_add hMlt hp) (by omega)
  rcases lt_trichotomy p m with hpm | rfl | hmp
  · rw [ite_eq_right (by omega), testBit_two_pow_add_of_lt hMlt, ite_eq_left hpm,
      testBit_two_pow_add_of_lt hMlt]
    by_cases h1 : p + 1 < m <;>
      simp [h1, hpm, show p < m + 1 by omega, show p + 1 = m ↔ ¬p + 1 < m by omega]
  · simp [testBit_two_pow_add_of_lt hMlt]
  · constructor <;> rintro ⟨h, _⟩ <;> omega

private theorem nextBit_succ_true_of_lt {m M : ℕ} (hM : M < 2 ^ m - 1) :
    nextBit (m + 1) true M = nextBit m false M := by
  have hMlt : M < 2 ^ m := hM.trans_le (Nat.sub_le _ _)
  rw [← zero_add (nextBit m false M)]
  refine nextBit_congr_add (fun p => ?_) (fun _ _ _ _ => (zero_add _).symm) (zero_add _).symm
  rcases lt_trichotomy p m with hpm | rfl | hmp
  · rw [ite_eq_right (by omega)]
    by_cases h1 : p + 1 = m <;> simp [h1, hpm, show p < m + 1 by omega, Nat.testBit_lt_two_pow hMlt]
  · simp [Nat.testBit_lt_two_pow hMlt]
  · constructor <;> rintro ⟨h, _⟩ <;> omega

private theorem nextBit_succ_true_top (m : ℕ) :
    nextBit (m + 1) true (2 ^ m - 1) = 2 ^ m := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [nextBit_eq_succ_of_not_exists]
  · omega
  · rintro ⟨p, hp, h0, h1'⟩
    rw [Nat.testBit_two_pow_sub_one] at h0
    by_cases hpm : p < m
    · simp [hpm] at h0
    · obtain rfl : p = m := by omega
      simp at h1'

/-- Mutual induction invariant for `(nextBit m false)^[k] 0` and `(nextBit m true)^[k] 0`. -/
private structure NextBitInv (m : ℕ) : Prop where
  fEnd : (nextBit m false)^[2 * Nat.fib (m + 1) - 1] 0 = 2 ^ m - 1
  fAlt : ∀ k ≤ m, (nextBit m false)^[k] 0 = altSeq k
  fInc : ∀ k < 2 * Nat.fib (m + 1) - 1, (nextBit m false)^[k] 0 < (nextBit m false)^[k + 1] 0
  tEnd : (nextBit m true)^[2 * Nat.fib (m + 2) - 3] 0 = 2 ^ m - 1
  tAlt : ∀ k ≤ m - 1, (nextBit m true)^[k] 0 = altSeq k
  tInc : ∀ k < 2 * Nat.fib (m + 2) - 3, (nextBit m true)^[k] 0 < (nextBit m true)^[k + 1] 0

private theorem nextBit_iterate_lt {m : ℕ} {high : Bool} {L : ℕ}
    (hinc : ∀ k < L, (nextBit m high)^[k] 0 < (nextBit m high)^[k + 1] 0)
    {a b : ℕ} (hab : a < b) (hb : b ≤ L) :
    (nextBit m high)^[a] 0 < (nextBit m high)^[b] 0 := by
  induction b, hab using Nat.le_induction with
  | base => exact hinc a (by omega)
  | succ b _ ih => exact (ih (by omega)).trans (hinc b (by omega))

private theorem NextBitInv.fLt {m : ℕ} (h : NextBitInv m) {k : ℕ}
    (hk : k < 2 * Nat.fib (m + 1) - 1) : (nextBit m false)^[k] 0 < 2 ^ m - 1 :=
  h.fEnd ▸ nextBit_iterate_lt h.fInc hk le_rfl

private theorem NextBitInv.tLt {m : ℕ} (h : NextBitInv m) {k : ℕ}
    (hk : k < 2 * Nat.fib (m + 2) - 3) : (nextBit m true)^[k] 0 < 2 ^ m - 1 :=
  h.tEnd ▸ nextBit_iterate_lt h.tInc hk le_rfl

private theorem le_two_mul_fib_sub_one {m : ℕ} (hm : 1 ≤ m) :
    m ≤ 2 * Nat.fib (m + 1) - 1 := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | @succ r hr ihr =>
    have := Nat.fib_pos.mpr (show 0 < r by omega)
    have := Nat.fib_pos.mpr (show 0 < r + 1 by omega)
    have := Nat.fib_add_two (n := r)
    rw [show r + 1 + 1 = r + 2 by omega]
    omega

private theorem nextBitInv_one : NextBitInv 1 := by
  have h01 : nextBit 1 false 0 = 1 := by
    simpa [altSeq, toggle] using nextBit_altSeq (m := 1) (k := 0) Nat.one_pos
  have h11 : nextBit 1 true 0 = 1 :=
    nextBit_eq_succ_of_not_exists fun ⟨p, hp, _, h1⟩ => by
      obtain rfl : p = 0 := by omega
      simp at h1
  refine ⟨by simpa using h01,
    fun k hk => by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl <;> simp [altSeq, toggle, h01],
    fun k hk => by simp [Nat.lt_one_iff.1 (show k < 1 from hk), h01],
    by change nextBit 1 true 0 = 1; exact h11,
    fun k hk => by simp [Nat.le_zero.1 hk, altSeq],
    fun k hk => by simp [Nat.lt_one_iff.1 (show k < 1 from hk), h11]⟩

private theorem two_pow_succ_sub_one_eq (m : ℕ) : 2 ^ (m + 1) - 1 = 2 ^ m + (2 ^ m - 1) := by
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [pow_succ']
  omega

private theorem iterate_nextBit_add_two_pow (b : Bool) {m a₀ a d : ℕ}
    (hstart : (nextBit (m + 1) b)^[a₀] 0 = 2 ^ m + (nextBit m true)^[a] 0)
    (hLt : ∀ k < d, (nextBit m true)^[a + k] 0 < 2 ^ m - 1) :
    (nextBit (m + 1) b)^[a₀ + d] 0 = 2 ^ m + (nextBit m true)^[a + d] 0 := by
  induction d with
  | zero => exact hstart
  | succ d ihd =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ihd fun k hk => hLt k (by omega),
      ← Nat.add_assoc, Function.iterate_succ_apply']
    exact nextBit_succ_add_two_pow b (hLt d (Nat.lt_succ_self d))

private theorem nextBit_false_succ_step {m : ℕ} (hm : 1 ≤ m) (ih : NextBitInv m) :
    (nextBit (m + 1) false)^[2 * Nat.fib (m + 2) - 1] 0 = 2 ^ (m + 1) - 1 ∧
    (∀ k ≤ m + 1, (nextBit (m + 1) false)^[k] 0 = altSeq k) ∧
    (∀ k < 2 * Nat.fib (m + 2) - 1,
      (nextBit (m + 1) false)^[k] 0 < (nextBit (m + 1) false)^[k + 1] 0) := by
  have := Nat.fib_pos.mpr (show 0 < m + 1 by omega)
  have := Nat.fib_pos.mpr (show 0 < m by omega)
  have := Nat.fib_add_two (n := m)
  have := le_two_mul_fib_sub_one hm
  have hf_alt (k : ℕ) (hk : k ≤ m + 1) : (nextBit (m + 1) false)^[k] 0 = altSeq k := by
    induction k with
    | zero => rfl
    | succ k ihk => rw [Function.iterate_succ_apply', ihk (by omega), nextBit_altSeq (by omega)]
  have hf_tail (d : ℕ) (hd : d ≤ (2 * Nat.fib (m + 2) - 3) - (m - 1)) :
      (nextBit (m + 1) false)^[(m + 1) + d] 0 = 2 ^ m + (nextBit m true)^[(m - 1) + d] 0 :=
    iterate_nextBit_add_two_pow false
      (by rw [hf_alt (m + 1) le_rfl, ih.tAlt (m - 1) le_rfl, altSeq_add_one_eq_two_pow_add hm])
      fun k hk => ih.tLt (by omega)
  refine ⟨?_, hf_alt, fun k hk => ?_⟩
  · rw [show 2 * Nat.fib (m + 2) - 1 = (m + 1) + ((2 * Nat.fib (m + 2) - 3) - (m - 1)) by omega,
      hf_tail _ le_rfl,
      show (m - 1) + ((2 * Nat.fib (m + 2) - 3) - (m - 1)) = 2 * Nat.fib (m + 2) - 3 by omega,
      ih.tEnd, two_pow_succ_sub_one_eq]
  · rcases lt_or_ge k (m + 1) with hk1 | hk1
    · rw [hf_alt k (by omega), hf_alt (k + 1) (by omega)]
      exact altSeq_lt_succ k
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
      rw [hf_tail d (by omega), show ((m + 1) + d) + 1 = (m + 1) + (d + 1) by omega,
        hf_tail (d + 1) (by omega), show (m - 1) + (d + 1) = ((m - 1) + d) + 1 by omega]
      exact Nat.add_lt_add_left (ih.tInc _ (by omega)) _

private theorem nextBit_true_succ_pre {m : ℕ} (ih : NextBitInv m) {k : ℕ}
    (hk : k ≤ 2 * Nat.fib (m + 1) - 1) :
    (nextBit (m + 1) true)^[k] 0 = (nextBit m false)^[k] 0 := by
  induction k with
  | zero => rfl
  | succ k ihk =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihk (by omega)]
    exact nextBit_succ_true_of_lt (ih.fLt (by omega))

private theorem nextBit_true_succ_step {m : ℕ} (hm : 1 ≤ m) (ih : NextBitInv m) :
    (nextBit (m + 1) true)^[2 * Nat.fib (m + 3) - 3] 0 = 2 ^ (m + 1) - 1 ∧
    (∀ k ≤ m, (nextBit (m + 1) true)^[k] 0 = altSeq k) ∧
    (∀ k < 2 * Nat.fib (m + 3) - 3,
      (nextBit (m + 1) true)^[k] 0 < (nextBit (m + 1) true)^[k + 1] 0) := by
  have := Nat.fib_pos.mpr (show 0 < m + 1 by omega)
  have := Nat.fib_pos.mpr (show 0 < m by omega)
  have := Nat.fib_add_two (n := m)
  have : Nat.fib (m + 3) = Nat.fib (m + 1) + Nat.fib (m + 2) := Nat.fib_add_two
  have ht_mid : (nextBit (m + 1) true)^[(2 * Nat.fib (m + 1) - 1) + 1] 0 = 2 ^ m := by
    rw [Function.iterate_succ_apply', nextBit_true_succ_pre ih le_rfl, ih.fEnd,
      nextBit_succ_true_top]
  have ht_tail (d : ℕ) (hd : d ≤ 2 * Nat.fib (m + 2) - 3) :
      (nextBit (m + 1) true)^[((2 * Nat.fib (m + 1) - 1) + 1) + d] 0 =
        2 ^ m + (nextBit m true)^[d] 0 := by
    simpa only [Nat.zero_add] using
      iterate_nextBit_add_two_pow true (a := 0) (by rw [ht_mid]; rfl) fun k hk => ih.tLt (by omega)
  refine ⟨by rw [show 2 * Nat.fib (m + 3) - 3 = (2 * Nat.fib (m + 1) - 1) + 1 +
        (2 * Nat.fib (m + 2) - 3) by omega, ht_tail _ le_rfl, ih.tEnd, two_pow_succ_sub_one_eq],
    fun k hk =>
      (nextBit_true_succ_pre ih (hk.trans (le_two_mul_fib_sub_one hm))).trans (ih.fAlt k hk),
    fun k hk => ?_⟩
  rcases lt_trichotomy k (2 * Nat.fib (m + 1) - 1) with hk1 | rfl | hk1
  · rw [nextBit_true_succ_pre ih hk1.le, nextBit_true_succ_pre ih hk1]
    exact ih.fInc k hk1
  · have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [nextBit_true_succ_pre ih le_rfl, ih.fEnd, ht_mid]
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show (2 * Nat.fib (m + 1) - 1) + 1 ≤ k by omega)
    rw [show (((2 * Nat.fib (m + 1) - 1) + 1) + d) + 1 =
        ((2 * Nat.fib (m + 1) - 1) + 1) + (d + 1) by omega,
      ht_tail d (by omega), ht_tail (d + 1) (by omega)]
    exact Nat.add_lt_add_left (ih.tInc d (by omega)) _

private theorem iterate_nextBit_spec (m : ℕ) (hm : 1 ≤ m) : NextBitInv m := by
  induction m, hm using Nat.le_induction with
  | base => exact nextBitInv_one
  | @succ m hm ih =>
    obtain ⟨hfEnd, hfAlt, hfInc⟩ := nextBit_false_succ_step hm ih
    obtain ⟨htEnd, htAlt, htInc⟩ := nextBit_true_succ_step hm ih
    exact ⟨hfEnd, hfAlt, hfInc, htEnd, htAlt, htInc⟩

end BitCombinatorics

/-! ### Bland's rule on `dict α β n N` -/

section Ordered

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {α β : K} {n : ℕ}

/-- At the top vertex `2 ^ n - 1`, no reduced cost is positive, so Bland's rule stops at
`.optimal`. -/
theorem blandStep_dict_top (hα : 0 < α) (n : ℕ) :
    (dict α β n (2 ^ n - 1) : Dictionary (Fin (n + n)) K).blandStep = .optimal := by
  rw [Dictionary.blandStep_eq_optimal_iff, Dictionary.blandEntering_eq_none_iff]
  intro u hu
  rw [mem_dict_basis α β (2 ^ n - 1)] at hu
  rw [dict_objCoeff α β (2 ^ n - 1) hu, ← not_lt,
    cost_pos_iff (K := K) hα (Nat.sub_lt Nat.one_le_two_pow Nat.one_pos)]
  simp [Nat.testBit_two_pow_sub_one, (pair u).isLt]

private theorem nextBit_false_spec {n N : ℕ} (hN : N < 2 ^ n - 1) :
    ∃ p : Fin n, N.testBit p = false ∧ nextBit n false N = toggle N p ∧
      (∀ k : Fin n, N.testBit k = false → N.testBit ((k : ℕ) + 1) = false →
        (var p (!flipped N p) : ℕ) ≤ k) ∧
      (∀ k : Fin n, N.testBit k = false → (var p (!flipped N p) : ℕ) ≤ n + k) := by
  classical
  have hbit1 (q : ℕ) : (if q + 1 = n then false else N.testBit (q + 1)) = N.testBit (q + 1) := by
    split_ifs with h
    · exact (h ▸ Nat.testBit_lt_two_pow (hN.trans_le (Nat.sub_le _ _))).symm
    · rfl
  by_cases ex : ∃ p < n, N.testBit p = false ∧
      (if p + 1 = n then false else N.testBit (p + 1)) = false
  · let p : Fin n := ⟨Nat.find ex, (Nat.find_spec ex).1⟩
    have hp0 : N.testBit p = false := (Nat.find_spec ex).2.1
    have hfl : flipped N p = false := by
      simp [flipped, hp0, (hbit1 p).symm.trans (Nat.find_spec ex).2.2]
    refine ⟨p, hp0, dite_eq_left_of_eq_true (eq_true ex), fun k hk0 hk1 => ?_,
      fun k _ => by simp [var, hfl]; omega⟩
    simp only [var, hfl, Bool.not_false, ↓reduceIte, Fin.val_castAdd]
    exact Nat.find_min' ex ⟨k.isLt, hk0, (hbit1 k).trans hk1⟩
  · obtain ⟨j0, hj0, hj_bit, hlow⟩ := Nat.exists_lowest_zero hN
    let j : Fin n := ⟨j0, hj0⟩
    have hfl : flipped N j = true := by
      simp [flipped, j, hj_bit,
        Bool.eq_true_of_not_eq_false fun hf => ex ⟨j0, hj0, hj_bit, (hbit1 j0).trans hf⟩]
    refine ⟨j, hj_bit, by rw [nextBit_eq_succ_of_not_exists ex, toggle_of_lowest_zero hj_bit hlow],
      fun k hk0 hk1 => (ex ⟨k, k.isLt, hk0, (hbit1 k).trans hk1⟩).elim, fun k hk0 => ?_⟩
    have hle : (j : ℕ) ≤ k := not_lt.1 fun hlt => Bool.false_ne_true (hk0.symm.trans (hlow k hlt))
    simp only [var, hfl, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Fin.val_natAdd]
    omega

private theorem blandEntering_dict {N : ℕ} (hα : 0 < α) (hN2 : N < 2 ^ n) (j : Fin n)
    (hj : N.testBit j = false)
    (hleft : ∀ k : Fin n, N.testBit k = false → N.testBit ((k : ℕ) + 1) = false →
      (var j (!flipped N j) : ℕ) ≤ k)
    (hright : ∀ k : Fin n, N.testBit k = false → (var j (!flipped N j) : ℕ) ≤ n + k) :
    (dict α β n N : Dictionary (Fin (n + n)) K).blandEntering =
      some (var j (!flipped N j)) := by
  have hsb := not_basic_var_not (n := n) N j
  rw [Dictionary.blandEntering_eq_some_iff, mem_dict_basis α β N]
  refine ⟨hsb, by rw [dict_objCoeff α β N hsb, pair_var, cost_pos_iff (K := K) hα hN2]; exact hj,
    fun u hu hpos => ?_⟩
  rw [mem_dict_basis α β N] at hu
  rw [dict_objCoeff α β N hu, cost_pos_iff (K := K) hα hN2] at hpos
  rw [Fin.le_iff_val_le_val]
  induction u using Fin.addCases with
  | left k =>
    have hflk : flipped N k = false := Bool.eq_false_of_not_eq_true fun ht =>
      hu (by simp [Basic, isX_castAdd, pair_castAdd, ht])
    have hk0 : N.testBit k = false := by simpa [pair_castAdd] using hpos
    simpa only [Fin.val_castAdd] using hleft k hk0 (by simpa [flipped, hk0] using hflk)
  | right k =>
    rw [pair_natAdd] at hpos
    simpa only [Fin.val_natAdd] using hright k hpos

/-- At `N < 2 ^ n - 1`, Bland's entering variable is `var p (!flipped N p)` where `p` is either
the smallest `p < n` with bits `p, p + 1` both `0` (entering `x_p`), or else the lowest zero bit
`j` (entering `w_j`), yielding `nextBit n false N` after pivoting. -/
theorem blandStep_dict (hα : 0 < α) (hβ : 2 * α < β) {N : ℕ} (hN : N < 2 ^ n - 1) :
    ∃ r s, (dict α β n N : Dictionary (Fin (n + n)) K).blandStep = .pivot r s ∧
      (dict α β n N : Dictionary (Fin (n + n)) K).pivot r s = dict α β n (nextBit n false N) := by
  obtain ⟨p, hp0, hnext, hleft, hright⟩ := nextBit_false_spec hN
  refine ⟨var p (flipped N p), var p (!flipped N p),
    (Dictionary.blandStep_eq_pivot_iff ..).2
      ⟨blandEntering_dict hα (hN.trans_le (Nat.sub_le _ _)) p hp0 hleft hright,
        blandLeaving_dict hα hβ hp0⟩,
    hnext ▸ pivot_dict_toggle hp0⟩

/-- Running Bland's rule from vertex `k ≤ 2 * Nat.fib (n + 1) - 1` (`1 ≤ n`) with fuel `f`. -/
theorem blandRun_dict (hα : 0 < α) (hβ : 2 * α < β) {n : ℕ} (hn : 1 ≤ n)
    {k f : ℕ} (hk : k ≤ 2 * Nat.fib (n + 1) - 1) :
    (dict α β n ((nextBit n false)^[k] 0) : Dictionary (Fin (n + n)) K).run f =
      if k + f < 2 * Nat.fib (n + 1) - 1 then
        .outOfFuel (dict α β n ((nextBit n false)^[k + f] 0))
      else .optimal (dict α β n (2 ^ n - 1)) := by
  have hspec := iterate_nextBit_spec n hn
  induction f generalizing k with
  | zero =>
    rcases lt_or_eq_of_le hk with hlt | rfl
    · obtain ⟨_, _, hstep, _⟩ := blandStep_dict (α := α) (β := β) hα hβ (hspec.fLt hlt)
      simp [Dictionary.run, Dictionary.runWith, hlt, hstep]
    · simp [Dictionary.run, Dictionary.runWith, hspec.fEnd, blandStep_dict_top hα n]
  | succ f ih =>
    rcases lt_or_eq_of_le hk with hlt | rfl
    · obtain ⟨_, _, hstep, hpiv⟩ := blandStep_dict (α := α) (β := β) hα hβ (hspec.fLt hlt)
      simp only [Dictionary.run, Dictionary.runWith, hstep, hpiv,
        ← Function.iterate_succ_apply' (nextBit n false) k 0]
      simpa only [Dictionary.run, Nat.add_right_comm, Nat.add_assoc] using
        ih (k := k + 1) (by omega)
    · simp [Dictionary.run, Dictionary.runWith, hspec.fEnd, blandStep_dict_top hα n]

/-- Objective strictly increases along every Bland pivot of `dict α β n`. -/
theorem objConst_dict_lt_nextBit (hα : 0 < α) (hβ : 2 * α < β) {N : ℕ}
    (hN : N < 2 ^ n - 1) :
    (dict α β n N : Dictionary (Fin (n + n)) K).objConst <
      (dict α β n (nextBit n false N)).objConst := by
  obtain ⟨p, hp0, hnext, -, -⟩ := nextBit_false_spec hN
  rw [hnext, dict_objConst, dict_objConst, zVal_toggle_top hp0 p.isLt]
  exact lt_add_of_pos_right _ (mul_pos
    ((cost_pos_iff (K := K) (α := α) hα (hN.trans_le (Nat.sub_le _ _)) p).2 hp0)
    (rowConst_pos (K := K) hα hβ N p))

/-- Objective strictly increases between any two stages `k < l` along the Bland run. -/
theorem objConst_dict_lt_of_run (hα : 0 < α) (hβ : 2 * α < β) {n : ℕ} (hn : 1 ≤ n)
    {k l : ℕ} (hkl : k < l) (hl : l ≤ 2 * Nat.fib (n + 1) - 1) :
    (dict α β n ((nextBit n false)^[k] 0) : Dictionary (Fin (n + n)) K).objConst <
      (dict α β n ((nextBit n false)^[l] 0)).objConst := by
  have hspec := iterate_nextBit_spec n hn
  induction l, hkl using Nat.le_induction with
  | base =>
    exact Function.iterate_succ_apply' .. ▸ objConst_dict_lt_nextBit hα hβ (hspec.fLt (by omega))
  | succ l _ ih =>
    exact (ih (by omega)).trans <|
      Function.iterate_succ_apply' .. ▸ objConst_dict_lt_nextBit hα hβ (hspec.fLt (by omega))

end Ordered

section BasisInjectivity

variable {K : Type*} [Field K] {α β : K}

/-- Visited vertices along the Bland run are strictly increasing, so their bases are pairwise
distinct. -/
theorem pairwise_distinct_bases_run {n k l : ℕ} (hn : 1 ≤ n)
    (hk : k < l) (hl : l ≤ 2 * Nat.fib (n + 1) - 1) :
    (dict α β n ((nextBit n false)^[k] 0) : Dictionary (Fin (n + n)) K).basis ≠
      (dict α β n ((nextBit n false)^[l] 0) : Dictionary (Fin (n + n)) K).basis := by
  have hspec := iterate_nextBit_spec n hn
  have hlt_pow {a : ℕ} (ha : a ≤ 2 * Nat.fib (n + 1) - 1) : (nextBit n false)^[a] 0 < 2 ^ n :=
    ha.lt_or_eq.elim (fun h => (hspec.fLt h).trans_le (Nat.sub_le _ _))
      (fun h => h ▸ hspec.fEnd ▸ Nat.sub_lt Nat.one_le_two_pow Nat.one_pos)
  exact fun heq => (nextBit_iterate_lt hspec.fInc hk hl).ne
    (eq_of_dict_basis_eq (hlt_pow (hk.le.trans hl)) (hlt_pow hl) heq)

end BasisInjectivity

end AvisChvatal

open AvisChvatal

section MainTheorems

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Generalized Avis–Chvátal theorem**: for any `0 < α` and `2 * α < β` (`1 ≤ n`), Bland's
rule started from the slack dictionary of `(avisChvatalMatrix α n, avisChvatalRhs β n,
avisChvatalObj α n)` reaches `dict α β n ((nextBit n false)^[f] 0)` after `f < 2 * Nat.fib (n + 1)
- 1` pivots and stops at `.optimal (dict α β n (2 ^ n - 1))` once `f ≥ 2 * Nat.fib (n + 1) - 1`. -/
theorem blandRun_avisChvatalGen {α β : K} (hα : 0 < α) (hβ : 2 * α < β)
    {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (slackDictionary (avisChvatalMatrix α n) (avisChvatalRhs β n)
        (avisChvatalObj α n) : Dictionary (Fin (n + n)) K).run f =
      if f < 2 * Nat.fib (n + 1) - 1 then
        .outOfFuel (dict α β n ((nextBit n false)^[f] 0))
      else .optimal (dict α β n (2 ^ n - 1)) := by
  rw [slackDictionary_avisChvatal]
  conv_lhs => rw [← Function.iterate_zero_apply (nextBit n false) 0]
  rw [blandRun_dict hα hβ hn (Nat.zero_le _), zero_add]

/-- **Avis–Chvátal (1978)** ([AvisChvatal1978]): on the `n`-dimensional unit-RHS perturbed cube
(`β = 1`, `0 < ε < 1 / 2`, `1 ≤ n`), Bland's smallest-index pivoting rule makes **exactly**
`2 * Nat.fib (n + 1) - 1` pivots before stopping at `.optimal`. -/
theorem blandRun_avisChvatal {ε : K} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (slackDictionary (avisChvatalMatrix ε n) (avisChvatalRhs (1 : K) n)
        (avisChvatalObj ε n) : Dictionary (Fin (n + n)) K).run f =
      if f < 2 * Nat.fib (n + 1) - 1 then
        .outOfFuel (dict ε (1 : K) n ((nextBit n false)^[f] 0))
      else .optimal (dict ε (1 : K) n (2 ^ n - 1)) :=
  blandRun_avisChvatalGen hε0 (by linarith) hn f

/-- Fuel `f` runs out of fuel for Bland's rule on the unit-RHS Avis–Chvátal program (`1 ≤ n`) iff
`f < 2 * Nat.fib (n + 1) - 1`. -/
theorem exists_run_avisChvatal_eq_outOfFuel_iff {ε : K} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (∃ D, (slackDictionary (avisChvatalMatrix ε n) (avisChvatalRhs (1 : K) n)
        (avisChvatalObj ε n) : Dictionary (Fin (n + n)) K).run f = .outOfFuel D) ↔
      f < 2 * Nat.fib (n + 1) - 1 := by
  rw [blandRun_avisChvatal hε0 hε1 hn f]
  split_ifs <;> simp_all

/-- On the `n`-dimensional Klee–Minty program (`α = 10`, `β = 100`, `1 ≤ n`), Bland's rule
(`Dictionary.run`) takes **exactly** `2 * Nat.fib (n + 1) - 1` pivots before stopping at `.optimal`.
-/
theorem blandRun_kleeMinty {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n)
        (kleeMintyObj n) : Dictionary (Fin (n + n)) K).run f =
      if f < 2 * Nat.fib (n + 1) - 1 then
        .outOfFuel (dict (10 : K) (100 : K) n ((nextBit n false)^[f] 0))
      else .optimal (dict (10 : K) (100 : K) n (2 ^ n - 1)) :=
  blandRun_avisChvatalGen (α := (10 : K)) (β := (100 : K)) (by norm_num) (by norm_num) hn f

/-- Fuel `f` runs out of fuel for Bland's rule on the `n`-dimensional Klee–Minty program
(`1 ≤ n`) iff `f < 2 * Nat.fib (n + 1) - 1`. -/
theorem exists_run_kleeMinty_eq_outOfFuel_iff {n : ℕ} (hn : 1 ≤ n) (f : ℕ) :
    (∃ D, (slackDictionary (kleeMintyMatrix n) (kleeMintyRhs n)
        (kleeMintyObj n) : Dictionary (Fin (n + n)) K).run f = .outOfFuel D) ↔
      f < 2 * Nat.fib (n + 1) - 1 := by
  rw [blandRun_kleeMinty hn f]
  split_ifs <;> simp_all

/-- **Optimum of the generalized Avis–Chvátal program**: for `0 < α` and `2 * α < β`, the maximum
of the `(n + 1)`-dimensional program is `β ^ n`. -/
theorem isGreatest_avisChvatalGen {α β : K} (hα : 0 < α) (hβ : 2 * α < β) (n : ℕ) :
    IsGreatest ((avisChvatalObj α (n + 1) ⬝ᵥ ·) ''
      {x | 0 ≤ x ∧ avisChvatalMatrix α (n + 1) *ᵥ x ≤ avisChvatalRhs β (n + 1)}) (β ^ n) := by
  set S : Dictionary (Fin (n + 1 + (n + 1))) K :=
    slackDictionary (avisChvatalMatrix α (n + 1)) (avisChvatalRhs β (n + 1))
      (avisChvatalObj α (n + 1))
  have hS : S.Feasible := (feasible_slackDictionary_iff _ _ _).2 fun i =>
    pow_nonneg (by linarith : (0 : K) ≤ β) _
  have hrun :=
    blandRun_avisChvatalGen (K := K) hα hβ (Nat.le_add_left 1 n) (2 * Nat.fib (n + 2) - 1)
  rw [ite_eq_right (lt_irrefl _)] at hrun
  obtain ⟨h1, h2, -, h4⟩ := S.run_eq_optimal hS hrun
  rw [← image_value_slackDictionary, S.image_value_feasibleSet_eq h1, ← objConst_dict_top α β n]
  exact (dict α β (n + 1) (2 ^ (n + 1) - 1) : Dictionary _ K).isGreatest_value h2 h4

/-- **Optimum of the unit-RHS Avis–Chvátal program**: for `0 < ε < 1 / 2`, the maximum of the
`(n + 1)`-dimensional program with unit right-hand side `fun _ => 1` is `1`. -/
theorem isGreatest_avisChvatal {ε : K} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (n : ℕ) :
    IsGreatest ((avisChvatalObj ε (n + 1) ⬝ᵥ ·) ''
      {x | 0 ≤ x ∧ avisChvatalMatrix ε (n + 1) *ᵥ x ≤ fun _ => 1}) (1 : K) := by
  have hrhs : avisChvatalRhs (1 : K) (n + 1) = fun _ => 1 := funext fun _ => one_pow _
  simpa [hrhs] using isGreatest_avisChvatalGen (K := K) hε0 (by linarith : 2 * ε < 1) n

end MainTheorems

/-! ### Exponential `2^{Ω(n)}` and `φ^n` lower bounds on `2 * Nat.fib (n + 1) - 1` -/

section ExponentialBounds

/-- Explicit exponential lower bound on Bland's pivot count: `2 ^ (n / 2) ≤ 2 * Nat.fib (n + 1) - 1`
for every `n : ℕ` (in particular all `1 ≤ n`). -/
theorem two_pow_half_le_two_mul_fib_sub_one (n : ℕ) :
    2 ^ (n / 2) ≤ 2 * Nat.fib (n + 1) - 1 := by
  have hfib (m : ℕ) : 2 ^ (m / 2) ≤ Nat.fib (m + 1) := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      match m with
      | 0 | 1 => simp
      | m + 2 =>
        have := ih m (by omega)
        have := Nat.fib_le_fib_succ (n := m + 1)
        rw [show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ',
          show m + 2 + 1 = m + 1 + 2 by omega, Nat.fib_add_two]
        omega
  have := hfib n
  have := Nat.fib_pos.mpr (Nat.succ_pos n)
  omega

/-- Exact golden-ratio lower bound on Bland's pivot count ([AvisChvatal1978]): for every
`n ≥ 2`, `Real.goldenRatio ^ n ≤ (2 * Nat.fib (n + 1) - 1 : ℕ)`. -/
theorem goldenRatio_pow_le_two_mul_fib_sub_one {n : ℕ} (hn : 2 ≤ n) :
    Real.goldenRatio ^ n ≤ ((2 * Nat.fib (n + 1) - 1 : ℕ) : ℝ) := by
  have hconj_gt : -1 < Real.goldenConj := by
    rw [Real.goldenConj]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have hfib_le : Nat.fib n + 1 ≤ Nat.fib (n + 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (Nat.succ_pos m)
    rw [show m + 2 + 1 = m + 1 + 2 by omega, Nat.fib_add_two (n := m + 1),
      show m + 1 + 1 = m + 2 by omega]
    omega
  rw [Nat.cast_sub (Nat.mul_pos two_pos (Nat.fib_pos.mpr (Nat.succ_pos n))),
    ← Real.fib_succ_sub_goldenConj_mul_fib n]
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.fib n),
    (by exact_mod_cast hfib_le : (Nat.fib n : ℝ) + 1 ≤ Nat.fib (n + 1))]

end ExponentialBounds

end Cslib.Algorithms.Lean.Simplex
