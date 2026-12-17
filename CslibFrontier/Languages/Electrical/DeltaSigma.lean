/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.RingTheory.PowerSeries.Basic
import CslibFrontier.Foundations.Data.Int.Residue
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.IntervalCases

/-!
# Delta-sigma modulators for fractional-N synthesis

A fractional-N synthesizer divides its VCO by `N + y n` in reference cycle `n`, where `y` is the
integer output of a digital modulator driven by the fraction `F / M`. This module defines the
common modulators as exact integer state machines and proves the three properties that a
frequency plan relies on: the noise-transfer identity, the output range (hence the range of the
instantaneous divide ratio), and the period of the state for a constant input.

## The machines

A clocked machine is a map `f : α → σ → β × σ` from the input of a cycle and the current state to
the output of the cycle and the next state; `runState f x s n` is its state after `n` cycles of
the input sequence `x` from `s`, and `runOutput f x s n` its output in cycle `n`.

* `MASH.step M` is the MASH 1-1-…-1 modulator with modulus `M`; its order is the length of the
  state, a list of `MASH.Stage`s. In each cycle, stage `i` adds its input to its accumulator,
  keeps the residue modulo `M` and emits the carry; stage `1` adds the input `x n`, and stage
  `i + 1` adds the *updated* residue of stage `i` (the structure of Banerjee's Fig. 21.5,
  p. 178). The output is formed by the usual cascade of differentiators: with `y'` the output of
  stages `2, …, k`, the output is `c₁ + y' − y'(n − 1)`, and the register of stage `1` holds
  `y'(n − 1)`. Unrolled, `y = Σ_i (1 − z⁻¹)^(i−1) c_i`, which is #10441's and Banerjee's
  (Appendix B, p. 182) definition. `MASH.reset k` is the state of order `k` with every
  accumulator and register zero.
* `EFM1.step M` and `EFM2.step M` are the first- and second-order error-feedback modulators: the
  quantizer is `y = ⌊v / M⌋` with error `e = M y − v ∈ (−M, 0]`; `EFM1` has `v = x − e(n−1)` and
  `EFM2` has `v = x − 2 e(n−1) + e(n−2)`, the state holding the previous errors.

**Conventions.** The accumulators count up and start at their seeds, with no clock delays, as in
Banerjee's derivations (p. 171). The output range is then `[1 − 2^(k−1), 2^(k−1)]`; Banerjee's
Table 10.2 (p. 74) lists the mirror image `[−2^(k−1), 2^(k−1) − 1]`, which is the other sign
convention.

## Main results

* `MASH.noise_transfer`: from the reset state, for every input sequence `x`,
  `M · Y = X − (1 − z⁻¹)^k · E` as formal power series over `ℤ`, where `E` is the residue of the
  last accumulator after each cycle. Read coefficientwise, it is the identity of integer
  sequences `M y n = x n − ((1 − z⁻¹)^k e) n` with zero history; so the quantization error is
  `−e / M ∈ (−1, 0]`, shaped by exactly `(1 − z⁻¹)^k` (Banerjee's Eq. 10.4, p. 75, as an exact
  identity).
* `MASH.sum_output_sub` and `MASH.abs_sum_output_sub_le`: the accumulated deviation of the divide
  ratio, `Σ_{m ≤ n} (M y m − x m)`, is `−((1 − z⁻¹)^(k−1) e) n`, and for order `k + 2` its absolute
  value is at most `2^k (M − 1)`; that is, the divider phase error stays below `2^k` VCO cycles.
  `MASH.lastAcc_runState_reset_lt` gives `e < M`, the range of the quantization error.
* `MASH.output_mem_Icc`: for order `k + 1`, any inputs `x n ≤ M`, any accumulator seeds below `M`
  and cleared registers, every output lies in `[1 − 2^k, 2^k]`. The bound is attained (test file).
  `MASH.output_mem_Icc_of_le` drops the condition on the registers from cycle `k + 1` on: by
  `MASH.runOutput_eq_of_map_acc`, from that cycle on the output of the order-`(k + 1)` machine
  depends only on its accumulators.
* `MASH.minimalPeriod_reset`: for every order `k ≥ 1`, a constant input `F` and `0 < M`, the
  minimal period of the reset state under the next-state map is `MASH.period k (M / gcd F M)`,
  where `MASH.period k M = M · gcd(lcm(1, …, k), M^k)`, that is, `M` times `p^⌊log_p k⌋` for each
  prime `p ∣ M`. For a fraction in lowest terms this is `M`, `2M` for even `M` at order 2, and so
  on: Banerjee's Table 21.7 (p. 179) and the argument of Eqs. 21.6–21.14 (pp. 179–181), for every
  order and with the exact gcd conditions. `MASH.period_eq` spells the formula out for orders 1
  to 4, and `MASH.output_add_period` gives the periodicity of the output. The proof reduces the
  return of the state to `M ∣ C(t, j)` for `1 ≤ j ≤ k` (Vandermonde), and that to one prime power
  at a time, where Kummer's theorem (`Nat.factorization_choose`) gives the exact `p`-adic
  valuation of `C(t, p^m)`.
* Seeded states: `MASH.map_acc_runState_period` (from any seeds the accumulators return after
  `MASH.period k M`) and `MASH.minimalPeriod_runState_dvd` (from cycle `k` on the whole state is
  periodic, with minimal period dividing `MASH.period k M`).
* Odd first-stage seeds with modulus `2^n`: exact periods and bounds for the return of the
  accumulators to their seeds, for every input and every other seed.
  A return here is a time `t` with `(runState (step M) x s t).map Stage.acc = s.map Stage.acc`:
  the accumulators alone are back at their seeds, whatever the registers.
  **The bridge** `MASH.runOutput_add_eq_iff` (#10810, question 1): for every modulus `M`, constant
  input, accumulators below `M` and any registers, the output of the order-`k` machine is
  `t`-periodic from cycle `k` on iff the accumulators return at `t`. So the minimal output period
  from cycle `k` on equals the accumulator return period, and the results below give output
  periods of `MASH.step` too (`MASH.runOutput_add_eq_iff_of_odd_seed` for orders `k ≥ 3` and
  `n ≥ 1`, with any seeds whose first is odd). These theorems are steps under #10810, motivated by
  the output sequence lengths of Hosseini and Kennedy's Table I (p. 2629; Fig. 3), which has not
  yet been source-checked or registered (#10810). The proof of the bridge (for `k ≥ 1`): a seeded
  noise transfer `M y n = F − ((1 − z⁻¹)^k e) n` for `n ≥ k`; the `k`-th difference of the last
  residue `e` is then `t`-periodic, and a bounded sequence with `t`-periodic differences is
  `t`-periodic; down the cascade every residue is, and the next-state map is injective on the
  residues. Order 1 is
  not a row of the table; there the period is `M / gcd F M` whatever the seed
  (`MASH.map_acc_runState_eq_iff_order_one`; the paper's p. 2630 says the first-order period
  depends on the input).
  * order 2: the return period is a multiple of `2^(n-1)` and divides `2^(n+1)`; the upper end
    is attained for `n ≥ 1` and the lower end for `n ≥ 2`
    (`MASH.two_pow_dvd_of_map_acc_runState_order_two`,
    `MASH.map_acc_runState_eq_iff_order_two_two`, `MASH.map_acc_runState_eq_iff_order_two_odd`),
    so an odd seed alone does not force the maximal period;
  * order 3: the accumulators return exactly at the multiples of `2^(n+1)`, for every input and
    every other seed (`MASH.map_acc_runState_eq_iff_of_odd`);
  * every order `k ≥ 3` (`MASH.map_acc_runState_eq_iff_of_odd_seed`): exactly at the multiples
    of `2^(n + ⌊log₂ k⌋)` for odd `F` and of `2^(n + ⌊log₂ (k − 1)⌋)` for even `F`, whatever the
    other seeds. So the return period is `MASH.period k (2^n)` or `MASH.period (k − 1) (2^n)`; the
    parity of the input matters only when `k` is a power of 2. Against Table I: order 4 gives
    `2^(n+1)` for even and `2^(n+2)` for odd `F` (the row's two ends, both attained for every
    `n ≥ 1`), and order 5 gives `2^(n+2)`, matching those figures for the output of `MASH.step`
    from cycle `k` on (`MASH.runOutput_add_eq_iff_of_odd_seed`; #10810). The proof finds,
    for `t = 2^a w` with `w` odd, the first stage whose condition fails: stage `2^c + 1` with
    `c = a + 1 − n`, where the seed term `σ₁ C(t + 2^c − 1, 2^c)` has 2-adic valuation exactly
    `n − 1` (Lucas's theorem) and every other term is divisible by `2^n`.
* `EFM1.runOutput_eq`: the first-order error-feedback modulator is the first-order MASH.
* `EFM2.noise_transfer` and `EFM2.output_mem_Icc`: `M · Y = X + (1 − z⁻¹)² · E`, and the output
  stays in `[−1, 2]`, the range of the second-order MASH.
* `EFM2.minimalPeriod_zero` and `EFM2.minimalPeriod_dvd`: from the zero state `EFM2` has the
  period of the second-order MASH, `MASH.period 2 (M / gcd F M)`, and from any errors in
  `(−M, 0]` its period divides `MASH.period 2 M`. Modulo `M`, `e(n−2) − e(n−1)` and `−e(n−1)`
  are the two accumulators of a second-order MASH, so both follow from the MASH results; the
  error interval recovers the errors from their residues.

Only the offsets of the fractional spurs follow from these results: a sequence of period `P`
has spectral lines at multiples of `f_PFD / P` only (`MASH.dft_output_eq_zero` in
`CslibFrontier.Languages.Electrical.DeltaSigmaSpur`). Their amplitudes and dithering are
outside this module; #10441 tracks them.

## References

* [Banerjee2017], Ch. 10, pp. 74–76 (Fig. 10.4, Eqs. 10.3–10.4, Tables 10.2–10.4); Ch. 21,
  pp. 170–182 (Table 21.2, Fig. 21.5, Eqs. 21.1–21.14, Table 21.7, Appendix B).
* [MillerConley1991]: the three-modulator fractional divider (Fig. 8 and Eqs. 4–6, p. 580; its
  divide ratio is Eq. 6, for three stages) and its implementation with accumulators (Fig. 10,
  p. 581).
* [HosseiniKennedy2007]: Table I and the text below it (p. 2629), sequence lengths (output
  periods) of the conventional MASH with an odd first-stage seed; the proofs for orders 1 to 3
  are in their reference [13] (p. 2631).
-/

public section

namespace Cslib.Electrical.DeltaSigma

open PowerSeries

/-! ### Clocked machines -/

section Machine

variable {α σ β : Type*}

/-- The state of the clocked machine `f` after `n` cycles. In each cycle, `f` maps the input of
the cycle and the current state to the output of the cycle and the next state; the inputs are
`x 0, x 1, …` and the machine starts in `s`. -/
@[expose] def runState (f : α → σ → β × σ) (x : ℕ → α) (s : σ) : ℕ → σ
  | 0 => s
  | n + 1 => (f (x n) (runState f x s n)).2

/-- The output of the clocked machine `f` in cycle `n`, counting from `0` (see `runState`). -/
@[expose] def runOutput (f : α → σ → β × σ) (x : ℕ → α) (s : σ) (n : ℕ) : β :=
  (f (x n) (runState f x s n)).1

@[simp] theorem runState_zero (f : α → σ → β × σ) (x : ℕ → α) (s : σ) :
    runState f x s 0 = s := rfl

private theorem runState_succ (f : α → σ → β × σ) (x : ℕ → α) (s : σ) (n : ℕ) :
    runState f x s (n + 1) = (f (x n) (runState f x s n)).2 := rfl

/-- With a constant input, the state after `n` cycles is the `n`-th iterate of the next-state
map. -/
theorem runState_const (f : α → σ → β × σ) (a : α) (s : σ) (n : ℕ) :
    runState f (fun _ => a) s n = (fun s => (f a s).2)^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runState_succ, ih, Function.iterate_succ_apply']

/-- With a constant input, the state after `n + t` cycles from `s` is the state after `n` cycles
from the state after `t` cycles. -/
private theorem runState_add (f : α → σ → β × σ) (a : α) (s : σ) (n t : ℕ) :
    runState f (fun _ => a) s (n + t) =
      runState f (fun _ => a) (runState f (fun _ => a) s t) n := by
  simp only [runState_const, Function.iterate_add_apply]

end Machine

/-! ### Power series facts -/

private theorem coeff_zero_one_sub_X_mul (φ : ℤ⟦X⟧) : coeff 0 ((1 - X) * φ) = coeff 0 φ := by
  simp [sub_mul]

private theorem coeff_succ_one_sub_X_mul (φ : ℤ⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 - X) * φ) = coeff (n + 1) φ - coeff n φ := by
  simp [sub_mul, coeff_succ_X_mul]

/-- Summing the coefficients of `(1 - X) φ` up to `n` telescopes to the `n`-th coefficient of
`φ`. -/
private theorem sum_coeff_one_sub_X_mul (φ : ℤ⟦X⟧) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), coeff m ((1 - X) * φ) = coeff n φ := by
  induction n with
  | zero => simp [coeff_zero_one_sub_X_mul]
  | succ n ih => rw [Finset.sum_range_succ, ih, coeff_succ_one_sub_X_mul]; ring

/-- The coefficients of `(1 − X)^j φ` are bounded by `2^j B` when those of `φ` are by `B`. -/
private theorem abs_coeff_one_sub_X_pow_le {φ : ℤ⟦X⟧} {B : ℤ} (h : ∀ n, |coeff n φ| ≤ B) :
    ∀ (j n : ℕ), |coeff n ((1 - X) ^ j * φ)| ≤ 2 ^ j * B
  | 0, n => by simpa using h n
  | j + 1, n => by
    have ih := abs_coeff_one_sub_X_pow_le h j
    rw [pow_succ', mul_assoc, pow_succ']
    cases n with
    | zero =>
      rw [coeff_zero_one_sub_X_mul]
      have hB : 0 ≤ 2 ^ j * B := le_trans (abs_nonneg _) (ih 0)
      linarith [ih 0]
    | succ n =>
      rw [coeff_succ_one_sub_X_mul]
      have h1 := ih (n + 1)
      have h2 := ih n
      rw [abs_le] at h1 h2 ⊢
      constructor <;> linarith

/-- The coefficients of `(1 - X)^(j+1) φ` are bounded by `2^j B` when those of `φ` lie in
`[0, B]`: those of `(1 - X) φ` are bounded by `B`. -/
private theorem abs_coeff_one_sub_X_pow_mul_le {φ : ℤ⟦X⟧} {B : ℤ}
    (h : ∀ n, 0 ≤ coeff n φ ∧ coeff n φ ≤ B) (j n : ℕ) :
    |coeff n ((1 - X) ^ (j + 1) * φ)| ≤ 2 ^ j * B := by
  rw [pow_succ, mul_assoc]
  refine abs_coeff_one_sub_X_pow_le (fun m => ?_) j n
  cases m with
  | zero => rw [coeff_zero_one_sub_X_mul, abs_le]; exact ⟨by linarith [h 0], (h 0).2⟩
  | succ m =>
    rw [coeff_succ_one_sub_X_mul, abs_le]
    constructor <;> linarith [h m, h (m + 1)]

/-- The `n`-th coefficient of `(1 - X)^j φ` vanishes when the coefficients `n - j, …, n` of `φ`
do. -/
private theorem coeff_one_sub_X_pow_mul_eq_zero {φ : ℤ⟦X⟧} (j n : ℕ)
    (h : ∀ m, m ≤ n → n ≤ m + j → coeff m φ = 0) : coeff n ((1 - X) ^ j * φ) = 0 := by
  induction j generalizing n with
  | zero => simpa using h n le_rfl (by omega)
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => rw [coeff_zero_one_sub_X_mul, ih 0 fun m hm _ => h m hm (by omega)]
    | succ n =>
      rw [coeff_succ_one_sub_X_mul, ih (n + 1) fun m hm hm' => h m hm (by omega),
        ih n fun m hm hm' => h m (by omega) (by omega), sub_zero]

/-! ### MASH 1-1-…-1 modulators -/

namespace MASH

/-- One stage of a MASH 1-1-…-1 modulator. -/
structure Stage where
  /-- The residue held by the accumulator (in `[0, M)` after the first cycle). -/
  acc : ℕ
  /-- The register of the differentiator after this stage: the output of the later stages in the
  previous cycle (zero in the reset state). -/
  reg : ℤ
deriving DecidableEq, Repr

/-- One clock cycle of the MASH 1-1-…-1 modulator with modulus `M`, input `x` and the state given
by its stages (the order is the number of stages). The first stage adds `x` to its accumulator,
keeps the residue `(acc + x) % M` and emits the carry `(acc + x) / M`; the later stages run as a
modulator of one order less on that updated residue, with output `y'`; the output is
`carry + y' − reg`, and `y'` becomes the new register. -/
@[expose] def step (M : ℕ) : ℕ → List Stage → ℤ × List Stage
  | _, [] => (0, [])
  | x, s :: ss =>
    let r := step M ((s.acc + x) % M) ss
    ((((s.acc + x) / M : ℕ) : ℤ) + r.1 - s.reg, ⟨(s.acc + x) % M, r.1⟩ :: r.2)

/-- The reset state of order `k`: every accumulator and register is zero. -/
@[expose] def reset (k : ℕ) : List Stage := List.replicate k ⟨0, 0⟩

/-- The residue held by the last accumulator of a state (`0` for order `0`). After cycle `n` it
is `−M` times the quantization error of that cycle. -/
@[expose] def lastAcc (s : List Stage) : ℕ := (s.getLast?.map Stage.acc).getD 0

private theorem reset_succ (k : ℕ) : reset (k + 1) = ⟨0, 0⟩ :: reset k := rfl

private theorem runState_nil (M : ℕ) (x : ℕ → ℕ) (n : ℕ) : runState (step M) x [] n = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runState_succ, ih]; rfl

/-- From the empty state (order `0`, `reset 0 = []`), the modulator outputs `0` in every cycle. -/
@[simp] theorem runOutput_nil (M : ℕ) (x : ℕ → ℕ) (n : ℕ) : runOutput (step M) x [] n = 0 := by
  rw [runOutput, runState_nil]
  rfl

private theorem length_step (M x : ℕ) (ss : List Stage) : (step M x ss).2.length = ss.length := by
  induction ss generalizing x with
  | nil => rfl
  | cons s ss ih => simp [step, ih]

private theorem length_runState (M : ℕ) (x : ℕ → ℕ) (s : List Stage) (n : ℕ) :
    (runState (step M) x s n).length = s.length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runState_succ, length_step, ih]

/-- After a cycle, every accumulator holds a residue below `M`. -/
theorem step_acc_lt {M : ℕ} (hM : 0 < M) (x : ℕ) (ss : List Stage) :
    ∀ t ∈ (step M x ss).2, t.acc < M := by
  induction ss generalizing x with
  | nil => simp [step]
  | cons s ss ih =>
    simp only [step, List.mem_cons, forall_eq_or_imp]
    exact ⟨Nat.mod_lt _ hM, ih _⟩

/-- From accumulators below `M`, the accumulators stay below `M`. -/
theorem runState_acc_lt {M : ℕ} (hM : 0 < M) (x : ℕ → ℕ) {s : List Stage}
    (hs : ∀ t ∈ s, t.acc < M) (n : ℕ) : ∀ t ∈ runState (step M) x s n, t.acc < M := by
  cases n with
  | zero => exact hs
  | succ n => exact step_acc_lt hM _ _

/-- The residue of an accumulator with seed `σ` after `n` cycles of the input `x`. -/
private def accum (M σ : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => σ
  | n + 1 => (accum M σ x n + x n) % M

/-- The register of the first stage in cycle `n`: its reset value `r`, then the previous output
`u (n - 1)` of the later stages. -/
private def prev (r : ℤ) (u : ℕ → ℤ) : ℕ → ℤ
  | 0 => r
  | n + 1 => u n

/-- The stage recursion: a run of `s :: ss` is the accumulator of `s` together with a run of
`ss` on the residues of that accumulator. -/
private theorem runState_cons (M : ℕ) (x : ℕ → ℕ) (s : Stage) (ss : List Stage) (n : ℕ) :
    runState (step M) x (s :: ss) n =
      ⟨accum M s.acc x n,
        prev s.reg (runOutput (step M) (fun m => accum M s.acc x (m + 1)) ss) n⟩ ::
        runState (step M) (fun m => accum M s.acc x (m + 1)) ss n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runState_succ, ih]; rfl

private theorem runOutput_cons (M : ℕ) (x : ℕ → ℕ) (s : Stage) (ss : List Stage) (n : ℕ) :
    runOutput (step M) x (s :: ss) n =
      (((accum M s.acc x n + x n) / M : ℕ) : ℤ) +
        runOutput (step M) (fun m => accum M s.acc x (m + 1)) ss n -
        prev s.reg (runOutput (step M) (fun m => accum M s.acc x (m + 1)) ss) n := by
  rw [runOutput, runState_cons]; rfl

/-- The last accumulator of a state of order at least 2 is that of its later stages. -/
theorem lastAcc_cons (t : Stage) {ss : List Stage} (h : ss ≠ []) :
    lastAcc (t :: ss) = lastAcc ss := by
  obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [lastAcc, List.getLast?_cons_cons]

/-- The last accumulator of a state of order 1 is its accumulator. -/
@[simp] theorem lastAcc_singleton (t : Stage) : lastAcc [t] = t.acc := rfl

/-- The last accumulator of a state with accumulators below `M > 0` is below `M`. -/
theorem lastAcc_lt {M : ℕ} (hM : 0 < M) {s : List Stage} (hs : ∀ t ∈ s, t.acc < M) :
    lastAcc s < M := by
  unfold lastAcc
  cases h : s.getLast? with
  | none => simpa using hM
  | some a => simpa using hs a (List.mem_of_getLast? h)

private theorem lastAcc_eq_zero {s : List Stage} (hs : ∀ t ∈ s, t.acc = 0) : lastAcc s = 0 := by
  unfold lastAcc
  cases h : s.getLast? with
  | none => rfl
  | some a => simpa using hs a (List.mem_of_getLast? h)

/-- **The quantization error lies in `(−1, 0]`.** For `0 < M`, from the reset state and for every
input, the last accumulator is below `M` in every cycle; so in `MASH.noise_transfer` the
quantization error `−e / M` lies in `(−1, 0]`. -/
theorem lastAcc_runState_reset_lt {M : ℕ} (hM : 0 < M) (x : ℕ → ℕ) (k n : ℕ) :
    lastAcc (runState (step M) x (reset k) n) < M :=
  lastAcc_lt hM (runState_acc_lt hM x (by simp [reset, hM]) n)

/-- One stage with seed `σ`: `M c = x + σ − (1 − z⁻¹) a`, where `c` is its carry and `a` its
residue after each cycle. -/
private theorem mk_carry (M σ : ℕ) (x : ℕ → ℕ) :
    mk (fun n => (M : ℤ) * (((accum M σ x n + x n) / M : ℕ) : ℤ)) =
      mk (fun n => (x n : ℤ)) + C (σ : ℤ) - (1 - X) * mk (fun n => (accum M σ x (n + 1) : ℤ)) := by
  ext n
  have key : ∀ m, (M : ℤ) * (((accum M σ x m + x m) / M : ℕ) : ℤ) =
      (accum M σ x m : ℤ) + x m - (accum M σ x (m + 1) : ℤ) := by
    intro m
    have := Nat.div_add_mod (accum M σ x m + x m) M
    simp only [accum]
    omega
  cases n with
  | zero =>
    rw [map_sub, map_add, coeff_zero_one_sub_X_mul, coeff_mk, coeff_mk, coeff_mk, key, coeff_zero_C]
    simp only [accum]
    ring
  | succ n =>
    rw [map_sub, map_add, coeff_succ_one_sub_X_mul, coeff_mk, coeff_mk, coeff_mk, coeff_mk, key,
      coeff_C, ite_eq_right n.succ_ne_zero]
    ring

/-- A register `r`: the output `y' − prev r y'` is `(1 − z⁻¹) y' − r`. -/
private theorem mk_prev (r : ℤ) (u : ℕ → ℤ) :
    mk (fun n => u n - prev r u n) = (1 - X) * mk u - C r := by
  ext n
  cases n with
  | zero => simp [prev]
  | succ n =>
    rw [map_sub, coeff_C, ite_eq_right n.succ_ne_zero, coeff_succ_one_sub_X_mul]
    simp [prev]

/-- The transient that the seeds `σ_i` and registers `r_i` of a state add to `M · Y`:
`Σ_i (σ_i − M r_i) (1 − z⁻¹)^(i−1)`, a polynomial of degree below the order. -/
private noncomputable def transientPoly (M : ℕ) : List Stage → ℤ⟦X⟧
  | [] => 0
  | u :: ss => C (u.acc : ℤ) - C ((M : ℤ) * u.reg) + (1 - X) * transientPoly M ss

private theorem coeff_transientPoly (M : ℕ) : ∀ (s : List Stage) (n : ℕ), s.length ≤ n →
    coeff n (transientPoly M s) = 0
  | [], n, _ => by simp [transientPoly]
  | u :: ss, n, h => by
    simp only [List.length_cons] at h
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [transientPoly, map_add, map_sub, coeff_C, coeff_C, ite_eq_right n.succ_ne_zero,
      ite_eq_right n.succ_ne_zero, coeff_succ_one_sub_X_mul,
      coeff_transientPoly M ss (n + 1) (by omega), coeff_transientPoly M ss n (by omega)]
    simp

private theorem transientPoly_reset (M : ℕ) : ∀ k, transientPoly M (reset k) = 0
  | 0 => rfl
  | k + 1 => by rw [reset_succ, transientPoly, transientPoly_reset M k]; simp

/-- **Noise transfer from any state.** From any seeds and registers, the output of the MASH of
order `k + 1` satisfies `M Y = X + T − (1 − z⁻¹)^(k+1) E`, where `E` has the residues of the last
accumulator after each cycle and `T = transientPoly M s` has no coefficient from `k + 1` on: the
seeds and registers only add a transient. -/
private theorem noise_transfer_state (M : ℕ) : ∀ (u : Stage) (ss : List Stage) (x : ℕ → ℕ),
    mk (fun n => (M : ℤ) * runOutput (step M) x (u :: ss) n) =
      mk (fun n => (x n : ℤ)) + transientPoly M (u :: ss) - (1 - X) ^ (ss.length + 1) *
        mk (fun n => (lastAcc (runState (step M) x (u :: ss) (n + 1)) : ℤ))
  | u, [], x => by
    have he : ∀ n, lastAcc (runState (step M) x [u] (n + 1)) = accum M u.acc x (n + 1) := by
      intro n
      rw [runState_cons, runState_nil, lastAcc_singleton]
    have hy : mk (fun n => (M : ℤ) * runOutput (step M) x [u] n) =
        mk (fun n => (M : ℤ) * (((accum M u.acc x n + x n) / M : ℕ) : ℤ)) -
          C ((M : ℤ) * u.reg) := by
      ext n
      rw [map_sub, coeff_mk, coeff_mk, runOutput_cons, runOutput_nil, coeff_C]
      cases n <;> simp [prev, runOutput_nil]
      ring
    simp only [he, List.length_nil, zero_add, pow_one, hy, mk_carry, transientPoly, mul_zero,
      add_zero]
    ring
  | u, v :: ss, x => by
    set x' : ℕ → ℕ := fun m => accum M u.acc x (m + 1) with hx'
    have h := noise_transfer_state M v ss x'
    have he : ∀ n, lastAcc (runState (step M) x (u :: v :: ss) (n + 1)) =
        lastAcc (runState (step M) x' (v :: ss) (n + 1)) := by
      intro n
      rw [runState_cons, lastAcc_cons]
      rw [← List.length_pos_iff, length_runState]
      simp
    have hy : ∀ n, runOutput (step M) x (u :: v :: ss) n =
        (((accum M u.acc x n + x n) / M : ℕ) : ℤ) + (runOutput (step M) x' (v :: ss) n -
          prev u.reg (runOutput (step M) x' (v :: ss)) n) := by
      intro n
      rw [runOutput_cons]
      ring
    have hsplit : mk (fun n => (M : ℤ) * runOutput (step M) x (u :: v :: ss) n) =
        mk (fun n => (M : ℤ) * (((accum M u.acc x n + x n) / M : ℕ) : ℤ)) +
          ((1 - X) * mk (fun n => (M : ℤ) * runOutput (step M) x' (v :: ss) n) -
            C ((M : ℤ) * u.reg)) := by
      rw [← mk_prev]
      ext n
      simp only [coeff_mk, map_add, hy]
      cases n <;> simp only [prev] <;> ring
    have hT : transientPoly M (u :: v :: ss) =
        C (u.acc : ℤ) - C ((M : ℤ) * u.reg) + (1 - X) * transientPoly M (v :: ss) := rfl
    rw [hsplit, mk_carry, h, List.length_cons, hT]
    simp only [he]
    ring

/-- **Noise transfer of the MASH 1-1-…-1 modulator.** From the reset state of order `k + 1` and
for every input sequence `x`, `M Y = X − (1 − z⁻¹)^(k+1) E` as formal power series over `ℤ`,
where `E` has the residues of the last accumulator after each cycle. Coefficientwise,
`M y n = x n − ((1 − z⁻¹)^(k+1) e) n` with zero history: the quantization error `−e / M` is
shaped by exactly `(1 − z⁻¹)^(k+1)` ([Banerjee2017], Eq. 10.4, p. 75; [MillerConley1991],
Eq. 6, p. 580, for three stages). `MASH.lastAcc_runState_reset_lt` bounds `e` by `M`. -/
theorem noise_transfer (M : ℕ) (x : ℕ → ℕ) (k : ℕ) :
    mk (fun n => (M : ℤ) * runOutput (step M) x (reset (k + 1)) n) =
      mk (fun n => (x n : ℤ)) - (1 - X) ^ (k + 1) *
        mk (fun n => (lastAcc (runState (step M) x (reset (k + 1)) (n + 1)) : ℤ)) := by
  have h := noise_transfer_state M ⟨0, 0⟩ (reset k) x
  rwa [← reset_succ, transientPoly_reset, add_zero,
    show (reset k).length = k by simp [reset]] at h

/-- **The divider phase error.** The accumulated deviation of the divide ratio from the
fraction, `Σ_{m ≤ n} (M y m − x m)`, equals `−((1 − z⁻¹)^k e) n`: one difference fewer than the
quantization error. -/
theorem sum_output_sub (M : ℕ) (x : ℕ → ℕ) (k n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), ((M : ℤ) * runOutput (step M) x (reset (k + 1)) m - x m) =
      -coeff n ((1 - X) ^ k *
        mk (fun n => (lastAcc (runState (step M) x (reset (k + 1)) (n + 1)) : ℤ))) := by
  have h := congrArg (fun φ => ∑ m ∈ Finset.range (n + 1), coeff m φ) (noise_transfer M x k)
  simp only [coeff_mk, map_sub] at h
  rw [Finset.sum_sub_distrib, h, Finset.sum_sub_distrib, pow_succ', mul_assoc,
    sum_coeff_one_sub_X_mul]
  ring

/-- **The divider phase error is bounded.** For order `k + 2`, `0 < M` and every input, the
accumulated deviation `Σ_{m ≤ n} (M y m − x m)` has absolute value at most `2^k (M − 1)`; in
VCO cycles, the divider phase error `Σ_{m ≤ n} (y m − x m / M)` stays below `2^k`. -/
theorem abs_sum_output_sub_le {M : ℕ} (hM : 0 < M) (x : ℕ → ℕ) (k n : ℕ) :
    |∑ m ∈ Finset.range (n + 1), ((M : ℤ) * runOutput (step M) x (reset (k + 2)) m - x m)| ≤
      2 ^ k * ((M : ℤ) - 1) := by
  rw [sum_output_sub, abs_neg]
  refine abs_coeff_one_sub_X_pow_mul_le (fun m => ?_) k n
  rw [coeff_mk]
  have hlt := lastAcc_runState_reset_lt hM x (k + 1 + 1) (m + 1)
  omega

/-- The carry of a stage with residues below `M` and inputs at most `M` is `0` or `1`. -/
private theorem carry_mem {M : ℕ} {x : ℕ → ℕ} (hx : ∀ n, x n ≤ M) {σ : ℕ} (hσ : σ < M)
    (n : ℕ) : (((accum M σ x n + x n) / M : ℕ) : ℤ) ∈ Set.Icc (0 : ℤ) 1 := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hσ
  have hA : accum M σ x n < M := by
    cases n with
    | zero => exact hσ
    | succ n => exact Nat.mod_lt _ hM
  have : (accum M σ x n + x n) / M < 2 :=
    (Nat.div_lt_iff_lt_mul hM).mpr (by have := hx n; omega)
  have h1 : (accum M σ x n + x n) / M ≤ 1 := by omega
  exact ⟨by positivity, by exact_mod_cast h1⟩

/-- **Output range of the MASH 1-1-…-1 modulator.** For order `k + 1`, any inputs `x n ≤ M`, any
accumulator seeds below `M` and cleared registers, every output lies in `[1 − 2^k, 2^k]`:
`[0, 1]`, `[−1, 2]`, `[−3, 4]` and `[−7, 8]` for orders 1 to 4. So the instantaneous divide ratio
`N + y n` stays in `[N + 1 − 2^k, N + 2^k]`. -/
theorem output_mem_Icc {M : ℕ} {x : ℕ → ℕ} (hx : ∀ n, x n ≤ M) {k : ℕ} {s : List Stage}
    (hk : s.length = k + 1) (hacc : ∀ t ∈ s, t.acc < M) (hreg : ∀ t ∈ s, t.reg = 0) (n : ℕ) :
    runOutput (step M) x s n ∈ Set.Icc (1 - 2 ^ k : ℤ) (2 ^ k) := by
  induction k generalizing s x n with
  | zero =>
    obtain ⟨t, rfl⟩ : ∃ t, s = [t] := List.length_eq_one_iff.mp hk
    have hc := carry_mem hx (hacc t (by simp)) n
    rw [runOutput_cons, hreg t (by simp)]
    cases n <;> simpa [prev, runOutput_nil] using hc
  | succ k ih =>
    obtain ⟨t, ss, rfl⟩ : ∃ t ss, s = t :: ss := List.exists_cons_of_length_eq_add_one hk
    have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hacc t (by simp))
    have hc := carry_mem hx (hacc t (by simp)) n
    have hy := fun m => ih (s := ss) (x := fun m => accum M t.acc x (m + 1))
      (fun m => (Nat.mod_lt _ hM).le) (by simpa using hk)
      (fun u hu => hacc u (by simp [hu])) (fun u hu => hreg u (by simp [hu])) m
    have hp : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [runOutput_cons, hreg t (by simp), pow_succ]
    simp only [Set.mem_Icc] at hc hy ⊢
    generalize (2 : ℤ) ^ k = p at hp hy ⊢
    cases n with
    | zero => simp only [prev]; have := hy 0; omega
    | succ n => simp only [prev]; have := hy n; have := hy (n + 1); omega

/-! ### Period for a constant input -/

private theorem sum_range_add_choose' (t j : ℕ) :
    ∑ m ∈ Finset.range t, (m + j).choose j = (t + j).choose (j + 1) := by
  cases t with
  | zero => simp
  | succ t => rw [Nat.sum_range_add_choose, Nat.add_right_comm]

/-- An accumulator with seed `σ < M` holds `σ` plus the sum of its inputs, modulo `M`. -/
private theorem accum_eq {M σ : ℕ} (hσ : σ < M) (x : ℕ → ℕ) (n : ℕ) :
    accum M σ x n = (σ + ∑ m ∈ Finset.range n, x m) % M := by
  induction n with
  | zero => simp [accum, Nat.mod_eq_of_lt hσ]
  | succ n ih => rw [accum, ih, Finset.sum_range_succ, Nat.mod_add_mod, add_assoc]

/-- A stage fed `x m ≡ Σ_{j<L} f j · C(m + j, j)` holds `σ + Σ_{j<L} f j · C(t + j, j + 1)`
after `t` cycles, modulo `M`. -/
private theorem accum_binom {M σ L : ℕ} (hσ : σ < M) (f : ℕ → ℕ) {x : ℕ → ℕ}
    (hx : ∀ m, x m % M = (∑ j ∈ Finset.range L, f j * (m + j).choose j) % M) (t : ℕ) :
    accum M σ x t = (σ + ∑ j ∈ Finset.range L, f j * (t + j).choose (j + 1)) % M := by
  rw [accum_eq hσ]
  refine Nat.ModEq.add_left σ ?_
  calc ∑ m ∈ Finset.range t, x m
      ≡ ∑ m ∈ Finset.range t, ∑ j ∈ Finset.range L, f j * (m + j).choose j [MOD M] := by
        unfold Nat.ModEq
        rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun m _ => hx m), ← Finset.sum_nat_mod]
    _ = ∑ j ∈ Finset.range L, f j * (t + j).choose (j + 1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum, sum_range_add_choose']

/-- Prepending a seed to the coefficients of an input in the binomial basis. -/
private def consF (σ : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => σ
  | j + 1 => f j

/-- The input of the next stage: if a stage with seed `σ` is fed `x m ≡ Σ_{j<L} f j C(m + j, j)`,
its residue after cycle `m` is `Σ_{j<L+1} (consF σ f) j C(m + j, j)` modulo `M`. -/
private theorem accum_succ_binom {M σ L : ℕ} (hσ : σ < M) (f : ℕ → ℕ) {x : ℕ → ℕ}
    (hx : ∀ m, x m % M = (∑ j ∈ Finset.range L, f j * (m + j).choose j) % M) (m : ℕ) :
    accum M σ x (m + 1) % M =
      (∑ j ∈ Finset.range (L + 1), consF σ f j * (m + j).choose j) % M := by
  rw [accum_binom hσ f hx, Nat.mod_mod, Finset.sum_range_succ']
  simp only [consF, Nat.add_zero, Nat.choose_zero_right, mul_one]
  rw [add_comm]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by rw [show m + 1 + j = m + (j + 1) by omega]

/-- The closed form of the accumulators after `t` cycles: a stage with seed `σ` fed
`Σ_{j<L} f j · C(m + j, j)` in cycle `m` holds `σ + Σ_{j<L} f j · C(t + j, j + 1)` modulo `M`, and
feeds the next stage the coefficients `consF σ f`. -/
private def accForm (M t : ℕ) : ℕ → (ℕ → ℕ) → List Stage → List ℕ
  | _, _, [] => []
  | L, f, u :: ss => (u.acc + ∑ j ∈ Finset.range L, f j * (t + j).choose (j + 1)) % M ::
      accForm M t (L + 1) (consF u.acc f) ss

/-- **The closed form of the accumulators** (Banerjee's Eq. 21.4, p. 178, and Table 21.7,
p. 179, with seeds): from any seeds below `M`, the accumulators after `t` cycles are `accForm`. -/
private theorem map_acc_runState {M t : ℕ} : ∀ (s : List Stage) (L : ℕ) (f : ℕ → ℕ) (x : ℕ → ℕ),
    (∀ u ∈ s, u.acc < M) →
      (∀ m, x m % M = (∑ j ∈ Finset.range L, f j * (m + j).choose j) % M) →
      (runState (step M) x s t).map Stage.acc = accForm M t L f s
  | [], _, _, _, _, _ => by rw [runState_nil]; rfl
  | u :: ss, L, f, x, hs, hx => by
    simp only [List.mem_cons, forall_eq_or_imp] at hs
    rw [runState_cons, List.map_cons, accForm,
      map_acc_runState ss (L + 1) _ _ hs.2 (accum_succ_binom hs.1 f hx)]
    exact congrArg (· :: _) (accum_binom hs.1 f hx t)

/-- From the reset state, stage `i` (from `0`) holds `F · C(t + a + i, a + i + 1) mod M` when the
coefficients of its input vanish below `a` and are `F` at `a`. -/
private theorem accForm_reset (M t F : ℕ) : ∀ (k a : ℕ) (f : ℕ → ℕ), (∀ j < a, f j = 0) →
    f a = F → accForm M t (a + 1) f (reset k) =
      (List.range k).map fun i => F * (t + a + i).choose (a + i + 1) % M
  | 0, _, _, _, _ => rfl
  | k + 1, a, f, hf, hfa => by
    rw [reset_succ, accForm, accForm_reset M t F k (a + 1) (consF 0 f) (fun j hj => ?_) hfa,
      List.range_succ_eq_map, List.map_cons, List.map_map, Finset.sum_range_succ,
      Finset.sum_eq_zero fun j hj => by rw [hf j (Finset.mem_range.1 hj), zero_mul], hfa]
    · simp only [zero_add, Nat.add_zero, Function.comp_def]
      congr 2
      funext i
      rw [show t + (a + 1) + i = t + a + (i + 1) by omega,
        show a + 1 + i + 1 = a + (i + 1) + 1 by omega]
    · cases j with
      | zero => rfl
      | succ j => exact hf j (by omega)

/-- The closed form is back at the seeds at a time `t` where every `C(t + j, j + 1)` that enters
it is divisible by `M`. -/
private theorem accForm_eq_self {M t : ℕ} : ∀ {s : List Stage} {L : ℕ} {f : ℕ → ℕ},
    (∀ u ∈ s, u.acc < M) → (∀ j, j + 1 < L + s.length → M ∣ (t + j).choose (j + 1)) →
      accForm M t L f s = s.map Stage.acc
  | [], _, _, _, _ => rfl
  | u :: ss, L, f, hs, ht => by
    simp only [List.mem_cons, forall_eq_or_imp, List.length_cons] at hs ht
    rw [accForm, List.map_cons, accForm_eq_self hs.2 fun j hj => ht j (by omega)]
    obtain ⟨c, hc⟩ : M ∣ ∑ j ∈ Finset.range L, f j * (t + j).choose (j + 1) :=
      Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (ht j (by simp at hj; omega)) _
    rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs.1]

/-- A seed below `M` comes back after adding `X` iff `M ∣ X`. -/
private theorem dvd_of_add_mod_eq {M σ X : ℕ} (hσ : σ < M) (h : (σ + X) % M = σ) : M ∣ X := by
  have : σ + X ≡ σ + 0 [MOD M] := by
    unfold Nat.ModEq; rw [add_zero, Nat.mod_eq_of_lt hσ]; exact h
  exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' σ this)

/-- With input `0`, a stage keeps its residue; so if a cycle with input `0` ends with every
accumulator at zero, every accumulator was zero before it. -/
private theorem acc_eq_zero_of_step_zero {M : ℕ} {ss : List Stage} (hs : ∀ t ∈ ss, t.acc < M)
    (h : ∀ t ∈ (step M 0 ss).2, t.acc = 0) : ∀ t ∈ ss, t.acc = 0 := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [step, add_zero, List.mem_cons, forall_eq_or_imp] at h hs ⊢
    rw [Nat.mod_eq_of_lt hs.1] at h
    obtain ⟨h0, h1⟩ := h
    refine ⟨h0, ih hs.2 ?_⟩
    simpa [h0] using h1

/-- When every accumulator is zero at time `T`, the last one was already zero at the times
`T - j` for `j` below the order: zeros enter the cascade one stage per cycle. -/
private theorem lastAcc_runState_sub_eq_zero {M : ℕ} (hM : 0 < M) :
    ∀ (s : List Stage) (x : ℕ → ℕ), (∀ t ∈ s, t.acc < M) → ∀ (T j : ℕ), j < s.length →
      j ≤ T → (∀ t ∈ runState (step M) x s T, t.acc = 0) →
        lastAcc (runState (step M) x s (T - j)) = 0
  | [], _, _, _, j, hj, _, _ => by simp at hj
  | t0 :: ss, x, hs, T, j, hj, hjT, h => by
    rw [runState_cons] at h ⊢
    simp only [List.mem_cons, forall_eq_or_imp] at h hs
    by_cases hss : ss = []
    · subst hss
      obtain rfl : j = 0 := by simpa using hj
      rw [runState_nil, lastAcc_singleton]
      exact h.1
    · have hne : runState (step M) (fun m => accum M t0.acc x (m + 1)) ss (T - j) ≠ [] := by
        rw [← List.length_pos_iff, length_runState]
        exact List.length_pos_iff.mpr hss
      rw [lastAcc_cons _ hne]
      cases j with
      | zero => exact lastAcc_eq_zero h.2
      | succ j =>
        obtain ⟨T, rfl⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
        have hzero : ∀ u ∈ runState (step M) (fun m => accum M t0.acc x (m + 1)) ss T,
            u.acc = 0 := by
          apply acc_eq_zero_of_step_zero (runState_acc_lt hM _ hs.2 T)
          have h2 := h.2
          simp only [runState_succ] at h2
          rwa [h.1] at h2
        have := lastAcc_runState_sub_eq_zero hM ss _ hs.2 T j (by simpa using hj) (by omega)
          hzero
        rwa [show T + 1 - (j + 1) = T - j by omega]

/-- From the reset state, for every input, the whole state (accumulators and registers) is back
at the reset state as soon as every accumulator is zero: the registers then hold outputs that
the noise-transfer identity shows to be zero. -/
private theorem runState_reset_eq_reset {M : ℕ} (hM : 0 < M) :
    ∀ (k : ℕ) (x : ℕ → ℕ) (t : ℕ), (∀ u ∈ runState (step M) x (reset k) t, u.acc = 0) →
      runState (step M) x (reset k) t = reset k
  | 0, x, t, _ => by rw [reset, List.replicate_zero, runState_nil]
  | k + 1, x, t, h => by
    rw [reset_succ, runState_cons] at h ⊢
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [runState_reset_eq_reset hM k _ t h.2]
    simp only [List.cons.injEq, Stage.mk.injEq, and_true]
    refine ⟨h.1, ?_⟩
    cases t with
    | zero => rfl
    | succ t =>
      simp only [prev]
      cases k with
      | zero => exact runOutput_nil M _ t
      | succ k =>
        set x' : ℕ → ℕ := fun m => accum M 0 x (m + 1) with hx'
        have hx0 : x' t = 0 := h.1
        have hT : ∀ u ∈ runState (step M) x' (reset (k + 1)) t, u.acc = 0 := by
          apply acc_eq_zero_of_step_zero
            (runState_acc_lt hM _ (by simp [reset, hM]) t)
          have h2 := h.2
          rw [runState_succ, hx0] at h2
          exact h2
        have hc := congrArg (coeff t) (noise_transfer M x' k)
        simp only [coeff_mk, map_sub, hx0, Nat.cast_zero, zero_sub] at hc
        rw [coeff_one_sub_X_pow_mul_eq_zero (k + 1) t ?_, neg_zero] at hc
        · exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast hM.ne')
        · intro m hm hm'
          rw [coeff_mk, Nat.cast_eq_zero]
          rcases Nat.lt_or_ge m t with hlt | hge
          · have := lastAcc_runState_sub_eq_zero hM (reset (k + 1)) x' (by simp [reset, hM])
              t (t - (m + 1)) (by simp [reset]; omega) (by omega) hT
            rwa [show t - (t - (m + 1)) = m + 1 by omega] at this
          · obtain rfl : m = t := le_antisymm hm hge
            exact lastAcc_eq_zero h.2

/-- The period of a MASH 1-1-…-1 modulator of order `k` for a fraction in lowest terms over the
modulus `M`: `M · gcd(lcm(1, …, k), M^k)`, that is, `M` times `p^⌊log_p k⌋` for each prime `p`
dividing `M`. `MASH.minimalPeriod_reset` proves that it is the period from the reset state, and
`MASH.period_eq` spells it out for orders 1 to 4. -/
@[expose] def period (k M : ℕ) : ℕ := M * Nat.gcd (Nat.lcmUpto k) (M ^ k)

/-- Vandermonde's identity turns the accumulator conditions `M ∣ C(t + i, i + 1)` for `i < k`
into `M ∣ C(t, j)` for `1 ≤ j ≤ k`. -/
private theorem dvd_choose_add_iff {M k t : ℕ} :
    (∀ i < k, M ∣ (t + i).choose (i + 1)) ↔ ∀ j, 1 ≤ j → j ≤ k → M ∣ t.choose j := by
  constructor
  · intro h j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj1 hjk
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hsum := h i (by omega)
      rw [Nat.add_choose_eq, ← Finset.add_sum_erase _ _
        (show (i + 1, 0) ∈ Finset.antidiagonal (i + 1) by simp),
        Nat.choose_zero_right, mul_one] at hsum
      have hrest : M ∣ ∑ ab ∈ (Finset.antidiagonal (i + 1)).erase (i + 1, 0),
          t.choose ab.1 * i.choose ab.2 := by
        apply Finset.dvd_sum
        intro ab hab
        rw [Finset.mem_erase, Finset.mem_antidiagonal] at hab
        obtain ⟨hab2, hab1⟩ := hab
        rcases Nat.eq_zero_or_pos ab.1 with h0 | hpos
        · rw [Nat.choose_eq_zero_of_lt (show i < ab.2 by omega), mul_zero]
          exact dvd_zero _
        · have : ab.1 < i + 1 := by
            by_contra hc
            exact hab2 (Prod.ext (by simp; omega) (by simp; omega))
          exact Dvd.dvd.mul_right (ih ab.1 this hpos (by omega)) _
      simpa using Nat.dvd_sub hsum hrest
  · intro h i hi
    rw [Nat.add_choose_eq]
    apply Finset.dvd_sum
    intro ab hab
    rw [Finset.mem_antidiagonal] at hab
    rcases Nat.eq_zero_or_pos ab.1 with h0 | hpos
    · rw [Nat.choose_eq_zero_of_lt (show i < ab.2 by omega), mul_zero]
      exact dvd_zero _
    · exact Dvd.dvd.mul_right (h ab.1 hpos (by omega)) _

/-- The prime-power core of the period theorem: for a prime `p`, `b ≥ 1` and `k ≥ 1`, `p^b`
divides `C(t, j)` for every `1 ≤ j ≤ k` iff `p^(b + ⌊log_p k⌋)` divides `t`. -/
private theorem prime_pow_dvd_choose_iff {p b k t : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (hk : 1 ≤ k) :
    (∀ j, 1 ≤ j → j ≤ k → p ^ b ∣ t.choose j) ↔ p ^ (b + Nat.log p k) ∣ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact iff_of_true (fun j hj _ => by rw [Nat.choose_eq_zero_of_lt hj]; exact dvd_zero _)
      (dvd_zero _)
  rw [hp.pow_dvd_iff_le_factorization ht.ne']
  constructor
  · -- test `j = p^m` with `m = min (v_p t) ⌊log_p k⌋`: `v_p C(t, p^m) = v_p t - m`
    intro h
    set m := min (t.factorization p) (Nat.log p k) with hm
    have hpm : p ^ m ∣ t := (Nat.pow_dvd_pow p (min_le_left _ _)).trans (Nat.ordProj_dvd t p)
    have hm0 : 0 < p ^ m := pow_pos hp.pos m
    have hmt : p ^ m ≤ t := Nat.le_of_dvd ht hpm
    -- Kummer: adding `p^m - 1` and the multiple `t - p^m` of `p^m` has no carries
    have h0 : ((t - 1).choose (p ^ m - 1)).factorization p = 0 := by
      rw [Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro i _
      have hd : p ^ m ∣ t - 1 - (p ^ m - 1) := by
        rw [show t - 1 - (p ^ m - 1) = t - p ^ m by omega]; exact Nat.dvd_sub hpm dvd_rfl
      have hlt := Nat.mod_lt (p ^ m - 1) (pow_pos hp.pos i)
      rcases le_or_gt i m with him | hmi
      · rw [Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow p him).trans hd)]
        omega
      · obtain ⟨c, hc⟩ := (Nat.dvd_mod_iff (Nat.pow_dvd_pow p hmi.le)).2 hd
        obtain ⟨d, hd'⟩ := Nat.pow_dvd_pow p hmi.le
        have hr := Nat.mod_lt (t - 1 - (p ^ m - 1)) (pow_pos hp.pos i)
        rw [hc, hd'] at hr
        have hcd : p ^ m * c + p ^ m ≤ p ^ m * d := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_left hr)
        rw [Nat.mod_eq_of_lt (by have := Nat.pow_lt_pow_right hp.one_lt hmi; omega), hc, hd']
        omega
    have key := Nat.add_one_mul_choose_eq (t - 1) (p ^ m - 1)
    rw [Nat.sub_add_cancel ht, Nat.sub_add_cancel hm0] at key
    have hC : t.choose (p ^ m) ≠ 0 := (Nat.choose_pos hmt).ne'
    have hv := congrArg (fun n => n.factorization p) key
    rw [Nat.factorization_mul ht.ne' (Nat.choose_pos (by omega)).ne',
      Nat.factorization_mul hC hm0.ne', add_apply, add_apply, h0,
      Nat.factorization_pow_self hp] at hv
    have hb' := (hp.pow_dvd_iff_le_factorization hC).1 (h _ hm0 ((Nat.pow_le_pow_right hp.pos
      (min_le_right _ _)).trans (Nat.pow_log_le_self p (by omega))))
    omega
  · -- `v_p t ≤ v_p C(t, j) + v_p j` and `v_p j ≤ ⌊log_p k⌋`
    intro h j hj1 hjk
    rcases lt_or_ge t j with htj | hjt
    · rw [Nat.choose_eq_zero_of_lt htj]; exact dvd_zero _
    rw [hp.pow_dvd_iff_le_factorization (Nat.choose_pos hjt).ne']
    have h1 := Nat.factorization_le_factorization_choose_add (p := p) hjt (by omega)
    have h2 : j.factorization p ≤ Nat.log p k :=
      Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p (by omega)).trans hjk)
    omega

/-- The prime-power form of `MASH.period k M ∣ t`. -/
private theorem period_dvd_iff {k M t : ℕ} (hM : 0 < M) (hk : 1 ≤ k) :
    period k M ∣ t ↔ ∀ p, p.Prime → p ∣ M → p ^ (M.factorization p + Nat.log p k) ∣ t := by
  have hg : Nat.gcd (Nat.lcmUpto k) (M ^ k) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.lcmUpto_pos k)).ne'
  have hP0 : period k M ≠ 0 := Nat.mul_ne_zero hM.ne' hg
  have hfac : ∀ p, p.Prime → (period k M).factorization p =
      if p ∣ M then M.factorization p + Nat.log p k else 0 := by
    intro p hp
    rw [period, Nat.factorization_mul hM.ne' hg,
      Nat.factorization_gcd (Nat.lcmUpto_ne_zero k) (pow_ne_zero _ hM.ne'), add_apply,
      Finsupp.inf_apply, Nat.factorization_lcmUpto k hp, Nat.factorization_pow,
      smul_apply, smul_eq_mul]
    split_ifs with hpM
    · have h1 : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization hM.ne').1 hpM
      have h2 : Nat.log p k < k := Nat.log_lt_self p (by omega)
      rw [min_eq_left (by nlinarith)]
    · rw [Nat.factorization_eq_zero_of_not_dvd hpM]
      simp
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  rw [← Nat.factorization_le_iff_dvd hP0 ht.ne', Finsupp.le_def]
  constructor
  · intro h p hp hpM
    rw [hp.pow_dvd_iff_le_factorization ht.ne']
    simpa [hfac p hp, hpM] using h p
  · intro h p
    by_cases hp : p.Prime
    · rw [hfac p hp]
      split_ifs with hpM
      · exact (hp.pow_dvd_iff_le_factorization ht.ne').1 (h p hp hpM)
      · exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

/-- The state returns to zero exactly at the multiples of `MASH.period k M`: for `1 ≤ k` and
`0 < M`, the binomials `C(t + i, i + 1)` for `i < k` are all divisible by `M` iff
`MASH.period k M ∣ t` (Banerjee, Eqs. 21.6–21.14, pp. 179–181, for every order). -/
private theorem dvd_choose_iff {M k : ℕ} (hM : 0 < M) (hk : 1 ≤ k) (t : ℕ) :
    (∀ i < k, M ∣ (t + i).choose (i + 1)) ↔ period k M ∣ t := by
  rw [dvd_choose_add_iff, period_dvd_iff hM hk]
  constructor
  · intro h p hp hpM
    have hb : 1 ≤ M.factorization p := (hp.dvd_iff_one_le_factorization hM.ne').1 hpM
    exact (prime_pow_dvd_choose_iff hp hb hk).1 fun j hj1 hjk =>
      (Nat.ordProj_dvd M p).trans (h j hj1 hjk)
  · intro h j hj1 hjk
    rw [Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p c hp hpc
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    have hpM : p ∣ M := (dvd_pow_self p hc.ne').trans hpc
    have hcle : c ≤ M.factorization p := (hp.pow_dvd_iff_le_factorization hM.ne').1 hpc
    have hb : 1 ≤ M.factorization p := by omega
    exact (Nat.pow_dvd_pow p hcle).trans
      ((prime_pow_dvd_choose_iff hp hb hk).2 (h p hp hpM) j hj1 hjk)

private theorem dvd_mul_iff_div_gcd {M : ℕ} (hM : 0 < M) (F c : ℕ) :
    M ∣ F * c ↔ M / Nat.gcd F M ∣ c := by
  set g := Nat.gcd F M with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right F hM
  have e1 : F / g * g = F := Nat.div_mul_cancel (Nat.gcd_dvd_left F M)
  have e2 : M / g * g = M := Nat.div_mul_cancel (Nat.gcd_dvd_right F M)
  calc M ∣ F * c ↔ M / g * g ∣ F / g * g * c := by rw [e1, e2]
    _ ↔ M / g ∣ F / g * c := by rw [mul_right_comm, Nat.mul_dvd_mul_iff_right hg0]
    _ ↔ M / g ∣ c :=
      Nat.Coprime.dvd_mul_left (Nat.Coprime.symm (Nat.coprime_div_gcd_div_gcd hg0))

/-- **Period of the MASH 1-1-…-1 modulator.** For every order `k ≥ 1`, `0 < M` and constant
input `F`, the reset state is periodic under the next-state map with minimal period
`MASH.period k (M / gcd F M)`: the whole state, accumulators and registers, returns to the reset
state first after that many cycles. This is Banerjee's Table 21.7 (p. 179) and the argument of
Eqs. 21.6–21.14 (pp. 179–181), for every order and with the exact gcd conditions; for
`gcd F M = 1` the period is `MASH.period k M`. -/
theorem minimalPeriod_reset {M : ℕ} (hM : 0 < M) (F : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Function.minimalPeriod (fun s => (step M F s).2) (reset k) =
      period k (M / Nat.gcd F M) := by
  have hM' : 0 < M / Nat.gcd F M :=
    Nat.div_pos (Nat.gcd_le_right _ hM) (Nat.gcd_pos_of_pos_right _ hM)
  have hper : ∀ t, Function.IsPeriodicPt (fun s => (step M F s).2) t (reset k) ↔
      period k (M / Nat.gcd F M) ∣ t := by
    intro t
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← runState_const,
      ← dvd_choose_iff hM' hk]
    have hmap := (map_acc_runState (t := t) (reset k) 1 (fun _ => F) (fun _ => F)
      (by simp [reset, hM]) (fun m => by simp)).trans (accForm_reset M t F k 0 _ (by simp) rfl)
    have hacc : (∀ u ∈ runState (step M) (fun _ => F) (reset k) t, u.acc = 0) ↔
        ∀ i < k, M / Nat.gcd F M ∣ (t + i).choose (i + 1) := by
      rw [← List.forall_mem_map (f := Stage.acc) (P := (· = 0)), hmap]
      simp only [List.forall_mem_map, List.mem_range, Nat.add_zero, Nat.zero_add]
      refine forall₂_congr fun i _ => ?_
      rw [← Nat.dvd_iff_mod_eq_zero, dvd_mul_iff_div_gcd hM]
    rw [← hacc]
    constructor
    · intro h u hu
      rw [h] at hu
      simp only [reset, List.mem_replicate] at hu
      rw [hu.2]
    · exact runState_reset_eq_reset hM k _ t
  apply Nat.dvd_antisymm
  · exact Function.IsPeriodicPt.minimalPeriod_dvd ((hper _).2 dvd_rfl)
  · exact (hper _).1 (Function.isPeriodicPt_minimalPeriod _ _)

/-- **The output is periodic** with the period of the state. It has no smaller positive period,
even from cycle `k` on: by `MASH.runOutput_add_eq_iff` the output is `t`-periodic from cycle `k`
on only if the accumulators are back at zero after `t` cycles, and from the reset state that
happens only at the multiples of this period (as in the proof of `MASH.minimalPeriod_reset`). -/
theorem output_add_period {M : ℕ} (hM : 0 < M) (F : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Function.Periodic (runOutput (step M) (fun _ => F) (reset k))
      (period k (M / Nat.gcd F M)) := fun n => by
  simp only [runOutput, runState_const]
  rw [← minimalPeriod_reset hM F hk, Function.iterate_add_minimalPeriod_eq]

private theorem gcd_pow_mod {L : ℕ} (k M m : ℕ) (hL : L ∣ m) :
    Nat.gcd L (M ^ k) = Nat.gcd L ((M % m) ^ k) := by
  rw [Nat.gcd_rec L, Nat.gcd_rec L ((M % m) ^ k), Nat.pow_mod, Nat.pow_mod (M % m),
    Nat.mod_mod_of_dvd _ hL]

/-- `MASH.period` for orders 1 to 4, as in Banerjee's Table 21.7 (p. 179) and #10441:
`P₁ = M`, `P₂ = 2M` for even `M`, `P₃ = M · (2 if 2 ∣ M) · (3 if 3 ∣ M)` and
`P₄ = M · (4 if 2 ∣ M) · (3 if 3 ∣ M)`. The extra factor `P / M` is the denominator of
Banerjee's sub-fractional spurs (Table 21.2, p. 171). -/
theorem period_eq {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) (M : ℕ) :
    period k M = M * (if 2 ∣ M then (if k = 4 then 4 else if 2 ≤ k then 2 else 1) else 1) *
      (if 3 ∣ M ∧ 3 ≤ k then 3 else 1) := by
  have hL : Nat.lcmUpto k ∣ 12 := by interval_cases k <;> decide +kernel
  have key : ∀ k ∈ [1, 2, 3, 4], ∀ a < 12,
      Nat.gcd (Nat.lcmUpto k) (a ^ k) =
        (if 2 ∣ a then (if k = 4 then 4 else if 2 ≤ k then 2 else 1) else 1) *
          (if 3 ∣ a ∧ 3 ≤ k then 3 else 1) := by decide +kernel
  have hk : k ∈ [1, 2, 3, 4] := by interval_cases k <;> simp
  rw [period, mul_assoc, gcd_pow_mod k M 12 hL, key k hk (M % 12) (Nat.mod_lt _ (by norm_num))]
  simp only [Nat.dvd_mod_iff (by norm_num : 2 ∣ 12), Nat.dvd_mod_iff (by norm_num : 3 ∣ 12)]

/-! ### Seeded states -/

/-- **From any seeds, the accumulators return after `MASH.period`.** For `0 < M`, a constant input
`F` and any state of order `k` whose accumulators are below `M` (registers arbitrary), the
accumulators are back at their seeds after every multiple of `MASH.period k M` cycles. -/
theorem map_acc_runState_period {M : ℕ} (hM : 0 < M) (F : ℕ) {s : List Stage}
    (hs : ∀ u ∈ s, u.acc < M) (q : ℕ) :
    (runState (step M) (fun _ => F) s (q * period s.length M)).map Stage.acc =
      s.map Stage.acc := by
  rcases Nat.eq_zero_or_pos s.length with h0 | hk
  · rw [List.length_eq_zero_iff.1 h0, runState_nil]
  refine (map_acc_runState s 1 (fun _ => F) _ hs (fun m => by simp)).trans
    (accForm_eq_self hs fun j hj => ?_)
  exact (dvd_choose_iff hM hk _).2 (dvd_mul_left _ q) j (by omega)

/-- From cycle `k` on, the output of an order-`k` machine depends only on the initial accumulators
modulo `M`, whatever their quotients by `M` or the registers. -/
private theorem runOutput_eq_of_map_acc_mod {M : ℕ} : ∀ (x : ℕ → ℕ) {s₁ s₂ : List Stage},
    s₁.map (fun u => u.acc % M) = s₂.map (fun u => u.acc % M) → ∀ n, s₁.length ≤ n →
      runOutput (step M) x s₁ n = runOutput (step M) x s₂ n
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, h, _, _ => by simp at h
  | _, _ :: _, [], h, _, _ => by simp at h
  | x, u₁ :: ss₁, u₂ :: ss₂, h, n, hn => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.length_cons] at hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have ha : ∀ m, accum M u₁.acc x (m + 1) = accum M u₂.acc x (m + 1) := fun m => by
      induction m with
      | zero =>
        simp only [accum]
        rw [Nat.add_mod, h.1, ← Nat.add_mod]
      | succ m ih =>
        change (accum M u₁.acc x (m + 1) + x (m + 1)) % M =
          (accum M u₂.acc x (m + 1) + x (m + 1)) % M
        rw [ih]
    simp only [runOutput_cons, ha, prev]
    rw [runOutput_eq_of_map_acc_mod _ h.2 (n + 1) (by omega),
      runOutput_eq_of_map_acc_mod _ h.2 n (by omega)]

/-- **From cycle `k` on, the output depends only on the accumulators.** Two states of order `k`
with the same accumulators give the same outputs from cycle `k` on, whatever their registers. -/
theorem runOutput_eq_of_map_acc {M : ℕ} (x : ℕ → ℕ) {s₁ s₂ : List Stage}
    (h : s₁.map Stage.acc = s₂.map Stage.acc) (n : ℕ) (hn : s₁.length ≤ n) :
    runOutput (step M) x s₁ n = runOutput (step M) x s₂ n :=
  runOutput_eq_of_map_acc_mod x
    (by simpa [List.map_map, Function.comp_def] using congrArg (List.map (· % M)) h) n hn

private theorem runState_eq_of_map_acc {M : ℕ} : ∀ (x : ℕ → ℕ) {s₁ s₂ : List Stage},
    s₁.map Stage.acc = s₂.map Stage.acc → ∀ n, s₁.length ≤ n →
      runState (step M) x s₁ n = runState (step M) x s₂ n
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, h, _, _ => by simp at h
  | _, _ :: _, [], h, _, _ => by simp at h
  | x, u₁ :: ss₁, u₂ :: ss₂, h, n, hn => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.length_cons] at hn
    rw [runState_cons, runState_cons, h.1, runState_eq_of_map_acc _ h.2 n (by omega)]
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [prev]
    rw [runOutput_eq_of_map_acc _ h.2 n (by omega)]

/-- **Output range with arbitrary registers.** For order `k + 1`, inputs `x n ≤ M` and
accumulators below `M`, every output from cycle `k + 1` on lies in `[1 − 2^k, 2^k]`, whatever the
registers hold. (Before that, a register can push the output out: the last register enters the
output up to cycle `k`.) -/
theorem output_mem_Icc_of_le {M : ℕ} {x : ℕ → ℕ} (hx : ∀ n, x n ≤ M) {k : ℕ} {s : List Stage}
    (hk : s.length = k + 1) (hacc : ∀ t ∈ s, t.acc < M) {n : ℕ} (hn : k + 1 ≤ n) :
    runOutput (step M) x s n ∈ Set.Icc (1 - 2 ^ k : ℤ) (2 ^ k) := by
  have hmap : s.map Stage.acc = (s.map fun u => (⟨u.acc, 0⟩ : Stage)).map Stage.acc := by
    simp [Function.comp_def]
  rw [runOutput_eq_of_map_acc x hmap n (by omega)]
  refine output_mem_Icc hx (by simpa using hk) ?_ ?_ n
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hacc u hu
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    rfl

/-- **From any seed, the period divides `MASH.period`.** For `0 < M`, a constant input `F` and any
state of order `k` with accumulators below `M` (registers arbitrary), the run is periodic from
cycle `k` on, and its minimal period divides `MASH.period k M`. -/
theorem minimalPeriod_runState_dvd {M : ℕ} (hM : 0 < M) (F : ℕ) {s : List Stage}
    (hs : ∀ u ∈ s, u.acc < M) {n : ℕ} (hn : s.length ≤ n) :
    Function.minimalPeriod (fun s => (step M F s).2) (runState (step M) (fun _ => F) s n) ∣
      period s.length M := by
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  have h := map_acc_runState_period hM F hs 1
  rw [one_mul] at h
  have e : (fun s => (step M F s).2)^[period s.length M] (runState (step M) (fun _ => F) s n) =
      runState (step M) (fun _ => F) s (n + period s.length M) := by
    rw [runState_const, runState_const, add_comm n, Function.iterate_add_apply]
  change (fun s => (step M F s).2)^[period s.length M] (runState (step M) (fun _ => F) s n) = _
  rw [e, runState_add]
  exact runState_eq_of_map_acc _ h n (by rwa [length_runState])

/-- The period for a power-of-two modulus: `MASH.period k (2^n) = 2^(n + ⌊log₂ k⌋)`. -/
private theorem period_two_pow {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    period k (2 ^ n) = 2 ^ (n + Nat.log 2 k) := by
  have h2 : (2 ^ n).factorization 2 = n := Nat.factorization_pow_self Nat.prime_two
  refine Nat.dvd_antisymm ((period_dvd_iff (by positivity) hk).2 fun p hp hpM => ?_) ?_
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpM)
    rw [h2]
  · have := (period_dvd_iff (M := 2 ^ n) (by positivity) hk).1 dvd_rfl 2 Nat.prime_two
      (dvd_pow_self 2 (by omega))
    rwa [h2] at this

/-- `C(t + 1, 2) · 2 = (t + 1) t`. -/
private theorem choose_two_mul (t : ℕ) : (t + 1).choose 2 * 2 = (t + 1) * t := by
  have := Nat.add_one_mul_choose_eq t 1
  simp only [Nat.choose_one_right] at this
  linarith

/-- The binomial at an even time: `C(2c + 1, 2) = (2c + 1) c`. -/
private theorem choose_two_even (c : ℕ) : (2 * c + 1).choose 2 = (2 * c + 1) * c := by
  apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2)
  rw [choose_two_mul]
  ring

/-- The 2-adic core of the odd-seed theorem. -/
private theorem two_pow_dvd_of_odd {n F σ₁ σ₂ t : ℕ} (hn : 1 ≤ n) (hodd : Odd σ₁)
    (h1 : 2 ^ n ∣ F * t) (h2 : 2 ^ n ∣ σ₁ * t + F * (t + 1).choose 2)
    (h3 : 2 ^ n ∣ σ₂ * t + σ₁ * (t + 1).choose 2 + F * (t + 2).choose 3) :
    2 ^ (n + 1) ∣ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact dvd_zero _
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' 2 (by norm_num)
  have huodd : Odd u := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hu)
  by_contra hcon
  have ha : a ≤ n := by
    by_contra ha
    exact hcon (Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) _)
  -- `u` is odd, so `2^(n - a) ∣ F`
  have hF : 2 ^ (n - a) ∣ F := by
    refine (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hu)
      ).dvd_of_dvd_mul_right (Nat.dvd_of_mul_dvd_mul_right (pow_pos two_pos a) ?_)
    rw [← pow_add, Nat.sub_add_cancel ha]
    convert h1 using 1
    ring
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · -- `t` odd: `2^n ∣ F`, so `2^n ∣ σ₁ t`, impossible.
    simp only [pow_zero, one_mul, Nat.sub_zero] at h2 hF
    have h4 : 2 ∣ σ₁ * u := (dvd_pow_self 2 (by omega)).trans
      ((Nat.dvd_add_left (Dvd.dvd.mul_right hF _)).1 h2)
    exact (Nat.not_even_iff_odd.2 (hodd.mul huodd)) (even_iff_two_dvd.2 h4)
  · -- `C(t + 1, 2) = (t + 1) 2^b u` and `2^(b+1) ∣ C(t + 2, 3)`, so `2^(b+1) ∣ σ₁ C(t + 1, 2)`.
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    have hC2 : (2 ^ (b + 1) * u + 1).choose 2 = (2 ^ (b + 1) * u + 1) * (2 ^ b * u) := by
      rw [show 2 ^ (b + 1) * u = 2 * (2 ^ b * u) by ring, choose_two_even]
    have hC3 : 2 ^ (b + 1) ∣ (2 ^ (b + 1) * u + 2).choose 3 := by
      refine (Nat.Coprime.pow_left _ (by norm_num : Nat.Coprime 2 3)).dvd_of_dvd_mul_right ?_
      rw [← Nat.add_one_mul_choose_eq, hC2]
      exact Dvd.intro ((2 ^ b * u + 1) * (2 ^ (b + 1) * u + 1) * u) (by ring)
    have h7 : 2 ^ (b + 1) ∣ σ₂ * (2 ^ (b + 1) * u) + σ₁ * (2 ^ (b + 1) * u + 1).choose 2 :=
      (Nat.pow_dvd_pow 2 ha).trans ((Nat.dvd_add_left (by
        rw [show n = n - (b + 1) + (b + 1) by omega, pow_add]; exact Nat.mul_dvd_mul hF hC3)).1 h3)
    have h8 := (Nat.dvd_add_right (Dvd.dvd.mul_left (Dvd.intro u rfl) σ₂)).1 h7
    rw [hC2, show σ₁ * ((2 ^ (b + 1) * u + 1) * (2 ^ b * u)) =
      2 ^ b * (σ₁ * (2 ^ (b + 1) * u + 1) * u) by ring, pow_succ,
      Nat.mul_dvd_mul_iff_left (pow_pos two_pos _)] at h8
    have hodd2 : Odd (2 ^ (b + 1) * u + 1) := ⟨2 ^ b * u, by ring⟩
    exact (Nat.not_even_iff_odd.2 ((hodd.mul hodd2).mul huodd)) (even_iff_two_dvd.2 h8)

/-- **An odd seed in the first stage gives the exact accumulator return period `2^(n+1)`.** For
the third-order MASH with modulus `2^n`, any constant input `F`, any seeds below `2^n` with the
first one odd, and any registers, the accumulators are back at their seeds exactly at the
multiples of `2^(n+1)`, the largest possible period (`MASH.period 3 (2^n) = 2^(n+1)`), whatever
the input. Motivated by Hosseini and Kennedy, Table I and the text below it, p. 2629, for the
conventional MASH 1-1-1 (proved in their reference [13], p. 2631); their sequence length is the
period of the output, which `MASH.runOutput_add_eq_iff` shows to be the same from cycle 3 on. -/
theorem map_acc_runState_eq_iff_of_odd {n : ℕ} (F : ℕ) {u₁ u₂ u₃ : Stage}
    (h₁ : u₁.acc < 2 ^ n) (h₂ : u₂.acc < 2 ^ n) (h₃ : u₃.acc < 2 ^ n) (hodd : Odd u₁.acc)
    (t : ℕ) :
    (runState (step (2 ^ n)) (fun _ => F) [u₁, u₂, u₃] t).map Stage.acc =
        [u₁.acc, u₂.acc, u₃.acc] ↔ 2 ^ (n + 1) ∣ t := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have h0 : u₁.acc = 0 := by simpa using h₁
      simp [h0] at hodd
    · exact h
  have hs : ∀ u ∈ [u₁, u₂, u₃], u.acc < 2 ^ n := by simp [h₁, h₂, h₃]
  constructor
  · intro h
    rw [map_acc_runState _ 1 (fun _ => F) _ hs (fun m => by simp)] at h
    simp only [accForm, consF, Finset.sum_range_succ, Finset.sum_range_zero, List.cons.injEq,
      zero_add, Nat.add_zero, Nat.choose_one_right, and_true] at h
    exact two_pow_dvd_of_odd hn hodd (dvd_of_add_mod_eq h₁ h.1) (dvd_of_add_mod_eq h₂ h.2.1)
      (dvd_of_add_mod_eq h₃ h.2.2)
  · rintro ⟨q, rfl⟩
    have := map_acc_runState_period (M := 2 ^ n) (by positivity) F hs q
    rw [show [u₁, u₂, u₃].length = 3 from rfl, period_two_pow (by norm_num) hn,
      show Nat.log 2 3 = 1 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)] at this
    rw [mul_comm]
    simpa using this


/-! ### Odd seeds at other orders -/

/-- The accumulators of the first stages of a run are those of the run of the first stages. -/
private theorem take_map_acc_runState {M : ℕ} : ∀ (x : ℕ → ℕ) (s s' : List Stage) (t : ℕ),
    ((runState (step M) x (s ++ s') t).map Stage.acc).take s.length =
      (runState (step M) x s t).map Stage.acc
  | _, [], _, _ => by simp [runState_nil]
  | x, u :: s, s', t => by
    rw [List.cons_append, runState_cons, runState_cons, List.map_cons, List.map_cons,
      List.length_cons, List.take_succ_cons, take_map_acc_runState _ s s' t]

/-- **Order 1: the period does not depend on the seed.** For a single accumulator with seed
below `M`, the accumulator is back at its seed exactly at the multiples of `M / gcd F M`; an odd
seed does not help. -/
theorem map_acc_runState_eq_iff_order_one {M : ℕ} (F : ℕ) {u : Stage} (hu : u.acc < M) (t : ℕ) :
    (runState (step M) (fun _ => F) [u] t).map Stage.acc = [u.acc] ↔ M / Nat.gcd F M ∣ t := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hu
  rw [runState_cons, runState_nil]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  rw [accum_eq hu, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm t F,
    ← dvd_mul_iff_div_gcd hM]
  refine ⟨dvd_of_add_mod_eq hu, ?_⟩
  rintro ⟨c, hc⟩
  rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]

/-- The 2-adic core at order 2: twice the second congruence is `2 σ₁ t + F t (t + 1)`, and the
first one removes `F t (t + 1)`. -/
private theorem two_pow_dvd_of_odd_two {n F σ₁ t : ℕ} (hodd : Odd σ₁)
    (h1 : 2 ^ n ∣ F * t) (h2 : 2 ^ n ∣ σ₁ * t + F * (t + 1).choose 2) : 2 ^ (n - 1) ∣ t := by
  rcases n with _ | m
  · simp
  rw [Nat.add_sub_cancel]
  have h3 : 2 ^ (m + 1) ∣ 2 * (σ₁ * t) + F * t * (t + 1) := by
    have := Dvd.dvd.mul_left h2 2
    rwa [show 2 * (σ₁ * t + F * (t + 1).choose 2) = 2 * (σ₁ * t) + F * ((t + 1).choose 2 * 2) by
      ring, choose_two_mul, show F * ((t + 1) * t) = F * t * (t + 1) by ring] at this
  have h4 := (Nat.dvd_add_left (Dvd.dvd.mul_right h1 _)).1 h3
  rw [pow_succ', Nat.mul_dvd_mul_iff_left two_pos] at h4
  exact (Nat.Coprime.pow_left m (Nat.coprime_two_left.2 hodd)).dvd_of_dvd_mul_left h4

/-- A return after at least one cycle puts every seed below `M`. -/
private theorem acc_lt_of_return {M : ℕ} (hM : 0 < M) (x : ℕ → ℕ) {s : List Stage} {t : ℕ}
    (ht : t ≠ 0) (h : (runState (step M) x s t).map Stage.acc = s.map Stage.acc) :
    ∀ u ∈ s, u.acc < M := by
  intro u hu
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht
  obtain ⟨v, hv, hvu⟩ := List.mem_map.1 (h ▸ List.mem_map_of_mem hu : u.acc ∈ _)
  exact hvu ▸ step_acc_lt hM _ _ v (by rwa [runState_succ] at hv)

/-- The two accumulators of a seeded second-order run, in closed form. -/
private theorem acc_two {M F : ℕ} {u₁ u₂ : Stage} (h₁ : u₁.acc < M) (h₂ : u₂.acc < M) (t : ℕ) :
    (runState (step M) (fun _ => F) [u₁, u₂] t).map Stage.acc =
      [(u₁.acc + F * t) % M, (u₂.acc + (u₁.acc * t + F * (t + 1).choose 2)) % M] := by
  rw [map_acc_runState _ 1 (fun _ => F) _ (by simp [h₁, h₂]) (fun m => by simp)]
  simp [accForm, consF, Finset.sum_range_succ]

/-- **Order 2: an odd seed does not force the maximal accumulator return period.** For the
second-order MASH with modulus `2^n`, an odd first seed only guarantees a return period of at
least `2^(n-1)`: every return of the accumulators to their seeds is at a multiple of `2^(n-1)`,
and they return at every multiple of `2^(n+1)` (`MASH.map_acc_runState_period`). The upper
bound is attained for every `n ≥ 1` (`MASH.map_acc_runState_eq_iff_order_two_odd`) and the lower
bound for every `n ≥ 2` (`MASH.map_acc_runState_eq_iff_order_two_two`), matching the order-2
row of Hosseini and Kennedy's Table I (p. 2629), whose sequence lengths are output periods
(the same from cycle 2 on, by `MASH.runOutput_add_eq_iff`, for seeds below `2^n`). For `n = 1`
the shortest return is after 2 cycles, not the table's `2^(n-1) = 1`. -/
theorem two_pow_dvd_of_map_acc_runState_order_two {n : ℕ} (F : ℕ) {u₁ u₂ : Stage}
    (hodd : Odd u₁.acc) {t : ℕ}
    (h : (runState (step (2 ^ n)) (fun _ => F) [u₁, u₂] t).map Stage.acc = [u₁.acc, u₂.acc]) :
    2 ^ (n - 1) ∣ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact dvd_zero _
  have hs := acc_lt_of_return (pow_pos two_pos n) _ ht.ne' h
  have h₁ := hs u₁ (by simp)
  have h₂ := hs u₂ (by simp)
  rw [acc_two h₁ h₂] at h
  simp only [List.cons.injEq, and_true] at h
  exact two_pow_dvd_of_odd_two hodd (dvd_of_add_mod_eq h₁ h.1) (dvd_of_add_mod_eq h₂ h.2)

/-- The minimum of the order-2 row is attained as a return period: with input `2` and seeds
`(1, 0)`, the accumulators of the second-order MASH with modulus `2^n` (`n ≥ 2`) return exactly
at the multiples of `2^(n-1)`, a quarter of the maximal period `2^(n+1)`. -/
theorem map_acc_runState_eq_iff_order_two_two {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    (runState (step (2 ^ n)) (fun _ => 2) [⟨1, 0⟩, ⟨0, 0⟩] t).map Stage.acc = [1, 0] ↔
      2 ^ (n - 1) ∣ t := by
  have h1 : (1 : ℕ) < 2 ^ n := Nat.one_lt_two_pow (by omega)
  constructor
  · exact two_pow_dvd_of_map_acc_runState_order_two 2 (by decide)
  · rintro ⟨w, rfl⟩
    rw [acc_two h1 (pow_pos (by norm_num) _)]
    have e2 := choose_two_mul (2 ^ (n - 1) * w)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    simp only [show m + 2 - 1 = m + 1 by omega] at e2 ⊢
    -- `2 t ≡ 0` and `t + 2 C(t + 1, 2) = t (t + 2) ≡ 0` modulo `2^(m+2)`.
    have k1 : 2 * (2 ^ (m + 1) * w) = 2 ^ (m + 2) * w := by ring
    have k2 : 1 * (2 ^ (m + 1) * w) + 2 * (2 ^ (m + 1) * w + 1).choose 2 =
        2 ^ (m + 2) * (w * (2 ^ m * w + 1)) := by
      rw [mul_comm 2, e2]; ring
    rw [k1, k2, Nat.add_mul_mod_self_left, zero_add, Nat.mul_mod_right, Nat.mod_eq_of_lt h1]

/-- The maximum of the order-2 row as a return period: with an odd input, the accumulators of the
second-order MASH with modulus `2^n` return exactly at the multiples of the maximal period
`2^(n+1)`, from every seed. -/
theorem map_acc_runState_eq_iff_order_two_odd {n F : ℕ} (hn : 1 ≤ n) (hF : Odd F)
    {u₁ u₂ : Stage} (h₁ : u₁.acc < 2 ^ n) (h₂ : u₂.acc < 2 ^ n) (t : ℕ) :
    (runState (step (2 ^ n)) (fun _ => F) [u₁, u₂] t).map Stage.acc = [u₁.acc, u₂.acc] ↔
      2 ^ (n + 1) ∣ t := by
  have hP : period 2 (2 ^ n) = 2 ^ (n + 1) := by
    rw [period_two_pow (by norm_num) hn,
      show Nat.log 2 2 = 1 from Nat.log_eq_of_pow_le_of_lt_pow (by norm_num) (by norm_num)]
  constructor
  · intro h
    rw [acc_two h₁ h₂] at h
    simp only [List.cons.injEq, and_true] at h
    have hFc : Nat.Coprime (2 ^ n) F := Nat.Coprime.pow_left n (Nat.coprime_two_left.2 hF)
    -- `2^n ∣ t`, then `2^n ∣ C(t + 1, 2)`: the criterion `dvd_choose_iff` at order 2
    have d1 : 2 ^ n ∣ t := hFc.dvd_of_dvd_mul_left (dvd_of_add_mod_eq h₁ h.1)
    have d2 : 2 ^ n ∣ (t + 1).choose 2 := hFc.dvd_of_dvd_mul_left
      ((Nat.dvd_add_right (Dvd.dvd.mul_left d1 _)).1 (dvd_of_add_mod_eq h₂ h.2))
    rw [← hP]
    refine (dvd_choose_iff (M := 2 ^ n) (by positivity) (by norm_num) t).1 fun i hi => ?_
    interval_cases i
    · simpa using d1
    · simpa using d2
  · rintro ⟨q, rfl⟩
    have := map_acc_runState_period (M := 2 ^ n) (by positivity) F
      (s := [u₁, u₂]) (by simp [h₁, h₂]) q
    rw [show [u₁, u₂].length = 2 from rfl, hP] at this
    rw [mul_comm]
    simpa using this

/-- Orders `≥ 3`: with an odd first seed, every return of the accumulators to their seeds is at a
multiple of `2^(n+1)`, because the first three stages are a third-order MASH on their own
(`MASH.map_acc_runState_eq_iff_of_odd`). The start of `MASH.map_acc_runState_eq_iff_of_odd_seed`. -/
private theorem two_pow_succ_dvd_of_odd {n F : ℕ} {u₁ u₂ u₃ : Stage} {rest : List Stage}
    (hodd : Odd u₁.acc) {t : ℕ}
    (h : (runState (step (2 ^ n)) (fun _ => F) (u₁ :: u₂ :: u₃ :: rest) t).map
        Stage.acc = (u₁ :: u₂ :: u₃ :: rest).map Stage.acc) :
    2 ^ (n + 1) ∣ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact dvd_zero _
  have hs := acc_lt_of_return (pow_pos two_pos n) _ ht.ne' h
  have h₁ := hs u₁ (by simp)
  have h₂ := hs u₂ (by simp)
  have h₃ := hs u₃ (by simp)
  have := take_map_acc_runState (M := 2 ^ n) (fun _ => F) [u₁, u₂, u₃] rest t
  rw [show [u₁, u₂, u₃] ++ rest = u₁ :: u₂ :: u₃ :: rest from rfl, h] at this
  exact (map_acc_runState_eq_iff_of_odd F h₁ h₂ h₃ hodd t).1 (by simpa using this.symm)

/-! ### Odd seeds at every order -/

/-- The coefficients that stage `i` of `accForm` sees: the coefficients `f` of the input pushed
through the seeds of the first `i` stages (`consF`). -/
private def chainF (f : ℕ → ℕ) : List Stage → ℕ → ℕ → ℕ
  | _, 0 => f
  | [], _ + 1 => f
  | u :: ss, i + 1 => chainF (consF u.acc f) ss i

/-- Past the seeds, the coefficients of stage `i` are those of the input, shifted by `i`. -/
private theorem chainF_add (f : ℕ → ℕ) : ∀ (s : List Stage) (i j : ℕ), i ≤ s.length →
    chainF f s i (j + i) = f j
  | s, 0, _, _ => by cases s <;> rfl
  | [], _ + 1, _, h => by simp at h
  | u :: ss, i + 1, j, h => by
    rw [chainF, show j + (i + 1) = j + 1 + i by omega,
      chainF_add _ ss i (j + 1) (by simp at h; omega)]
    rfl

/-- The coefficient of stage `i + 1` just below the input's is the first seed. -/
private theorem chainF_first (f : ℕ → ℕ) (u : Stage) (ss : List Stage) {i : ℕ}
    (h : i ≤ ss.length) : chainF f (u :: ss) (i + 1) i = u.acc := by
  have := chainF_add (consF u.acc f) ss i 0 h
  rw [zero_add] at this
  rw [chainF, this]
  rfl

/-- The closed form is back at the seeds iff the sum that each stage adds is divisible by `M`. -/
private theorem accForm_eq_self_iff {M t : ℕ} : ∀ {s : List Stage} {L : ℕ} {f : ℕ → ℕ},
    (∀ u ∈ s, u.acc < M) → (accForm M t L f s = s.map Stage.acc ↔
      ∀ i < s.length, M ∣ ∑ j ∈ Finset.range (L + i), chainF f s i j * (t + j).choose (j + 1))
  | [], _, _, _ => by simp [accForm]
  | u :: ss, L, f, hs => by
    simp only [List.mem_cons, forall_eq_or_imp] at hs
    have hL : ∀ i, L + 1 + i = L + (i + 1) := fun i => by omega
    rw [accForm, List.map_cons, List.cons.injEq, accForm_eq_self_iff hs.2, List.length_cons]
    simp only [hL]
    constructor
    · rintro ⟨h0, h⟩ i hi
      cases i with
      | zero => simpa [chainF] using dvd_of_add_mod_eq hs.1 h0
      | succ i => simpa [chainF] using h i (by omega)
    · intro h
      refine ⟨?_, fun i hi => by simpa [chainF] using h (i + 1) (by omega)⟩
      obtain ⟨c, hc⟩ := h 0 (by omega)
      simp only [chainF, Nat.add_zero] at hc
      rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs.1]

/-- `C(t + r, r)` is odd when `r < 2^c ∣ t` (Lucas's theorem, one binary digit at a time). -/
private theorem choose_add_mod_two {c t r : ℕ} (ht : 2 ^ c ∣ t) (hr : r < 2 ^ c) :
    (t + r).choose r % 2 = 1 := by
  induction c generalizing t r with
  | zero => obtain rfl : r = 0 := by simpa using hr
            simp
  | succ c ih =>
    obtain ⟨t', rfl⟩ : 2 ∣ t := (dvd_pow_self 2 (by omega)).trans ht
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 * t' + r) (k := r)
    have e1 : (2 * t' + r) % 2 = r % 2 := by omega
    have e2 : (2 * t' + r) / 2 = t' + r / 2 := by omega
    rw [e1, e2, Nat.choose_self, one_mul] at h
    rw [h, ih (Nat.dvd_of_mul_dvd_mul_left two_pos (by rwa [← pow_succ']))
      (by rw [pow_succ] at hr; omega)]

/-- With `r + 1 = 2^c` and `t = 2^a w`, `w` odd, `c ≤ a`: `C(t + r, r + 1) = 2^(a − c)` times an odd
number. -/
private theorem choose_eq_two_pow_mul_odd {a c r w : ℕ} (hr : r + 1 = 2 ^ c) (hca : c ≤ a)
    (hw : Odd w) : ∃ v, Odd v ∧ (2 ^ a * w + r).choose (r + 1) = 2 ^ (a - c) * v := by
  have hodd : Odd ((2 ^ a * w + r).choose r) := Nat.odd_iff.2 (choose_add_mod_two
    (Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 hca) w) (by omega))
  refine ⟨(2 ^ a * w + r).choose r * w, hodd.mul hw, ?_⟩
  have e := Nat.choose_succ_right_eq (2 ^ a * w + r) r
  rw [Nat.add_sub_cancel] at e
  apply Nat.eq_of_mul_eq_mul_right (show 0 < r + 1 by omega)
  rw [e, hr]
  generalize (2 ^ a * w + r).choose r = B
  rw [show 2 ^ a = 2 ^ (a - c) * 2 ^ c by rw [← pow_add, Nat.sub_add_cancel hca]]
  ring

/-- With `r + 1 = 2^c` and `2^(m + c) ∣ t`: `2^m ∣ C(t + r, r + 1)`. -/
private theorem two_pow_dvd_choose_of_dvd {m c r t : ℕ} (hr : r + 1 = 2 ^ c)
    (ht : 2 ^ (m + c) ∣ t) : 2 ^ m ∣ (t + r).choose (r + 1) := by
  have e := Nat.choose_succ_right_eq (t + r) r
  rw [Nat.add_sub_cancel] at e
  refine Nat.dvd_of_mul_dvd_mul_right (show 0 < r + 1 by omega) ?_
  rw [e, hr, ← pow_add]
  exact Dvd.dvd.mul_left ht _

/-- With `r + 1 = 2^c`, `c ≥ 1` and `2^n ∣ t`: `2^n ∣ C(t + r + 1, r + 2)`. -/
private theorem two_pow_dvd_choose_succ {n c r t : ℕ} (hc : 1 ≤ c) (hr : r + 1 = 2 ^ c)
    (ht : 2 ^ n ∣ t) : 2 ^ n ∣ (t + (r + 1)).choose (r + 1 + 1) := by
  have e := Nat.choose_succ_right_eq (t + (r + 1)) (r + 1)
  rw [Nat.add_sub_cancel] at e
  have hodd : Odd (r + 1 + 1) := by
    rw [hr]; exact (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one
  refine (Nat.Coprime.pow_left n (Nat.coprime_two_left.2 hodd)).dvd_of_dvd_mul_right ?_
  rw [e]
  exact Dvd.dvd.mul_left ht _

/-- The binomials of the stages below `r`: if `2^(n + ⌊log₂ r⌋) ∣ t`, then `2^n ∣ C(t + j, j + 1)`
for `j < r` (`MASH.dvd_choose_iff`). -/
private theorem two_pow_dvd_choose_of_lt {n r t j : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (ht : 2 ^ (n + Nat.log 2 r) ∣ t) (hj : j < r) : 2 ^ n ∣ (t + j).choose (j + 1) :=
  (dvd_choose_iff (M := 2 ^ n) (by positivity) hr t).2 (by rwa [period_two_pow hr hn]) j hj

/-- `⌊log₂ r⌋ = c − 1` for `r + 1 = 2^c`, `c ≥ 1`. -/
private theorem log_of_succ_eq_two_pow {c r : ℕ} (hc : 1 ≤ c) (hr : r + 1 = 2 ^ c) :
    Nat.log 2 r = c - 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
  have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  rw [pow_succ] at hr
  rw [Nat.add_sub_cancel]
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)

/-- The failing stage: for `t = 2^a w` with `w` odd, `n + 1 ≤ a` and `r + 1 = 2^(a + 1 − n)`, a
stage sum `Σ_{j ≤ r} g j · C(t + j, j + 1) + E` with `g r` odd and `2^n ∣ E` is not divisible by
`2^n`: the terms below `r` are, and `C(t + r, r + 1)` is `2^(n − 1)` times an odd number. -/
private theorem not_dvd_stage_sum {n a w r : ℕ} (hn : 1 ≤ n) (hw : Odd w) (ha : n + 1 ≤ a)
    (hrc : r + 1 = 2 ^ (a + 1 - n)) (g : ℕ → ℕ) (hg : Odd (g r)) {E : ℕ} (hE : 2 ^ n ∣ E) :
    ¬ 2 ^ n ∣ ∑ j ∈ Finset.range (r + 1), g j * (2 ^ a * w + j).choose (j + 1) + E := by
  intro hd
  obtain ⟨v, hv, hB⟩ := choose_eq_two_pow_mul_odd (a := a) (w := w) hrc (by omega) hw
  rw [show a - (a + 1 - n) = n - 1 by omega] at hB
  have hr1 : 1 ≤ r := by
    have : 2 ≤ 2 ^ (a + 1 - n) := Nat.le_self_pow (by omega) 2
    omega
  have hlow : 2 ^ n ∣ ∑ j ∈ Finset.range r, g j * (2 ^ a * w + j).choose (j + 1) :=
    Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (two_pow_dvd_choose_of_lt hn hr1
      (by rw [log_of_succ_eq_two_pow (by omega) hrc, show n + (a + 1 - n - 1) = a by omega]
          exact Dvd.intro w rfl) (Finset.mem_range.1 hj)) _
  rw [Finset.sum_range_succ, hB, add_assoc] at hd
  have hd' := (Nat.dvd_add_left hE).1 ((Nat.dvd_add_right hlow).1 hd)
  rw [show g r * (2 ^ (n - 1) * v) = 2 ^ (n - 1) * (g r * v) by ring] at hd'
  have hd'' : 2 ^ (n - 1) * 2 ∣ 2 ^ (n - 1) * (g r * v) := by
    rwa [← pow_succ, Nat.sub_add_cancel hn]
  rw [Nat.mul_dvd_mul_iff_left (by positivity)] at hd''
  exact (Nat.not_even_iff_odd.2 (hg.mul hv)) (even_iff_two_dvd.2 hd'')

/-- With an even input, every stage condition holds at the multiples of
`2^(n + ⌊log₂ (k − 1)⌋)`: every binomial is divisible except, when `k` is a power of 2, the top one
of the last stage, `C(t + k − 1, k)`, which is divisible by `2^(n − 1)` and multiplied by `F`. -/
private theorem dvd_stage_sum_of_even {n F k t : ℕ} (hn : 1 ≤ n) (hF : Even F)
    (g : ℕ → ℕ → ℕ) (hg : ∀ i ≤ k, g i i = F) (h : 2 ^ (n + Nat.log 2 k) ∣ t) {i : ℕ}
    (hi : i < k + 1) : 2 ^ n ∣ ∑ j ∈ Finset.range (1 + i), g i j * (t + j).choose (j + 1) := by
  set e := Nat.log 2 k
  have hlt : k < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  obtain ⟨r, hr1⟩ : ∃ r, r + 1 = 2 ^ (e + 1) :=
    ⟨2 ^ (e + 1) - 1, Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have hr0 : 1 ≤ r := by
    have : 2 ≤ 2 ^ (e + 1) := Nat.le_self_pow (by omega) 2
    omega
  refine Finset.dvd_sum fun j hj => ?_
  rw [Finset.mem_range] at hj
  by_cases hjr : j < r
  · refine Dvd.dvd.mul_left (two_pow_dvd_choose_of_lt hn hr0 ?_ hjr) _
    rwa [log_of_succ_eq_two_pow (by omega) hr1, Nat.add_sub_cancel]
  · have hjr : j = r := by omega
    have hir : i = r := by omega
    rw [hjr, hir, hg r (by omega)]
    obtain ⟨F', rfl⟩ := hF.two_dvd
    rw [show n = n - 1 + 1 by omega, pow_succ', mul_assoc]
    refine Nat.mul_dvd_mul_left 2 (Dvd.dvd.mul_left (two_pow_dvd_choose_of_dvd hr1 ?_) _)
    rwa [show n - 1 + (e + 1) = n + e by omega]

/-- **Odd seeds at every order `k ≥ 3`.** For the MASH 1-1-…-1 of order `k ≥ 3` with modulus
`2^n`, a constant input `F`, seeds below `2^n` with the first one odd, and any registers, the
accumulators are back at their seeds exactly at the multiples of `2^(n + ⌊log₂ k⌋)` if `F` is
odd, and of `2^(n + ⌊log₂ (k − 1)⌋)` if `F` is even. So the return period is the bound
`MASH.period k (2^n)` for odd `F` and `MASH.period (k − 1) (2^n)` for even `F`: `2^(n+1)` at
order 3, `2^(n+1)` or `2^(n+2)` at order 4, `2^(n+2)` at orders 5 to 7, `2^(n+2)` or `2^(n+3)`
at order 8, and so on; the input's parity matters only at the orders that are powers of 2.
Orders 3 to 5 are the rows of Hosseini and Kennedy's Table I (p. 2629), whose sequence lengths
are output periods; `MASH.runOutput_add_eq_iff_of_odd_seed` states the corresponding output
periods for `MASH.step` (#10810). -/
theorem map_acc_runState_eq_iff_of_odd_seed {n F : ℕ} {u : Stage} {ss : List Stage}
    (hk : 2 ≤ ss.length) (hs : ∀ v ∈ u :: ss, v.acc < 2 ^ n) (hodd : Odd u.acc) (t : ℕ) :
    (runState (step (2 ^ n)) (fun _ => F) (u :: ss) t).map Stage.acc = (u :: ss).map Stage.acc ↔
      2 ^ (n + Nat.log 2 (if Odd F then ss.length + 1 else ss.length)) ∣ t := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have h0 : u.acc = 0 := by simpa using hs u (by simp)
      simp [h0] at hodd
    · exact h
  rw [map_acc_runState _ 1 (fun _ => F) _ hs (fun m => by simp), accForm_eq_self_iff hs,
    List.length_cons]
  -- the coefficients of stage `i` at `i - 1` and `i`
  have hF : ∀ i ≤ ss.length, chainF (fun _ => F) (u :: ss) i i = F := fun i hi => by
    simpa using chainF_add (fun _ => F) (u :: ss) i 0 (by simp; omega)
  have hσ : ∀ i ≤ ss.length, chainF (fun _ => F) (u :: ss) (i + 1) i = u.acc :=
    fun i hi => chainF_first _ u ss hi
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact dvd_zero _
    -- `2^(n+1) ∣ t` from the first three stages
    have h3 : 2 ^ (n + 1) ∣ t := by
      obtain ⟨u₂, u₃, rest, rfl⟩ : ∃ u₂ u₃ rest, ss = u₂ :: u₃ :: rest := by
        match ss, hk with
        | u₂ :: u₃ :: rest, _ => exact ⟨u₂, u₃, rest, rfl⟩
      exact two_pow_succ_dvd_of_odd (u₂ := u₂) (u₃ := u₃) (rest := rest) (F := F) hodd
        ((map_acc_runState _ 1 (fun _ => F) _ hs (fun m => by simp)).trans
          ((accForm_eq_self_iff hs).2 (by simpa using h)))
    obtain ⟨a, w, hw, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' 2 (by norm_num)
    have hwodd : Odd w := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hw)
    have ha : n + 1 ≤ a := (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1
      ((Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hwodd)).dvd_of_dvd_mul_right h3)
    obtain ⟨r, hrc⟩ : ∃ r, r + 1 = 2 ^ (a + 1 - n) :=
      ⟨_, Nat.sub_add_cancel Nat.one_le_two_pow⟩
    -- the stage `r + 1` fails (its seed term), so it does not exist
    have hkc : ss.length < r + 1 := by
      by_contra hlt
      have hst := h (r + 1) (by omega)
      rw [show 1 + (r + 1) = r + 1 + 1 by omega, Finset.sum_range_succ, hF _ (by omega)] at hst
      exact not_dvd_stage_sum hn hwodd ha hrc _ (by rwa [hσ _ (by omega)])
        (Dvd.dvd.mul_left (two_pow_dvd_choose_succ (by omega) hrc
          (Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (show n ≤ a by omega)) w)) F) hst
    have hlog : ∀ m, m < r + 1 → 2 ^ (n + Nat.log 2 m) ∣ 2 ^ a * w :=
      fun m hm => Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · simp; omega
        · have := Nat.log_lt_of_lt_pow hm0.ne' (hrc ▸ hm); omega)) w
    split_ifs with hFo
    · -- odd input: the stage `r` fails (its input term) unless `k < r + 1`
      refine hlog _ (lt_of_le_of_ne (by omega) fun hkeq => ?_)
      have hst := h r (by omega)
      rw [add_comm 1 r, ← add_zero (Finset.sum _ _)] at hst
      exact not_dvd_stage_sum hn hwodd ha hrc _ (by rwa [hF _ (by omega)]) (dvd_zero _) hst
    · exact hlog _ (by omega)
  · intro h i hi
    split_ifs at h with hFo
    · exact Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (two_pow_dvd_choose_of_lt hn
        (by omega) h (by simp at hj; omega)) _
    · exact dvd_stage_sum_of_even hn (Nat.not_odd_iff_even.1 hFo) _ hF h hi

/-! ### Output periods from any state -/

/-- A bounded sequence whose differences are `t`-periodic from `N` on is itself `t`-periodic from
`N` on: otherwise it would drift by the same nonzero amount every `t` cycles. -/
private theorem add_eq_of_bounded {u : ℕ → ℤ} {B : ℤ} {N t : ℕ} (hb : ∀ n, N ≤ n → |u n| ≤ B)
    (hd : ∀ n, N ≤ n → u (n + 1 + t) - u (n + t) = u (n + 1) - u n) :
    ∀ n, N ≤ n → u (n + t) = u n := by
  set c := u (N + t) - u N
  have hv : ∀ n, N ≤ n → u (n + t) - u n = c := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => linarith [hd n hn]
  have hm : ∀ m : ℕ, u (N + m * t) = u N + m * c := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have := hv (N + m * t) (by omega)
      rw [show N + (m + 1) * t = N + m * t + t by ring]
      push_cast
      linarith
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hb N le_rfl)
  have h0 : c = 0 := by
    by_contra hne
    have h1 := hb (N + (2 * B.toNat + 1) * t) (by omega)
    rw [hm, abs_le] at h1
    have h2 := abs_le.1 (hb N le_rfl)
    push_cast at h1
    rw [Int.toNat_of_nonneg hB] at h1
    rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
  intro n hn
  linarith [hv n hn]

/-- **Down the cascade.** If two runs of the same order `k` (any states, inputs `x₁`, `x₂`) agree
in their last accumulator after cycle `n` for every `n ≥ N`, then for every `n ≥ N + k` they agree
in every accumulator after cycle `n` and in their inputs of cycle `n` modulo `M`: the input of a
stage is, modulo `M`, its residue minus its previous residue, and that input is the residue of the
stage before. -/
private theorem map_acc_eq_of_lastAcc {M : ℕ} : ∀ (s₁ s₂ : List Stage),
    s₁.length = s₂.length → s₁ ≠ [] → ∀ (x₁ x₂ : ℕ → ℕ) (N : ℕ),
      (∀ n, N ≤ n → lastAcc (runState (step M) x₁ s₁ (n + 1)) =
        lastAcc (runState (step M) x₂ s₂ (n + 1))) →
      ∀ n, N + s₁.length ≤ n →
        (runState (step M) x₁ s₁ (n + 1)).map Stage.acc =
          (runState (step M) x₂ s₂ (n + 1)).map Stage.acc ∧ x₁ n % M = x₂ n % M
  | [], _, _, h, _, _, _, _ => absurd rfl h
  | _ :: _, [], hl, _, _, _, _, _ => by simp at hl
  | u₁ :: ss₁, u₂ :: ss₂, hl, _, x₁, x₂, N, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have key : ∀ n, N + ss₁.length ≤ n →
        accum M u₁.acc x₁ (n + 1) = accum M u₂.acc x₂ (n + 1) ∧
        (runState (step M) (fun m => accum M u₁.acc x₁ (m + 1)) ss₁ (n + 1)).map Stage.acc =
          (runState (step M) (fun m => accum M u₂.acc x₂ (m + 1)) ss₂ (n + 1)).map
            Stage.acc := by
      by_cases hne : ss₁ = []
      · subst hne
        obtain rfl : ss₂ = [] := List.length_eq_zero_iff.1 hl.symm
        intro n hn
        have := h n (by simpa using hn)
        rw [runState_cons, runState_cons, runState_nil, runState_nil, lastAcc_singleton,
          lastAcc_singleton] at this
        exact ⟨this, by rw [runState_nil, runState_nil]⟩
      · have hne₂ : ss₂ ≠ [] := by
          rw [← List.length_pos_iff, ← hl]; exact List.length_pos_iff.2 hne
        have hsub := map_acc_eq_of_lastAcc ss₁ ss₂ hl hne _ _ N (fun n hn => by
          have := h n hn
          rwa [runState_cons, runState_cons, lastAcc_cons _ (by
              rw [← List.length_pos_iff, length_runState]; exact List.length_pos_iff.2 hne),
            lastAcc_cons _ (by
              rw [← List.length_pos_iff, length_runState]; exact List.length_pos_iff.2 hne₂)]
            at this)
        intro n hn
        refine ⟨?_, (hsub n hn).1⟩
        have := (hsub n hn).2
        simpa only [accum, Nat.mod_mod] using this
    intro n hn
    simp only [List.length_cons] at hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := key n (by omega)
    have h2 := key (n + 1) (by omega)
    refine ⟨?_, ?_⟩
    · rw [runState_cons, runState_cons, List.map_cons, List.map_cons, h2.1, h2.2]
    · have e := h2.1
      have e₁ : accum M u₁.acc x₁ (n + 1 + 1) = (accum M u₁.acc x₁ (n + 1) + x₁ (n + 1)) % M := rfl
      have e₂ : accum M u₂.acc x₂ (n + 1 + 1) = (accum M u₂.acc x₂ (n + 1) + x₂ (n + 1)) % M := rfl
      rw [e₁, e₂, h1.1] at e
      exact Nat.ModEq.add_left_cancel' _ e

/-- For a fixed input, one step of the machine is injective on the accumulators below `M`. -/
private theorem map_acc_step_inj {M : ℕ} : ∀ {F : ℕ} {a b : List Stage},
    (∀ v ∈ a, v.acc < M) → (∀ v ∈ b, v.acc < M) →
      (step M F a).2.map Stage.acc = (step M F b).2.map Stage.acc →
        a.map Stage.acc = b.map Stage.acc
  | _, [], [], _, _, _ => rfl
  | F, [], _ :: b, _, _, h => by
    have := congrArg List.length h
    simp [step, length_step] at this
  | F, _ :: a, [], _, _, h => by
    have := congrArg List.length h
    simp [step, length_step] at this
  | F, u :: a, v :: b, ha, hb, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at ha hb
    simp only [step, List.map_cons, List.cons.injEq] at h
    have huv : u.acc = v.acc := by
      have := Nat.ModEq.add_right_cancel' F h.1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
    rw [huv] at h
    simp only [List.map_cons, huv, map_acc_step_inj ha.2 hb.2 h.2]

/-- If the output of the order-`k` machine (`k = ss.length + 1`) is `t`-periodic from cycle `k` on,
so is its last residue: the `k`-th difference of the residue is `F − M · y n` (seeded noise
transfer), and a bounded sequence with `t`-periodic differences is `t`-periodic
(`add_eq_of_bounded`), one difference at a time. -/
private theorem lastAcc_add_eq_of_runOutput {M F : ℕ} (hM : 0 < M) {u : Stage} {ss : List Stage}
    {t : ℕ} (hy : ∀ n, ss.length + 1 ≤ n → runOutput (step M) (fun _ => F) (u :: ss) (n + t) =
      runOutput (step M) (fun _ => F) (u :: ss) n) (n : ℕ) (hn : ss.length + 1 ≤ n) :
    lastAcc (runState (step M) (fun _ => F) (u :: ss) (n + t + 1)) =
      lastAcc (runState (step M) (fun _ => F) (u :: ss) (n + 1)) := by
  set k := ss.length + 1
  set e : ℕ → ℤ := fun m => (lastAcc (runState (step M) (fun _ => F) (u :: ss) (m + 1)) : ℤ)
    with he
  have hnt := noise_transfer_state M u ss (fun _ => F)
  have hb : ∀ m, |coeff m (mk e)| ≤ M := fun m => by
    have := lastAcc_lt hM (step_acc_lt hM F (runState (step M) (fun _ => F) (u :: ss) m))
    rw [coeff_mk, abs_le]
    simp only [he, runState_succ]
    omega
  -- peel one difference `(1 - X)` at a time from cycle `k` on
  have hpeel : ∀ j,
      (∀ m, k ≤ m → coeff (m + t) ((1 - X) ^ j * mk e) = coeff m ((1 - X) ^ j * mk e)) →
      ∀ m, k ≤ m → coeff (m + t) (mk e) = coeff m (mk e) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      refine ih (add_eq_of_bounded (fun m _ => abs_coeff_one_sub_X_pow_le hb j m) fun m hm => ?_)
      simpa only [pow_succ', mul_assoc, Nat.add_right_comm m 1 t, coeff_succ_one_sub_X_mul] using
        hj (m + 1) (by omega)
  have hD : ∀ m, k ≤ m → coeff m ((1 - X) ^ k * mk e) =
      F - M * runOutput (step M) (fun _ => F) (u :: ss) m := fun m hm => by
    have := congrArg (coeff m) hnt
    simp only [coeff_mk, map_sub, map_add, coeff_transientPoly M (u :: ss) m (by simp; omega),
      add_zero] at this
    linarith
  have := hpeel k (fun m hm => by rw [hD (m + t) (by omega), hD m hm, hy m hm]) n hn
  simp only [coeff_mk, he] at this
  exact_mod_cast this

/-- Accumulators that agree at cycles `m + t` and `m` agree at cycles `t` and `0`: the next-state
map is injective on the residues (`map_acc_step_inj`). -/
private theorem map_acc_runState_eq_of_add {M F : ℕ} (hM : 0 < M) {s : List Stage}
    (hs : ∀ u ∈ s, u.acc < M) {t : ℕ} : ∀ m,
    (runState (step M) (fun _ => F) s (m + t)).map Stage.acc =
      (runState (step M) (fun _ => F) s m).map Stage.acc →
        (runState (step M) (fun _ => F) s t).map Stage.acc = s.map Stage.acc
  | 0, h => by simpa using h
  | m + 1, h => by
    apply map_acc_runState_eq_of_add hM hs m
    rw [show m + 1 + t = m + t + 1 by omega, runState_succ, runState_succ] at h
    exact map_acc_step_inj (runState_acc_lt hM _ hs _) (runState_acc_lt hM _ hs _) h

/-- **Output periods from any state (#10810, question 1).** For a constant input `F` and any state
of order `k` whose accumulators are below `M` (registers arbitrary), the output is `t`-periodic
from cycle `k` on iff the accumulators are back at their seeds after `t` cycles. So the minimal
period of the output from cycle `k` on equals the accumulator return period, bridging accumulator
returns to output sequence lengths (cf. Hosseini and Kennedy's Table I, p. 2629). -/
theorem runOutput_add_eq_iff {M : ℕ} (F : ℕ) {s : List Stage}
    (hs : ∀ u ∈ s, u.acc < M) (t : ℕ) :
    (∀ n, s.length ≤ n →
        runOutput (step M) (fun _ => F) s (n + t) = runOutput (step M) (fun _ => F) s n) ↔
      (runState (step M) (fun _ => F) s t).map Stage.acc = s.map Stage.acc := by
  have hlen := length_runState M (fun _ => F) s t
  refine ⟨fun hy => ?_, fun h n hn => ?_⟩
  · obtain _ | ⟨u, ss⟩ := s
    · rw [runState_nil]
    have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hs u (by simp))
    -- the last residue is `t`-periodic from cycle `k` on, hence every residue from cycle `2k` on
    have hlast : ∀ n, ss.length + 1 ≤ n →
        lastAcc (runState (step M) (fun _ => F) (runState (step M) (fun _ => F) (u :: ss) t)
          (n + 1)) = lastAcc (runState (step M) (fun _ => F) (u :: ss) (n + 1)) := fun n hn => by
      rw [← runState_add, Nat.add_right_comm n 1 t]
      exact lastAcc_add_eq_of_runOutput hM hy n hn
    have hacc := (map_acc_eq_of_lastAcc _ (u :: ss) hlen (by
        rw [← List.length_pos_iff, hlen]; simp) _ _ (ss.length + 1) hlast
        (ss.length + 1 + (ss.length + 1)) (by rw [hlen, List.length_cons])).1
    rw [← runState_add] at hacc
    exact map_acc_runState_eq_of_add hM hs _ hacc
  · rw [runOutput, runOutput, runState_add, ← runOutput, ← runOutput,
      runOutput_eq_of_map_acc _ h n (by omega)]

/-- **Output periods with an odd first seed, every order `k ≥ 3` (#10810).** A step under #10810
(not yet source-checked or registered for Hosseini and Kennedy's Table I, p. 2629): for modulus
`2^n` with `n ≥ 1`, a constant input `F`, and any seeds and registers with `u.acc` odd, the output
of `MASH.step (2 ^ n)` is `t`-periodic from cycle `k` on iff `2^(n + ⌊log₂ k⌋) ∣ t` for odd `F`
and `2^(n + ⌊log₂ (k − 1)⌋) ∣ t` for even `F` (the first cycle reduces the seeds modulo `2^n` and
preserves the parity of `u.acc`, reducing to `MASH.runOutput_add_eq_iff` and
`MASH.map_acc_runState_eq_iff_of_odd_seed`). At orders 3, 4 and 5 this gives `2^(n+1)`, `2^(n+1)`
(even `F`) or `2^(n+2)` (odd `F`), and `2^(n+2)`. -/
theorem runOutput_add_eq_iff_of_odd_seed {n F : ℕ} {u : Stage} {ss : List Stage}
    (hk : 2 ≤ ss.length) (hn : 1 ≤ n) (hodd : Odd u.acc) (t : ℕ) :
    (∀ m, ss.length + 1 ≤ m → runOutput (step (2 ^ n)) (fun _ => F) (u :: ss) (m + t) =
        runOutput (step (2 ^ n)) (fun _ => F) (u :: ss) m) ↔
      2 ^ (n + Nat.log 2 (if Odd F then ss.length + 1 else ss.length)) ∣ t := by
  set u' : Stage := ⟨u.acc % 2 ^ n, 0⟩
  set ss' : List Stage := ss.map fun v => ⟨v.acc % 2 ^ n, 0⟩
  have hmod : (u :: ss).map (fun v => v.acc % 2 ^ n) =
      (u' :: ss').map (fun v => v.acc % 2 ^ n) := by
    simp [u', ss', List.map_map, Function.comp_def]
  have hs' : ∀ v ∈ u' :: ss', v.acc < 2 ^ n := by
    simp only [u', ss', List.mem_cons, List.mem_map]
    rintro v (rfl | ⟨_, _, rfl⟩) <;> exact Nat.mod_lt _ (by positivity)
  have hodd' : Odd u'.acc := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Nat.odd_iff] at hodd ⊢
    simp [u', pow_succ, hodd]
  have heq : ∀ r, ss.length + 1 ≤ r →
      runOutput (step (2 ^ n)) (fun _ => F) (u :: ss) r =
        runOutput (step (2 ^ n)) (fun _ => F) (u' :: ss') r :=
    fun r hr => runOutput_eq_of_map_acc_mod _ hmod r (by simpa using hr)
  refine (forall_congr' fun m => imp_congr_right fun hm => by
      rw [heq (m + t) (by omega), heq m hm]).trans ?_
  simpa [ss'] using (runOutput_add_eq_iff F hs' t).trans
    (map_acc_runState_eq_iff_of_odd_seed (by simpa [ss'] using hk) hs' hodd' t)

end MASH

/-! ### Error-feedback modulators -/

namespace EFM1

/-- One clock cycle of the first-order error-feedback modulator with modulus `M` and input `x`;
the state is the previous error `e`. The quantizer input is `v = x − e`, the output is
`⌊v / M⌋`, and the new error is `M ⌊v / M⌋ − v ∈ (−M, 0]`. -/
@[expose] def step (M : ℕ) (x e : ℤ) : ℤ × ℤ :=
  ((x - e) / M, M * ((x - e) / M) - (x - e))

/-- **The first-order error-feedback modulator is the first-order MASH modulator**: started from
the error `−a`, it produces the outputs of the MASH stage with seed `a`, for every input
sequence. So it inherits `MASH.noise_transfer`, `MASH.output_mem_Icc` and
`MASH.minimalPeriod_reset`. -/
theorem runOutput_eq (M a : ℕ) (x : ℕ → ℕ) (n : ℕ) :
    runOutput (step M) (fun n => (x n : ℤ)) (-(a : ℤ)) n =
      runOutput (MASH.step M) x [⟨a, 0⟩] n := by
  have hs : ∀ n, runState (step M) (fun n => (x n : ℤ)) (-(a : ℤ)) n =
      -(MASH.accum M a x n : ℤ) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [runState_succ, ih, MASH.accum]
      simp only [step, sub_neg_eq_add]
      have hd := Nat.div_add_mod (MASH.accum M a x n + x n) M
      have hq : ((x n : ℤ) + MASH.accum M a x n) / M =
          (((MASH.accum M a x n + x n) / M : ℕ) : ℤ) := by
        rw [Int.natCast_div]; push_cast; ring_nf
      rw [hq]
      have : (M : ℤ) * (((MASH.accum M a x n + x n) / M : ℕ) : ℤ) +
          (((MASH.accum M a x n + x n) % M : ℕ) : ℤ) = MASH.accum M a x n + x n := by
        exact_mod_cast hd
      linarith
  rw [runOutput, hs, MASH.runOutput_cons, MASH.runOutput_nil]
  simp only [step, sub_neg_eq_add]
  rw [show ((x n : ℤ) + MASH.accum M a x n) = ((MASH.accum M a x n + x n : ℕ) : ℤ) by
    push_cast; ring, ← Int.natCast_div]
  cases n <;> simp [MASH.prev, MASH.runOutput_nil]

end EFM1

namespace EFM2

/-- The state of the second-order error-feedback modulator: the errors of the last two cycles. -/
structure State where
  /-- The error of the previous cycle, `e (n − 1)`. -/
  e1 : ℤ
  /-- The error of the cycle before, `e (n − 2)`. -/
  e2 : ℤ
deriving DecidableEq, Repr

/-- One clock cycle of the second-order error-feedback modulator with modulus `M` and input `x`.
The quantizer input is `v = x − 2 e(n−1) + e(n−2)`, the output is `⌊v / M⌋`, and the new error
is `M ⌊v / M⌋ − v ∈ (−M, 0]`. -/
@[expose] def step (M : ℕ) (x : ℤ) (s : State) : ℤ × State :=
  ((x - 2 * s.e1 + s.e2) / M, ⟨M * ((x - 2 * s.e1 + s.e2) / M) - (x - 2 * s.e1 + s.e2), s.e1⟩)

private theorem mul_runOutput (M : ℕ) (x : ℕ → ℤ) (s : State) (n : ℕ) :
    (M : ℤ) * runOutput (step M) x s n = x n - 2 * (runState (step M) x s n).e1 +
      (runState (step M) x s n).e2 + (runState (step M) x s (n + 1)).e1 := by
  simp only [runOutput, runState_succ, step]
  ring

/-- **Noise transfer of the second-order error-feedback modulator.** From the zero state and for
every input sequence, `M Y = X + (1 − z⁻¹)² E` as formal power series over `ℤ`, where `E` has
the errors of the cycles. -/
theorem noise_transfer (M : ℕ) (x : ℕ → ℤ) :
    mk (fun n => (M : ℤ) * runOutput (step M) x ⟨0, 0⟩ n) =
      mk x + (1 - X) ^ 2 * mk (fun n => (runState (step M) x ⟨0, 0⟩ (n + 1)).e1) := by
  ext n
  rw [pow_two, mul_assoc, coeff_mk, map_add, coeff_mk, mul_runOutput]
  rcases n with _ | _ | n
  · simp [coeff_zero_one_sub_X_mul]
  · simp only [coeff_succ_one_sub_X_mul, coeff_zero_one_sub_X_mul, coeff_mk]
    simp only [runState_succ, runState_zero, step]
    ring
  · simp only [coeff_succ_one_sub_X_mul, coeff_mk]
    simp only [runState_succ (n := n + 1), runState_succ (n := n)]
    simp only [step]
    ring

/-- The errors stay in `(−M, 0]`, whatever the input. -/
private theorem runState_mem {M : ℕ} (x : ℕ → ℤ) {s : State}
    (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0) (n : ℕ) :
    (-(M : ℤ) < (runState (step M) x s n).e1 ∧ (runState (step M) x s n).e1 ≤ 0) ∧
      (-(M : ℤ) < (runState (step M) x s n).e2 ∧ (runState (step M) x s n).e2 ≤ 0) := by
  have hM' : (0 : ℤ) < M := by linarith [hs1.1, hs1.2]
  induction n with
  | zero => exact ⟨hs1, hs2⟩
  | succ n ih =>
    refine ⟨?_, ih.1⟩
    simp only [runState_succ, step]
    have h1 := Int.emod_nonneg (x n - 2 * (runState (step M) x s n).e1 +
      (runState (step M) x s n).e2) hM'.ne'
    have h2 := Int.emod_lt_of_pos (x n - 2 * (runState (step M) x s n).e1 +
      (runState (step M) x s n).e2) hM'
    have h3 := Int.mul_ediv_add_emod (x n - 2 * (runState (step M) x s n).e1 +
      (runState (step M) x s n).e2) M
    constructor <;> linarith

/-- **Output range of the second-order error-feedback modulator.** For `0 < M`, inputs in
`[0, M]` and initial errors in `(−M, 0]`, every output lies in `[−1, 2]`, the range of the
second-order MASH modulator. -/
theorem output_mem_Icc {M : ℕ} (hM : 0 < M) {x : ℕ → ℤ} (hx : ∀ n, 0 ≤ x n ∧ x n ≤ M)
    {s : State} (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0) (n : ℕ) :
    runOutput (step M) x s n ∈ Set.Icc (-1 : ℤ) 2 := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := runState_mem x hs1 hs2 n
  simp only [runOutput, step, Set.mem_Icc]
  constructor
  · rw [Int.le_ediv_iff_mul_le hM']
    linarith [(hx n).1]
  · have : (x n - 2 * (runState (step M) x s n).e1 + (runState (step M) x s n).e2) / M < 3 := by
      rw [Int.ediv_lt_iff_lt_mul hM']
      linarith [(hx n).2]
    omega

/-! ### Period of the second-order error-feedback modulator -/

/-- The accumulators of the second-order MASH that track a state of `EFM2`: the residues modulo
`M` of `d = e(n−2) − e(n−1)` and `a = −e(n−1)`. -/
private def macc (M : ℕ) (s : State) : List ℕ :=
  [((s.e2 - s.e1) % (M : ℤ)).toNat, ((-s.e1) % (M : ℤ)).toNat]

/-- The second-order MASH state with accumulators `macc M s` and cleared registers. -/
private def toMASH (M : ℕ) (s : State) : List MASH.Stage := (macc M s).map fun a => ⟨a, 0⟩

private theorem map_acc_toMASH (M : ℕ) (s : State) :
    (toMASH M s).map MASH.Stage.acc = macc M s := by
  simp [toMASH, Function.comp_def]

private theorem toMASH_acc_lt {M : ℕ} (hM : 0 < M) (s : State) :
    ∀ u ∈ toMASH M s, u.acc < M := by
  have h : ∀ a : ℤ, (a % (M : ℤ)).toNat < M := fun _ => Int.natMod_lt hM.ne'
  simp [toMASH, macc, h]

/-- **One cycle of `EFM2` is one cycle of the second-order MASH on `macc`**: modulo `M`, the
new error gives `d ↦ d + x` and `a ↦ a + (d + x)`, whatever the registers of the MASH state. -/
private theorem macc_step {M : ℕ} (hM : 0 < M) (x : ℕ) (s : State) {ss : List MASH.Stage}
    (h : ss.map MASH.Stage.acc = macc M s) :
    (MASH.step M x ss).2.map MASH.Stage.acc = macc M (step M (x : ℤ) s).2 := by
  rcases ss with _ | ⟨u₁, _ | ⟨u₂, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [macc, List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_true,
      and_false] at h
  obtain ⟨h₁, h₂⟩ := h
  have a₁ : (u₁.acc : ℤ) = (s.e2 - s.e1) % M := by rw [h₁, Int.natCast_toNat_emod hM]
  have a₂ : (u₂.acc : ℤ) = (-s.e1) % M := by rw [h₂, Int.natCast_toNat_emod hM]
  set q := ((x : ℤ) - 2 * s.e1 + s.e2) / M
  have c₁ : (((u₁.acc + x) % M : ℕ) : ℤ) = (s.e1 - (M * q - (x - 2 * s.e1 + s.e2))) % M := by
    push_cast
    rw [a₁, Int.emod_add_emod, show s.e1 - (M * q - (x - 2 * s.e1 + s.e2)) =
      s.e2 - s.e1 + x + M * -q by ring, Int.add_mul_emod_self_left]
  have c₂ : (((u₂.acc + (u₁.acc + x) % M) % M : ℕ) : ℤ) =
      (-(M * q - (x - 2 * s.e1 + s.e2))) % M := by
    rw [Int.natCast_emod, Nat.cast_add, c₁, a₂, ← Int.add_emod]
    congr 1
    ring
  simp only [MASH.step, macc, step, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨by rw [← Int.toNat_natCast ((u₁.acc + x) % M), c₁],
    by rw [← Int.toNat_natCast ((u₂.acc + (u₁.acc + x) % M) % M), c₂]⟩

/-- `EFM2` from `s` runs as the second-order MASH from `toMASH M s`, on the accumulators. -/
private theorem macc_runState {M : ℕ} (hM : 0 < M) (F : ℕ) (s : State) (t : ℕ) :
    (runState (MASH.step M) (fun _ => F) (toMASH M s) t).map MASH.Stage.acc =
      macc M (runState (step M) (fun _ => (F : ℤ)) s t) := by
  induction t with
  | zero => exact map_acc_toMASH M s
  | succ t ih => exact macc_step hM F _ ih

/-- Errors in `(−M, 0]` are determined by `macc`. -/
private theorem eq_of_macc_eq {M : ℕ} {s s' : State}
    (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0)
    (hs1' : -(M : ℤ) < s'.e1 ∧ s'.e1 ≤ 0) (hs2' : -(M : ℤ) < s'.e2 ∧ s'.e2 ≤ 0)
    (h : macc M s = macc M s') : s = s' := by
  have hM : 0 < M := by have := hs1.1; have := hs1.2; omega
  simp only [macc, List.cons.injEq, and_true] at h
  obtain ⟨hd, ha⟩ := h
  have ha' := congrArg (fun n : ℕ => (n : ℤ)) ha
  have hd' := congrArg (fun n : ℕ => (n : ℤ)) hd
  simp only [Int.natCast_toNat_emod hM] at ha' hd'
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at ha'
  have e1 : s.e1 = s'.e1 := by omega
  rw [e1] at hd'
  rw [sub_eq_add_neg, sub_eq_add_neg] at hd'
  have h2 : -s.e2 ≡ -s'.e2 [ZMOD M] := (Int.ModEq.add_right_cancel' (-s'.e1) hd').neg
  rw [Int.ModEq, Int.emod_eq_of_lt (by omega) (by omega),
    Int.emod_eq_of_lt (by omega) (by omega)] at h2
  have e2 : s.e2 = s'.e2 := by omega
  cases s
  cases s'
  simp_all

/-- From errors in `(−M, 0]`, the state of `EFM2` is back after `t` cycles iff the accumulators of
the second-order MASH from `toMASH M s` are. -/
private theorem runState_eq_iff {M : ℕ} (F : ℕ) {s : State}
    (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0) (t : ℕ) :
    runState (step M) (fun _ => (F : ℤ)) s t = s ↔
      (runState (MASH.step M) (fun _ => F) (toMASH M s) t).map MASH.Stage.acc =
        (toMASH M s).map MASH.Stage.acc := by
  have hM : 0 < M := by have := hs1.1; have := hs1.2; omega
  rw [macc_runState hM, map_acc_toMASH]
  obtain ⟨m1, m2⟩ := runState_mem (fun _ => (F : ℤ)) hs1 hs2 t
  exact ⟨congrArg _, eq_of_macc_eq m1 m2 hs1 hs2⟩

/-- **Period of the second-order error-feedback modulator.** For `0 < M` and a constant input
`F`, the zero state of `EFM2` has minimal period `MASH.period 2 (M / gcd F M)`, the period of the
second-order MASH: `M'` for odd `M'` and `2 M'` for even `M'`, with `M' = M / gcd F M`. Modulo
`M`, `e(n−2) − e(n−1)` and `−e(n−1)` are the accumulators of a second-order MASH from reset, and
these accumulators return exactly when the whole MASH state does (`MASH.minimalPeriod_reset`). -/
theorem minimalPeriod_zero {M : ℕ} (hM : 0 < M) (F : ℕ) :
    Function.minimalPeriod (fun s => (step M (F : ℤ) s).2) ⟨0, 0⟩ =
      MASH.period 2 (M / Nat.gcd F M) := by
  have h0 : toMASH M ⟨0, 0⟩ = MASH.reset 2 := by simp [toMASH, macc, MASH.reset]
  have hper : ∀ t, Function.IsPeriodicPt (fun s => (step M (F : ℤ) s).2) t ⟨0, 0⟩ ↔
      Function.IsPeriodicPt (fun s => (MASH.step M F s).2) t (MASH.reset 2) := by
    intro t
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.IsPeriodicPt, Function.IsFixedPt,
      ← runState_const, ← runState_const, runState_eq_iff F (by simp [hM]) (by simp [hM]), h0]
    refine ⟨fun h => MASH.runState_reset_eq_reset hM 2 _ t fun u hu => ?_, fun h => by rw [h]⟩
    have := List.mem_map_of_mem (f := MASH.Stage.acc) hu
    rw [h] at this
    simpa [MASH.reset] using this
  rw [← MASH.minimalPeriod_reset hM F (by norm_num : 1 ≤ 2)]
  exact Nat.dvd_antisymm
    ((hper _).2 (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd
    ((hper _).1 (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd

/-- **From any state, the period divides `MASH.period 2 M`.** For a constant input `F` and
initial errors in `(−M, 0]`, the state of `EFM2` is periodic from the start, with minimal
period dividing `MASH.period 2 M` (`M` for odd `M`, `2 M` for even `M`): the accumulators of the
corresponding second-order MASH return after that many cycles (`MASH.map_acc_runState_period`). -/
theorem minimalPeriod_dvd {M : ℕ} (F : ℕ) {s : State}
    (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0) :
    Function.minimalPeriod (fun s => (step M (F : ℤ) s).2) s ∣ MASH.period 2 M := by
  have hM : 0 < M := by have := hs1.1; have := hs1.2; omega
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← runState_const, runState_eq_iff F hs1 hs2]
  have := MASH.map_acc_runState_period hM F (toMASH_acc_lt hM s) 1
  rwa [one_mul, show (toMASH M s).length = 2 from rfl] at this

end EFM2

end Cslib.Electrical.DeltaSigma
