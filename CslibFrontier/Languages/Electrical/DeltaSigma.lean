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

@[simp, scoped grind =] theorem runState_zero (f : α → σ → β × σ) (x : ℕ → α) (s : σ) :
    runState f x s 0 = s := rfl

/-- Advancing a clocked machine by one cycle applies `f` to the current input and state. -/
@[scoped grind =] theorem runState_succ (f : α → σ → β × σ) (x : ℕ → α) (s : σ) (n : ℕ) :
    runState f x s (n + 1) = (f (x n) (runState f x s n)).2 := rfl

/-- With a constant input, the state after `n` cycles is the `n`-th iterate of the next-state
map. -/
theorem runState_const (f : α → σ → β × σ) (a : α) (s : σ) (n : ℕ) :
    runState f (fun _ => a) s n = (fun s => (f a s).2)^[n] s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runState_succ, ih, Function.iterate_succ_apply']

private theorem runState_add (f : α → σ → β × σ) (a : α) (s : σ) (n t : ℕ) :
    runState f (fun _ => a) s (n + t) =
      runState f (fun _ => a) (runState f (fun _ => a) s t) n := by
  simp only [runState_const, Function.iterate_add_apply]

end Machine

/-! ### Power series facts -/

@[local grind =] private theorem coeff_zero_one_sub_X_mul (φ : ℤ⟦X⟧) :
    coeff 0 ((1 - X) * φ) = coeff 0 φ := by
  simp [sub_mul]

@[local grind =] private theorem coeff_succ_one_sub_X_mul (φ : ℤ⟦X⟧) (n : ℕ) :
    coeff (n + 1) ((1 - X) * φ) = coeff (n + 1) φ - coeff n φ := by
  simp [sub_mul, coeff_succ_X_mul]

private theorem sum_coeff_one_sub_X_mul (φ : ℤ⟦X⟧) (n : ℕ) :
    ∑ m ∈ Finset.range (n + 1), coeff m ((1 - X) * φ) = coeff n φ := by
  induction n with
  | zero => simp [coeff_zero_one_sub_X_mul]
  | succ n ih => grind [Finset.sum_range_succ]

private theorem abs_coeff_one_sub_X_pow_le {φ : ℤ⟦X⟧} {B : ℤ} (h : ∀ n, |coeff n φ| ≤ B) :
    ∀ (j n : ℕ), |coeff n ((1 - X) ^ j * φ)| ≤ 2 ^ j * B
  | 0, n => by simpa using h n
  | j + 1, 0 => by
    rw [pow_succ', mul_assoc, pow_succ', coeff_zero_one_sub_X_mul]
    linarith [abs_coeff_one_sub_X_pow_le h j 0, abs_nonneg (coeff 0 ((1 - X) ^ j * φ))]
  | j + 1, n + 1 => by
    have h1 := abs_le.1 (abs_coeff_one_sub_X_pow_le h j (n + 1))
    have h2 := abs_le.1 (abs_coeff_one_sub_X_pow_le h j n)
    rw [pow_succ', mul_assoc, pow_succ', coeff_succ_one_sub_X_mul, abs_le]
    constructor <;> linarith

private theorem coeff_one_sub_X_pow_mul_eq_zero {φ : ℤ⟦X⟧} (j n : ℕ)
    (h : ∀ m, m ≤ n → n ≤ m + j → coeff m φ = 0) : coeff n ((1 - X) ^ j * φ) = 0 := by
  induction j generalizing n with
  | zero => simpa using h n le_rfl (by omega)
  | succ j ih =>
    rw [pow_succ', mul_assoc]
    cases n with
    | zero => rw [coeff_zero_one_sub_X_mul, ih 0 (by grind)]
    | succ n => rw [coeff_succ_one_sub_X_mul, ih (n + 1) (by grind), ih n (by grind), sub_zero]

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

/-- Stepping the empty (order-0) MASH state outputs `0` and leaves the state empty. -/
@[simp, scoped grind =] theorem step_nil (M x : ℕ) : step M x [] = (0, []) := rfl

/-- The order-0 reset state is the empty list. -/
@[simp, scoped grind =] theorem reset_zero : reset 0 = [] := rfl

/-- Unfolding the reset state of order `k + 1` as a zero head stage followed by `reset k`. -/
@[scoped grind =] theorem reset_succ (k : ℕ) : reset (k + 1) = ⟨0, 0⟩ :: reset k := rfl

/-- The reset state of order `k` has `k` stages. -/
@[simp, scoped grind =] theorem length_reset (k : ℕ) : (reset k).length = k :=
  List.length_replicate

/-- Running the empty (order-0) MASH state keeps the state empty. -/
@[simp, scoped grind =] theorem runState_nil (M : ℕ) (x : ℕ → ℕ) (n : ℕ) :
    runState (step M) x [] n = [] := by
  induction n <;> grind

/-- From the empty state (order `0`, `reset 0 = []`), the modulator outputs `0` in every cycle. -/
@[simp, scoped grind =] theorem runOutput_nil (M : ℕ) (x : ℕ → ℕ) (n : ℕ) :
    runOutput (step M) x [] n = 0 := by
  simp [runOutput]

/-- One MASH step preserves the number of stages. -/
@[simp, scoped grind =] theorem length_step (M x : ℕ) (ss : List Stage) :
    (step M x ss).2.length = ss.length := by
  induction ss generalizing x <;> simp [step, *]

/-- Running the MASH modulator preserves the number of stages. -/
@[simp, scoped grind =] theorem length_runState (M : ℕ) (x : ℕ → ℕ) (s : List Stage) (n : ℕ) :
    (runState (step M) x s n).length = s.length := by
  induction n <;> grind

/-- After a cycle, every accumulator holds a residue below `M`. -/
theorem step_acc_lt {M : ℕ} (hM : 0 < M) (x : ℕ) (ss : List Stage) :
    ∀ t ∈ (step M x ss).2, t.acc < M := by
  induction ss generalizing x with
  | nil => simp
  | cons s ss ih =>
    simp only [step, List.mem_cons, forall_eq_or_imp]
    exact ⟨Nat.mod_lt _ hM, ih _⟩

/-- From accumulators below `M`, the accumulators stay below `M`. -/
theorem runState_acc_lt {M : ℕ} (hM : 0 < M) (x : ℕ → ℕ) {s : List Stage}
    (hs : ∀ t ∈ s, t.acc < M) (n : ℕ) : ∀ t ∈ runState (step M) x s n, t.acc < M :=
  match n with
  | 0 => hs
  | _ + 1 => step_acc_lt hM _ _

private def accum (M σ : ℕ) (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => σ
  | n + 1 => (accum M σ x n + x n) % M

private def prev (r : ℤ) (u : ℕ → ℤ) : ℕ → ℤ
  | 0 => r
  | n + 1 => u n

private theorem runState_cons (M : ℕ) (x : ℕ → ℕ) (s : Stage) (ss : List Stage) (n : ℕ) :
    runState (step M) x (s :: ss) n =
      ⟨accum M s.acc x n,
        prev s.reg (runOutput (step M) (fun m => accum M s.acc x (m + 1)) ss) n⟩ ::
        runState (step M) (fun m => accum M s.acc x (m + 1)) ss n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun r => (step M (x n) r).2) ih

private theorem runOutput_cons (M : ℕ) (x : ℕ → ℕ) (s : Stage) (ss : List Stage) (n : ℕ) :
    runOutput (step M) x (s :: ss) n =
      (((accum M s.acc x n + x n) / M : ℕ) : ℤ) +
        runOutput (step M) (fun m => accum M s.acc x (m + 1)) ss n -
        prev s.reg (runOutput (step M) (fun m => accum M s.acc x (m + 1)) ss) n :=
  congrArg (fun r => (step M (x n) r).1) (runState_cons M x s ss n)

/-- The last accumulator of a state of order at least 2 is that of its later stages. -/
@[scoped grind =] theorem lastAcc_cons (t : Stage) {ss : List Stage} (h : ss ≠ []) :
    lastAcc (t :: ss) = lastAcc ss := by
  obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil h
  simp [lastAcc, List.getLast?_cons_cons]

/-- The last accumulator of a state of order 1 is its accumulator. -/
@[simp, scoped grind =] theorem lastAcc_singleton (t : Stage) : lastAcc [t] = t.acc := rfl

/-- The last accumulator of a state with accumulators below `M > 0` is below `M`. -/
theorem lastAcc_lt {M : ℕ} (hM : 0 < M) {s : List Stage} (hs : ∀ t ∈ s, t.acc < M) :
    lastAcc s < M := by
  unfold lastAcc
  cases h : s.getLast? <;> simp [hM, List.mem_of_getLast?, hs, h]

private theorem lastAcc_eq_zero {s : List Stage} (hs : ∀ t ∈ s, t.acc = 0) : lastAcc s = 0 := by
  unfold lastAcc
  cases h : s.getLast? <;> simp [List.mem_of_getLast?, hs, h]

/-- **The quantization error lies in `(−1, 0]`.** For `0 < M`, from the reset state and for every
input, the last accumulator is below `M` in every cycle; so in `MASH.noise_transfer` the
quantization error `−e / M` lies in `(−1, 0]`. -/
theorem lastAcc_runState_reset_lt {M : ℕ} (hM : 0 < M) (x : ℕ → ℕ) (k n : ℕ) :
    lastAcc (runState (step M) x (reset k) n) < M :=
  lastAcc_lt hM (runState_acc_lt hM x (by simp [reset, hM]) n)

scoped grind_pattern lastAcc_runState_reset_lt => lastAcc (runState (step M) x (reset k) n)

private theorem mk_carry (M σ : ℕ) (x : ℕ → ℕ) :
    mk (fun n => (M : ℤ) * (((accum M σ x n + x n) / M : ℕ) : ℤ)) =
      mk (fun n => (x n : ℤ)) + C (σ : ℤ) - (1 - X) * mk (fun n => (accum M σ x (n + 1) : ℤ)) := by
  ext n
  have hdiv : (M : ℤ) * (((accum M σ x n + x n) / M : ℕ) : ℤ) + (accum M σ x (n + 1) : ℤ) =
      (accum M σ x n : ℤ) + x n := by exact_mod_cast Nat.div_add_mod (accum M σ x n + x n) M
  cases n with
  | zero =>
    simp only [map_sub, map_add, coeff_mk, coeff_zero_C, coeff_zero_one_sub_X_mul]
    change _ + _ = (σ : ℤ) + _ at hdiv
    omega
  | succ n =>
    simp only [map_sub, map_add, coeff_mk, coeff_C, ite_eq_right n.succ_ne_zero,
      coeff_succ_one_sub_X_mul]
    omega

private theorem mk_prev (r : ℤ) (u : ℕ → ℤ) :
    mk (fun n => u n - prev r u n) = (1 - X) * mk u - C r := by
  ext n
  cases n with
  | zero => simp [prev]
  | succ n =>
    rw [map_sub, coeff_C, ite_eq_right n.succ_ne_zero, coeff_succ_one_sub_X_mul]
    simp [prev]

private noncomputable def transientPoly (M : ℕ) : List Stage → ℤ⟦X⟧
  | [] => 0
  | u :: ss => C (u.acc : ℤ) - C ((M : ℤ) * u.reg) + (1 - X) * transientPoly M ss

private theorem coeff_transientPoly (M : ℕ) : ∀ (s : List Stage) (n : ℕ), s.length ≤ n →
    coeff n (transientPoly M s) = 0
  | [], _, _ => by simp [transientPoly]
  | _ :: _, 0, h => by simp at h
  | u :: ss, n + 1, h => by
    rw [transientPoly, map_add, map_sub, coeff_C, coeff_C, ite_eq_right n.succ_ne_zero,
      ite_eq_right n.succ_ne_zero, coeff_succ_one_sub_X_mul,
      coeff_transientPoly M ss (n + 1) (by simp at h; omega),
      coeff_transientPoly M ss n (by simpa using h)]
    simp

private theorem transientPoly_reset (M : ℕ) : ∀ k, transientPoly M (reset k) = 0
  | 0 => rfl
  | k + 1 => by simp [reset_succ, transientPoly, transientPoly_reset M k]

/-- Noise transfer from any state: `M Y = X + transientPoly M s − (1 − z⁻¹)^(k+1) E`. -/
private theorem noise_transfer_state (M : ℕ) : ∀ (u : Stage) (ss : List Stage) (x : ℕ → ℕ),
    mk (fun n => (M : ℤ) * runOutput (step M) x (u :: ss) n) =
      mk (fun n => (x n : ℤ)) + transientPoly M (u :: ss) - (1 - X) ^ (ss.length + 1) *
        mk (fun n => (lastAcc (runState (step M) x (u :: ss) (n + 1)) : ℤ))
  | u, [], x => by
    have hy : mk (fun n => (M : ℤ) * runOutput (step M) x [u] n) =
        mk (fun n => (M : ℤ) * (((accum M u.acc x n + x n) / M : ℕ) : ℤ)) -
          C ((M : ℤ) * u.reg) := by
      ext n
      rw [map_sub, coeff_mk, coeff_mk, runOutput_cons, runOutput_nil, coeff_C]
      cases n <;> simp [prev, mul_sub]
    simp only [runState_cons, runState_nil, lastAcc_singleton, List.length_nil, zero_add,
      pow_one, hy, mk_carry, transientPoly, mul_zero, add_zero]
    ring
  | u, v :: ss, x => by
    set x' : ℕ → ℕ := fun m => accum M u.acc x (m + 1)
    have he : ∀ n, lastAcc (runState (step M) x (u :: v :: ss) (n + 1)) =
        lastAcc (runState (step M) x' (v :: ss) (n + 1)) := fun n => by
      rw [runState_cons, lastAcc_cons _ (by simp [← List.length_pos_iff])]
    have hsplit : mk (fun n => (M : ℤ) * runOutput (step M) x (u :: v :: ss) n) =
        mk (fun n => (M : ℤ) * (((accum M u.acc x n + x n) / M : ℕ) : ℤ)) +
          ((1 - X) * mk (fun n => (M : ℤ) * runOutput (step M) x' (v :: ss) n) -
            C ((M : ℤ) * u.reg)) := by
      rw [← mk_prev]
      ext n
      cases n <;> simp only [coeff_mk, map_add, runOutput_cons, prev] <;> ring
    rw [hsplit, mk_carry, noise_transfer_state M v ss x', List.length_cons]
    simp only [he]
    conv_rhs => rw [transientPoly]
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
  simpa [← reset_succ, transientPoly_reset] using noise_transfer_state M ⟨0, 0⟩ (reset k) x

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
  rw [sum_output_sub, abs_neg, pow_succ, mul_assoc]
  refine abs_coeff_one_sub_X_pow_le (fun m => ?_) k n
  cases m <;> grind [coeff_mk, abs_le]

private theorem carry_mem {M : ℕ} {x : ℕ → ℕ} (hx : ∀ n, x n ≤ M) {σ : ℕ} (hσ : σ < M)
    (n : ℕ) : (((accum M σ x n + x n) / M : ℕ) : ℤ) ∈ Set.Icc (0 : ℤ) 1 := by
  have hA : accum M σ x n < M := match n with | 0 => hσ | _ + 1 => Nat.mod_lt _ (by omega)
  have h1 : (accum M σ x n + x n) / M < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by have := hx n; omega)
  exact ⟨by positivity, by omega⟩

/-- **Output range of the MASH 1-1-…-1 modulator.** For order `k + 1`, any inputs `x n ≤ M`, any
accumulator seeds below `M` and cleared registers, every output lies in `[1 − 2^k, 2^k]`:
`[0, 1]`, `[−1, 2]`, `[−3, 4]` and `[−7, 8]` for orders 1 to 4. So the instantaneous divide ratio
`N + y n` stays in `[N + 1 − 2^k, N + 2^k]`. -/
theorem output_mem_Icc {M : ℕ} {x : ℕ → ℕ} (hx : ∀ n, x n ≤ M) {k : ℕ} {s : List Stage}
    (hk : s.length = k + 1) (hacc : ∀ t ∈ s, t.acc < M) (hreg : ∀ t ∈ s, t.reg = 0) (n : ℕ) :
    runOutput (step M) x s n ∈ Set.Icc (1 - 2 ^ k : ℤ) (2 ^ k) := by
  induction k generalizing s x n with
  | zero =>
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp hk
    have hc := carry_mem hx (hacc t (by simp)) n
    cases n <;> simpa [runOutput_cons, hreg t (by simp), prev] using hc
  | succ k ih =>
    obtain ⟨t, ss, rfl⟩ := List.exists_cons_of_length_eq_add_one hk
    have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hacc t (by simp))
    have hc := carry_mem hx (hacc t (by simp)) n
    have hy := fun m => ih (s := ss) (x := fun m => accum M t.acc x (m + 1))
      (fun m => (Nat.mod_lt _ hM).le) (by simpa using hk)
      (fun u hu => hacc u (by simp [hu])) (fun u hu => hreg u (by simp [hu])) m
    have hp : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    simp only [runOutput_cons, hreg t (by simp), pow_succ, Set.mem_Icc] at hc hy ⊢
    cases n <;> grind [prev]

/-! ### Period for a constant input -/

private theorem accum_eq {M σ : ℕ} (hσ : σ < M) (x : ℕ → ℕ) (n : ℕ) :
    accum M σ x n = (σ + ∑ m ∈ Finset.range n, x m) % M := by
  induction n with
  | zero => simp [accum, Nat.mod_eq_of_lt hσ]
  | succ n ih => rw [accum, ih, Finset.sum_range_succ, Nat.mod_add_mod, add_assoc]

private theorem accum_binom {M σ L : ℕ} (hσ : σ < M) (f : ℕ → ℕ) {x : ℕ → ℕ}
    (hx : ∀ m, x m % M = (∑ j ∈ Finset.range L, f j * (m + j).choose j) % M) (t : ℕ) :
    accum M σ x t = (σ + ∑ j ∈ Finset.range L, f j * (t + j).choose (j + 1)) % M := by
  rw [accum_eq hσ]
  refine Nat.ModEq.add_left σ ?_
  calc ∑ m ∈ Finset.range t, x m
      ≡ ∑ m ∈ Finset.range t, ∑ j ∈ Finset.range L, f j * (m + j).choose j [MOD M] := by
        rw [Nat.ModEq, Finset.sum_nat_mod, Finset.sum_congr rfl (fun m _ => hx m),
          ← Finset.sum_nat_mod]
    _ = ∑ j ∈ Finset.range L, f j * (t + j).choose (j + 1) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.mul_sum]
        cases t with
        | zero => simp
        | succ t => rw [Nat.sum_range_add_choose, Nat.add_right_comm]

private def consF (σ : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => σ
  | j + 1 => f j

private theorem accum_succ_binom {M σ L : ℕ} (hσ : σ < M) (f : ℕ → ℕ) {x : ℕ → ℕ}
    (hx : ∀ m, x m % M = (∑ j ∈ Finset.range L, f j * (m + j).choose j) % M) (m : ℕ) :
    accum M σ x (m + 1) % M =
      (∑ j ∈ Finset.range (L + 1), consF σ f j * (m + j).choose j) % M := by
  rw [accum_binom hσ f hx, Nat.mod_mod, Finset.sum_range_succ', add_comm]
  simp only [consF, Nat.add_zero, Nat.choose_zero_right, mul_one,
    show ∀ j, m + 1 + j = m + (j + 1) by omega]

private def accForm (M t : ℕ) : ℕ → (ℕ → ℕ) → List Stage → List ℕ
  | _, _, [] => []
  | L, f, u :: ss => (u.acc + ∑ j ∈ Finset.range L, f j * (t + j).choose (j + 1)) % M ::
      accForm M t (L + 1) (consF u.acc f) ss

/-- Closed form of the accumulators after `t` cycles (Banerjee Eq. 21.4, p. 178). -/
private theorem map_acc_runState {M t : ℕ} : ∀ (s : List Stage) (L : ℕ) (f : ℕ → ℕ) (x : ℕ → ℕ),
    (∀ u ∈ s, u.acc < M) →
      (∀ m, x m % M = (∑ j ∈ Finset.range L, f j * (m + j).choose j) % M) →
      (runState (step M) x s t).map Stage.acc = accForm M t L f s
  | [], _, _, _, _, _ => by simp [accForm]
  | u :: ss, L, f, x, hs, hx => by
    simp only [List.mem_cons, forall_eq_or_imp] at hs
    rw [runState_cons, List.map_cons, accForm,
      map_acc_runState ss (L + 1) _ _ hs.2 (accum_succ_binom hs.1 f hx), accum_binom hs.1 f hx t]

private theorem accForm_reset (M t F : ℕ) : ∀ (k a : ℕ) (f : ℕ → ℕ), (∀ j < a, f j = 0) →
    f a = F → accForm M t (a + 1) f (reset k) =
      (List.range k).map fun i => F * (t + a + i).choose (a + i + 1) % M
  | 0, _, _, _, _ => rfl
  | k + 1, a, f, hf, hfa => by
    rw [reset_succ, accForm, accForm_reset M t F k (a + 1) (consF 0 f)
      (fun | 0, _ => rfl | j + 1, hj => hf j (by omega)) hfa,
      List.range_succ_eq_map, List.map_cons, List.map_map, Finset.sum_range_succ,
      Finset.sum_eq_zero fun j hj => by rw [hf j (Finset.mem_range.1 hj), zero_mul], hfa]
    simp only [zero_add, Nat.add_zero, Function.comp_def,
      show ∀ i, t + (a + 1) + i = t + a + (i + 1) by omega,
      show ∀ i, a + 1 + i + 1 = a + (i + 1) + 1 by omega]

private theorem add_mod_eq_iff_dvd {M σ X : ℕ} (hσ : σ < M) : (σ + X) % M = σ ↔ M ∣ X :=
  ⟨fun h => Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' σ (by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hσ] using h)),
   fun ⟨c, hc⟩ => by rw [hc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hσ]⟩

private def chainF (f : ℕ → ℕ) : List Stage → ℕ → ℕ → ℕ
  | _, 0 => f
  | [], _ + 1 => f
  | u :: ss, i + 1 => chainF (consF u.acc f) ss i

private theorem chainF_add (f : ℕ → ℕ) : ∀ (s : List Stage) (i j : ℕ), i ≤ s.length →
    chainF f s i (j + i) = f j
  | s, 0, _, _ => by cases s <;> rfl
  | [], _ + 1, _, h => by simp at h
  | u :: ss, i + 1, j, h => by
    rw [chainF, show j + (i + 1) = j + 1 + i by omega]
    exact chainF_add _ ss i (j + 1) (by simpa using h)

private theorem chainF_first (f : ℕ → ℕ) (u : Stage) (ss : List Stage) {i : ℕ}
    (h : i ≤ ss.length) : chainF f (u :: ss) (i + 1) i = u.acc := by
  simpa [chainF, consF] using chainF_add (consF u.acc f) ss i 0 h

private theorem accForm_eq_self_iff {M t : ℕ} : ∀ {s : List Stage} {L : ℕ} {f : ℕ → ℕ},
    (∀ u ∈ s, u.acc < M) → (accForm M t L f s = s.map Stage.acc ↔
      ∀ i < s.length, M ∣ ∑ j ∈ Finset.range (L + i), chainF f s i j * (t + j).choose (j + 1))
  | [], _, _, _ => by simp [accForm]
  | u :: ss, L, f, hs => by
    simp only [List.mem_cons, forall_eq_or_imp] at hs
    rw [accForm, List.map_cons, List.cons.injEq, accForm_eq_self_iff hs.2, List.length_cons,
      add_mod_eq_iff_dvd hs.1]
    simp only [show ∀ i, L + 1 + i = L + (i + 1) by omega]
    exact ⟨fun ⟨h0, h⟩ => (fun
        | 0, _ => by simpa [chainF] using h0
        | i + 1, hi => by simpa [chainF] using h i (by omega)),
      fun h => ⟨by simpa [chainF] using h 0 (by omega),
        fun i hi => by simpa [chainF] using h (i + 1) (by omega)⟩⟩

private theorem acc_eq_zero_of_step_zero {M : ℕ} {ss : List Stage} (hs : ∀ t ∈ ss, t.acc < M)
    (h : ∀ t ∈ (step M 0 ss).2, t.acc = 0) : ∀ t ∈ ss, t.acc = 0 := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [step, add_zero, List.mem_cons, forall_eq_or_imp] at h hs ⊢
    rw [Nat.mod_eq_of_lt hs.1] at h
    exact ⟨h.1, ih hs.2 (by simpa [h.1] using h.2)⟩

private theorem lastAcc_runState_sub_eq_zero {M : ℕ} (hM : 0 < M) :
    ∀ (s : List Stage) (x : ℕ → ℕ), (∀ t ∈ s, t.acc < M) → ∀ (T j : ℕ), j < s.length →
      j ≤ T → (∀ t ∈ runState (step M) x s T, t.acc = 0) →
        lastAcc (runState (step M) x s (T - j)) = 0
  | [], _, _, _, _, hj, _, _ | [_], _, _, _, _ + 1, hj, _, _ => by simp at hj
  | [t0], _, _, _, 0, _, _, h => by simpa [runState_cons] using h
  | t0 :: t1 :: ss, x, _, T, 0, _, _, h => by
    rw [Nat.sub_zero, runState_cons, lastAcc_cons _ (by simp [← List.length_pos_iff])]
    exact lastAcc_eq_zero (List.forall_mem_cons.1 (by rwa [runState_cons] at h)).2
  | t0 :: t1 :: ss, _, _, 0, _ + 1, _, hjT, _ => by omega
  | t0 :: t1 :: ss, x, hs, T + 1, j + 1, hj, hjT, h => by
    have hs2 : ∀ t ∈ t1 :: ss, t.acc < M := fun t ht => hs t (List.mem_cons_of_mem _ ht)
    rw [runState_cons] at h ⊢
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [lastAcc_cons _ (by simp [← List.length_pos_iff]), Nat.succ_sub_succ]
    have hzero := acc_eq_zero_of_step_zero (runState_acc_lt hM _ hs2 T)
      (by simpa [runState_succ, h.1] using h.2)
    exact lastAcc_runState_sub_eq_zero hM (t1 :: ss) _ hs2 T j (by simpa using hj) (by omega) hzero

private theorem runState_reset_eq_reset {M : ℕ} (hM : 0 < M) :
    ∀ (k : ℕ) (x : ℕ → ℕ) (t : ℕ), (∀ u ∈ runState (step M) x (reset k) t, u.acc = 0) →
      runState (step M) x (reset k) t = reset k
  | 0, _, _, _ => by simp
  | _ + 1, _, 0, _ => rfl
  | 1, _, _ + 1, h => by simpa [reset_succ, runState_cons, prev] using h
  | k + 2, x, t + 1, h => by
    rw [reset_succ, runState_cons] at h ⊢
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [runState_reset_eq_reset hM (k + 1) _ (t + 1) h.2]
    simp only [List.cons.injEq, Stage.mk.injEq, prev, and_true]
    refine ⟨h.1, ?_⟩
    set x' : ℕ → ℕ := fun m => accum M 0 x (m + 1)
    have hx0 : x' t = 0 := h.1
    have h2 : ∀ u ∈ (step M 0 (runState (step M) x' (reset (k + 1)) t)).2, u.acc = 0 := by
      have h2' := h.2
      rwa [runState_succ, hx0] at h2'
    have hT := acc_eq_zero_of_step_zero (runState_acc_lt hM x' (by simp [reset, hM]) t) h2
    have hc := congrArg (coeff t) (noise_transfer M x' k)
    simp only [coeff_mk, map_sub, hx0, Nat.cast_zero, zero_sub] at hc
    rw [coeff_one_sub_X_pow_mul_eq_zero (k + 1) t ?_, neg_zero] at hc
    · exact (mul_eq_zero.mp hc).resolve_left (by exact_mod_cast hM.ne')
    · intro m hm hm'
      rw [coeff_mk, Nat.cast_eq_zero]
      rcases Nat.lt_or_ge m t with hlt | hge
      · have := lastAcc_runState_sub_eq_zero hM (reset (k + 1)) x' (by simp [reset, hM])
          t (t - (m + 1)) (by simp; omega) (by omega) hT
        rwa [show t - (t - (m + 1)) = m + 1 by omega] at this
      · obtain rfl : m = t := le_antisymm hm hge
        exact lastAcc_eq_zero h.2

/-- The period of a MASH 1-1-…-1 modulator of order `k` for a fraction in lowest terms over the
modulus `M`: `M · gcd(lcm(1, …, k), M^k)`, that is, `M` times `p^⌊log_p k⌋` for each prime `p`
dividing `M`. `MASH.minimalPeriod_reset` proves that it is the period from the reset state, and
`MASH.period_eq` spells it out for orders 1 to 4. -/
@[expose] def period (k M : ℕ) : ℕ := M * Nat.gcd (Nat.lcmUpto k) (M ^ k)

/-- Vandermonde's identity equates `M ∣ C(t + i, i + 1)` and `M ∣ C(t, j)`. -/
private theorem dvd_choose_add_iff {M k t : ℕ} :
    (∀ i < k, M ∣ (t + i).choose (i + 1)) ↔ ∀ j, 1 ≤ j → j ≤ k → M ∣ t.choose j := by
  have hmem : ∀ i, (i + 1, 0) ∈ Finset.antidiagonal (i + 1) := fun _ => by simp
  have hterm : ∀ {i : ℕ}, (∀ a, 1 ≤ a → a ≤ i → M ∣ t.choose a) →
      ∀ ab ∈ (Finset.antidiagonal (i + 1)).erase (i + 1, 0),
        M ∣ t.choose ab.1 * i.choose ab.2 := fun {i} hi ab hab => by
    obtain ⟨hne, hadd⟩ := by simpa [Finset.mem_erase, Finset.mem_antidiagonal] using hab
    rcases Nat.eq_zero_or_pos ab.1 with h0 | hpos
    · simp [Nat.choose_eq_zero_of_lt (show i < ab.2 by omega)]
    · have : ab.1 ≤ i := by
        by_contra hc
        exact hne (Prod.ext (by omega) (by omega))
      exact Dvd.dvd.mul_right (hi ab.1 hpos this) _
  constructor
  · intro h j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj1 hjk
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hsum := h i (by omega)
      rw [Nat.add_choose_eq, ← Finset.add_sum_erase _ _ (hmem i),
        Nat.choose_zero_right, mul_one] at hsum
      exact (Nat.dvd_add_left
        (Finset.dvd_sum (hterm (i := i) fun a ha hai => ih a (by omega) ha (by omega)))).1 hsum
  · intro h i hi
    rw [Nat.add_choose_eq, ← Finset.add_sum_erase _ _ (hmem i), Nat.choose_zero_right, mul_one]
    exact dvd_add (h (i + 1) (by omega) (by omega))
      (Finset.dvd_sum (hterm (i := i) fun a ha hai => h a ha (by omega)))

/-- Prime-power core: `∀ 1 ≤ j ≤ k, p^b ∣ C(t, j)` iff `p^(b + ⌊log_p k⌋) ∣ t`. -/
private theorem prime_pow_dvd_choose_iff {p b k t : ℕ} (hp : p.Prime) (hb : 1 ≤ b)
    (hk : 1 ≤ k) :
    (∀ j, 1 ≤ j → j ≤ k → p ^ b ∣ t.choose j) ↔ p ^ (b + Nat.log p k) ∣ t := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact iff_of_true (fun j hj _ => by simp [Nat.choose_eq_zero_of_lt hj]) (dvd_zero _)
  rw [hp.pow_dvd_iff_le_factorization ht.ne']
  constructor
  · intro h
    set m := min (t.factorization p) (Nat.log p k)
    have hpm : p ^ m ∣ t := (Nat.pow_dvd_pow p (min_le_left _ _)).trans (Nat.ordProj_dvd t p)
    have hm0 : 0 < p ^ m := pow_pos hp.pos m
    have hmt : p ^ m ≤ t := Nat.le_of_dvd ht hpm
    have h0 : ((t - 1).choose (p ^ m - 1)).factorization p = 0 := by
      rw [Nat.factorization_choose hp (by omega) (Nat.lt_succ_self _), Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro i _
      have hd : p ^ m ∣ t - 1 - (p ^ m - 1) :=
        (show t - 1 - (p ^ m - 1) = t - p ^ m by omega) ▸ Nat.dvd_sub hpm dvd_rfl
      rcases le_or_gt i m with him | hmi
      · have := Nat.mod_lt (p ^ m - 1) (pow_pos hp.pos i)
        rw [Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow p him).trans hd)]
        omega
      · have hpi := Nat.pow_dvd_pow p hmi.le
        have hgap := Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.mod_lt _ (pow_pos hp.pos i)))
          (Nat.dvd_sub hpi ((Nat.dvd_mod_iff hpi).2 hd))
        have hmod : (p ^ m - 1) % p ^ i = p ^ m - 1 :=
          Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right hp.one_lt hmi))
        omega
    have key := Nat.add_one_mul_choose_eq (t - 1) (p ^ m - 1)
    rw [Nat.sub_add_cancel ht, Nat.sub_add_cancel hm0] at key
    have hC : t.choose (p ^ m) ≠ 0 := (Nat.choose_pos hmt).ne'
    have hv := congrArg (·.factorization p) key
    rw [Nat.factorization_mul ht.ne' (Nat.choose_pos (by omega)).ne',
      Nat.factorization_mul hC hm0.ne', add_apply, add_apply, h0,
      Nat.factorization_pow_self hp] at hv
    have hb' := (hp.pow_dvd_iff_le_factorization hC).1 (h _ hm0 ((Nat.pow_le_pow_right hp.pos
      (min_le_right _ _)).trans (Nat.pow_log_le_self p (by omega))))
    omega
  · intro h j hj1 hjk
    rcases lt_or_ge t j with htj | hjt
    · simp [Nat.choose_eq_zero_of_lt htj]
    rw [hp.pow_dvd_iff_le_factorization (Nat.choose_pos hjt).ne']
    have := Nat.factorization_le_factorization_choose_add (p := p) hjt (by omega)
    have := Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p (by omega)).trans hjk)
    omega

private theorem period_dvd_iff {k M t : ℕ} (hM : 0 < M) (hk : 1 ≤ k) :
    period k M ∣ t ↔ ∀ p, p.Prime → p ∣ M → p ^ (M.factorization p + Nat.log p k) ∣ t := by
  have hg : Nat.gcd (Nat.lcmUpto k) (M ^ k) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (Nat.lcmUpto_pos k)).ne'
  have hfac : ∀ p, (period k M).factorization p =
      if p.Prime ∧ p ∣ M then M.factorization p + Nat.log p k else 0 := fun p => by
    by_cases hp : p.Prime
    · rw [period, Nat.factorization_mul hM.ne' hg,
        Nat.factorization_gcd (Nat.lcmUpto_ne_zero k) (pow_ne_zero _ hM.ne'), add_apply,
        Finsupp.inf_apply, Nat.factorization_lcmUpto k hp, Nat.factorization_pow,
        smul_apply, smul_eq_mul]
      split_ifs with h
      · have h1 := (hp.dvd_iff_one_le_factorization hM.ne').1 h.2
        have h2 := Nat.log_lt_self p (by omega : k ≠ 0)
        rw [min_eq_left (by nlinarith)]
      · simp [Nat.factorization_eq_zero_of_not_dvd (fun hd => h ⟨hp, hd⟩)]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp, hp]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp
  have hP0 : period k M ≠ 0 := Nat.mul_ne_zero hM.ne' hg
  rw [← Nat.factorization_le_iff_dvd hP0 ht.ne', Finsupp.le_def]
  refine forall_congr' fun p => ?_
  rw [hfac p]
  split_ifs with h
  · simp [h.1, h.2, h.1.pow_dvd_iff_le_factorization ht.ne']
  · exact iff_of_true (Nat.zero_le _) fun hp hd => absurd ⟨hp, hd⟩ h

private theorem dvd_choose_iff {M k : ℕ} (hM : 0 < M) (hk : 1 ≤ k) (t : ℕ) :
    (∀ i < k, M ∣ (t + i).choose (i + 1)) ↔ period k M ∣ t := by
  rw [dvd_choose_add_iff, period_dvd_iff hM hk]
  refine ⟨fun h p hp hpM => (prime_pow_dvd_choose_iff hp
      ((hp.dvd_iff_one_le_factorization hM.ne').1 hpM) hk).1
      fun j hj1 hjk => (Nat.ordProj_dvd M p).trans (h j hj1 hjk),
    fun h j hj1 hjk => (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2 fun p c hp hpc => ?_⟩
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · simp
  have hpM : p ∣ M := (dvd_pow_self p hc.ne').trans hpc
  have hcle : c ≤ M.factorization p := (hp.pow_dvd_iff_le_factorization hM.ne').1 hpc
  exact (Nat.pow_dvd_pow p hcle).trans
    ((prime_pow_dvd_choose_iff hp (by omega) hk).2 (h p hp hpM) j hj1 hjk)

private theorem dvd_mul_iff_div_gcd {M : ℕ} (hM : 0 < M) (F c : ℕ) :
    M ∣ F * c ↔ M / Nat.gcd F M ∣ c := by
  set g := Nat.gcd F M
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right F hM
  have e1 : F / g * g = F := Nat.div_mul_cancel (Nat.gcd_dvd_left F M)
  have e2 : M / g * g = M := Nat.div_mul_cancel (Nat.gcd_dvd_right F M)
  conv_lhs => rw [← e1, ← e2]
  rw [mul_right_comm, Nat.mul_dvd_mul_iff_right hg0,
    Nat.Coprime.dvd_mul_left (Nat.coprime_div_gcd_div_gcd hg0).symm]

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
      period k (M / Nat.gcd F M) ∣ t := fun t => by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← runState_const, ← dvd_choose_iff hM' hk]
    have hmap := (map_acc_runState (t := t) (reset k) 1 (fun _ => F) (fun _ => F)
      (by simp [reset, hM]) (fun _ => by simp)).trans (accForm_reset M t F k 0 _ (by simp) rfl)
    have hacc : (∀ u ∈ runState (step M) (fun _ => F) (reset k) t, u.acc = 0) ↔
        ∀ i < k, M / Nat.gcd F M ∣ (t + i).choose (i + 1) := by
      rw [← List.forall_mem_map (f := Stage.acc) (P := (· = 0)), hmap]
      simp [← Nat.dvd_iff_mod_eq_zero, dvd_mul_iff_div_gcd hM]
    rw [← hacc]
    exact ⟨fun h u hu => congrArg Stage.acc (List.mem_replicate.1 (h ▸ hu)).2,
      runState_reset_eq_reset hM k _ t⟩
  exact Nat.dvd_antisymm (Function.IsPeriodicPt.minimalPeriod_dvd ((hper _).2 dvd_rfl))
    ((hper _).1 (Function.isPeriodicPt_minimalPeriod _ _))

/-- **The output is periodic** with the period of the state. It has no smaller positive period,
even from cycle `k` on: by `MASH.runOutput_add_eq_iff` the output is `t`-periodic from cycle `k`
on only if the accumulators are back at zero after `t` cycles, and from the reset state that
happens only at the multiples of this period (as in the proof of `MASH.minimalPeriod_reset`). -/
theorem output_add_period {M : ℕ} (hM : 0 < M) (F : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Function.Periodic (runOutput (step M) (fun _ => F) (reset k))
      (period k (M / Nat.gcd F M)) := fun n => by
  simp only [runOutput, runState_const]
  rw [← minimalPeriod_reset hM F hk, Function.iterate_add_minimalPeriod_eq]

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
  rw [period, mul_assoc, Nat.gcd_rec, Nat.pow_mod, ← Nat.mod_mod_of_dvd M hL, ← Nat.pow_mod,
    ← Nat.gcd_rec, key k (by interval_cases k <;> simp) (M % 12) (Nat.mod_lt _ (by norm_num))]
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
  rw [map_acc_runState s 1 (fun _ => F) _ hs (fun _ => by simp), accForm_eq_self_iff hs]
  intro i hi
  exact Finset.dvd_sum fun j hj => Dvd.dvd.mul_left
    ((dvd_choose_iff hM hk _).2 (dvd_mul_left _ q) j (by simp at hj; omega)) _

private theorem runOutput_eq_of_map_acc_mod {M : ℕ} : ∀ (x : ℕ → ℕ) {s₁ s₂ : List Stage},
    s₁.map (fun u => u.acc % M) = s₂.map (fun u => u.acc % M) → ∀ n, s₁.length ≤ n →
      runOutput (step M) x s₁ n = runOutput (step M) x s₂ n
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, h, _, _ | _, _ :: _, [], h, _, _ => by simp at h
  | _, _ :: _, _ :: _, _, 0, hn => by simp at hn
  | x, u₁ :: ss₁, u₂ :: ss₂, h, n + 1, hn => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ha : ∀ m, accum M u₁.acc x (m + 1) = accum M u₂.acc x (m + 1) := fun m => by
      induction m with
      | zero => simp [accum, Nat.add_mod, h.1]
      | succ m ih =>
        change (accum M u₁.acc x (m + 1) + x (m + 1)) % M =
          (accum M u₂.acc x (m + 1) + x (m + 1)) % M
        rw [ih]
    simp only [runOutput_cons, ha, prev]
    rw [runOutput_eq_of_map_acc_mod _ h.2 (n + 1) (by simp at hn; omega),
      runOutput_eq_of_map_acc_mod _ h.2 n (by simpa using hn)]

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
  | _, [], _ :: _, h, _, _ | _, _ :: _, [], h, _, _ => by simp at h
  | _, _ :: _, _ :: _, _, 0, hn => by simp at hn
  | x, u₁ :: ss₁, u₂ :: ss₂, h, n + 1, hn => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [runState_cons, h.1, prev]
    rw [runState_eq_of_map_acc _ h.2 (n + 1) (by simp at hn; omega),
      runOutput_eq_of_map_acc _ h.2 n (by simpa using hn)]

/-- **Output range with arbitrary registers.** For order `k + 1`, inputs `x n ≤ M` and
accumulators below `M`, every output from cycle `k + 1` on lies in `[1 − 2^k, 2^k]`, whatever the
registers hold. (Before that, a register can push the output out: the last register enters the
output up to cycle `k`.) -/
theorem output_mem_Icc_of_le {M : ℕ} {x : ℕ → ℕ} (hx : ∀ n, x n ≤ M) {k : ℕ} {s : List Stage}
    (hk : s.length = k + 1) (hacc : ∀ t ∈ s, t.acc < M) {n : ℕ} (hn : k + 1 ≤ n) :
    runOutput (step M) x s n ∈ Set.Icc (1 - 2 ^ k : ℤ) (2 ^ k) := by
  rw [runOutput_eq_of_map_acc x (s₂ := s.map fun u => ⟨u.acc, 0⟩)
    (by simp [Function.comp_def]) n (by omega)]
  exact output_mem_Icc hx (by simpa using hk) (by simpa using hacc) (by simp) n

/-- **From any seed, the period divides `MASH.period`.** For `0 < M`, a constant input `F` and any
state of order `k` with accumulators below `M` (registers arbitrary), the run is periodic from
cycle `k` on, and its minimal period divides `MASH.period k M`. -/
theorem minimalPeriod_runState_dvd {M : ℕ} (hM : 0 < M) (F : ℕ) {s : List Stage}
    (hs : ∀ u ∈ s, u.acc < M) {n : ℕ} (hn : s.length ≤ n) :
    Function.minimalPeriod (fun s => (step M F s).2) (runState (step M) (fun _ => F) s n) ∣
      period s.length M := by
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  have h : (runState (step M) (fun _ => F) s (period s.length M)).map Stage.acc = s.map Stage.acc :=
    by simpa using map_acc_runState_period hM F hs 1
  change (fun s => (step M F s).2)^[period s.length M] (runState (step M) (fun _ => F) s n) = _
  conv_lhs => rw [runState_const, ← Function.iterate_add_apply, add_comm, ← runState_const,
    runState_add]
  exact runState_eq_of_map_acc _ h n (by simpa using hn)

private theorem period_two_pow {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    period k (2 ^ n) = 2 ^ (n + Nat.log 2 k) := by
  refine Nat.dvd_antisymm ((period_dvd_iff (by positivity) hk).2 fun p hp hpM => ?_) ?_
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hpM)
    rw [Nat.factorization_pow_self Nat.prime_two]
  · have := (period_dvd_iff (M := 2 ^ n) (by positivity) hk).1 dvd_rfl 2 Nat.prime_two
      (dvd_pow_self 2 (by omega))
    rwa [Nat.factorization_pow_self Nat.prime_two] at this

/-! ### Odd seeds across orders -/

private theorem choose_two_mul (t : ℕ) : (t + 1).choose 2 * 2 = (t + 1) * t := by
  have := Nat.add_one_mul_choose_eq t 1
  simp only [Nat.choose_one_right] at this
  linarith

private theorem not_two_pow_dvd_mul_odd {m x : ℕ} (hm : 1 ≤ m) (hx : Odd x) :
    ¬ 2 ^ m ∣ 2 ^ (m - 1) * x := by
  rw [show 2 ^ m = 2 ^ (m - 1) * 2 by rw [← pow_succ, Nat.sub_add_cancel hm],
    Nat.mul_dvd_mul_iff_left (by positivity)]
  exact fun h => (Nat.not_even_iff_odd.2 hx) (even_iff_two_dvd.2 h)

private theorem choose_add_mod_two {c t r : ℕ} (ht : 2 ^ c ∣ t) (hr : r < 2 ^ c) :
    (t + r).choose r % 2 = 1 := by
  induction c generalizing t r with
  | zero =>
    obtain rfl : r = 0 := by simpa using hr
    simp
  | succ c ih =>
    obtain ⟨t', rfl⟩ : 2 ∣ t := (dvd_pow_self 2 (by omega)).trans ht
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := 2 * t' + r) (k := r)
    rw [show (2 * t' + r) % 2 = r % 2 by omega, show (2 * t' + r) / 2 = t' + r / 2 by omega,
      Nat.choose_self, one_mul] at h
    rw [h, ih (Nat.dvd_of_mul_dvd_mul_left two_pos (by rwa [← pow_succ']))
      (by rw [pow_succ] at hr; omega)]

private theorem choose_eq_two_pow_mul_odd {a c r w : ℕ} (hr : r + 1 = 2 ^ c) (hca : c ≤ a)
    (hw : Odd w) : ∃ v, Odd v ∧ (2 ^ a * w + r).choose (r + 1) = 2 ^ (a - c) * v := by
  refine ⟨(2 ^ a * w + r).choose r * w,
    (Nat.odd_iff.2 (choose_add_mod_two (Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 hca) w)
      (by omega))).mul hw, ?_⟩
  have e := Nat.choose_succ_right_eq (2 ^ a * w + r) r
  rw [Nat.add_sub_cancel] at e
  apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < r + 1)
  rw [e, hr, show 2 ^ a = 2 ^ (a - c) * 2 ^ c by rw [← pow_add, Nat.sub_add_cancel hca]]
  ring

private theorem two_pow_dvd_choose_of_dvd {m c r t : ℕ} (hr : r + 1 = 2 ^ c)
    (ht : 2 ^ (m + c) ∣ t) : 2 ^ m ∣ (t + r).choose (r + 1) := by
  refine Nat.dvd_of_mul_dvd_mul_right (by omega : 0 < r + 1) ?_
  rw [Nat.choose_succ_right_eq, Nat.add_sub_cancel, hr, ← pow_add]
  exact Dvd.dvd.mul_left ht _

private theorem two_pow_dvd_choose_succ {n c r t : ℕ} (hc : 1 ≤ c) (hr : r + 1 = 2 ^ c)
    (ht : 2 ^ n ∣ t) : 2 ^ n ∣ (t + (r + 1)).choose (r + 1 + 1) := by
  have hodd : Odd (r + 1 + 1) := hr ▸ (Nat.even_pow.2 ⟨even_two, by omega⟩).add_one
  refine (Nat.Coprime.pow_left n (Nat.coprime_two_left.2 hodd)).dvd_of_dvd_mul_right ?_
  rw [Nat.choose_succ_right_eq, Nat.add_sub_cancel]
  exact Dvd.dvd.mul_left ht _

private theorem two_pow_dvd_choose_of_lt {n r t j : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (ht : 2 ^ (n + Nat.log 2 r) ∣ t) (hj : j < r) : 2 ^ n ∣ (t + j).choose (j + 1) :=
  (dvd_choose_iff (M := 2 ^ n) (by positivity) hr t).2 (by rwa [period_two_pow hr hn]) j hj

private theorem log_of_succ_eq_two_pow {c r : ℕ} (hc : 1 ≤ c) (hr : r + 1 = 2 ^ c) :
    Nat.log 2 r = c - 1 := by
  have : 2 ^ (c - 1) * 2 = 2 ^ c := by rw [← pow_succ, Nat.sub_add_cancel hc]
  have : 1 ≤ 2 ^ (c - 1) := Nat.one_le_two_pow
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)

private theorem not_dvd_stage_sum {n a w r : ℕ} (hn : 1 ≤ n) (hw : Odd w) (ha : n + 1 ≤ a)
    (hrc : r + 1 = 2 ^ (a + 1 - n)) (g : ℕ → ℕ) (hg : Odd (g r)) {E : ℕ} (hE : 2 ^ n ∣ E) :
    ¬ 2 ^ n ∣ ∑ j ∈ Finset.range (r + 1), g j * (2 ^ a * w + j).choose (j + 1) + E := by
  intro hd
  obtain ⟨v, hv, hB⟩ := choose_eq_two_pow_mul_odd (a := a) (w := w) hrc (by omega) hw
  have h2a : 2 ≤ 2 ^ (a + 1 - n) := Nat.le_self_pow (by omega) 2
  have hlow : 2 ^ n ∣ ∑ j ∈ Finset.range r, g j * (2 ^ a * w + j).choose (j + 1) :=
    Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (two_pow_dvd_choose_of_lt hn (by omega)
      (by rw [log_of_succ_eq_two_pow (by omega) hrc, show n + (a + 1 - n - 1) = a by omega]
          exact Dvd.intro w rfl) (Finset.mem_range.1 hj)) _
  rw [Finset.sum_range_succ, hB, show a - (a + 1 - n) = n - 1 by omega, add_assoc] at hd
  have hd' := (Nat.dvd_add_left hE).1 ((Nat.dvd_add_right hlow).1 hd)
  exact not_two_pow_dvd_mul_odd hn (hg.mul hv) (by rwa [mul_left_comm] at hd')

private theorem dvd_stage_sum_of_even {n F k t : ℕ} (hn : 1 ≤ n) (hF : Even F)
    (g : ℕ → ℕ → ℕ) (hg : ∀ i ≤ k, g i i = F) (h : 2 ^ (n + Nat.log 2 k) ∣ t) {i : ℕ}
    (hi : i < k + 1) : 2 ^ n ∣ ∑ j ∈ Finset.range (1 + i), g i j * (t + j).choose (j + 1) := by
  set e := Nat.log 2 k
  obtain ⟨r, hr1⟩ : ∃ r, r + 1 = 2 ^ (e + 1) := ⟨_, Nat.sub_add_cancel Nat.one_le_two_pow⟩
  have hlt : k < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2e : 2 ≤ 2 ^ (e + 1) := Nat.le_self_pow (by omega) 2
  refine Finset.dvd_sum fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  by_cases hjr : j < r
  · refine Dvd.dvd.mul_left (two_pow_dvd_choose_of_lt hn (by omega) ?_ hjr) _
    rwa [log_of_succ_eq_two_pow (by omega) hr1, Nat.add_sub_cancel]
  · obtain ⟨F', rfl⟩ := hF.two_dvd
    rw [show j = r by omega, show i = r by omega, hg r (by omega),
      show n = n - 1 + 1 by omega, pow_succ', mul_assoc]
    exact Nat.mul_dvd_mul_left 2 (Dvd.dvd.mul_left (two_pow_dvd_choose_of_dvd hr1
      (by rwa [show n - 1 + (e + 1) = n + e by omega])) _)

private theorem le_of_odd_three_stages {n F σ₁ σ₂ a w : ℕ} (hn : 1 ≤ n) (hodd : Odd σ₁)
    (hw : Odd w) (h1 : 2 ^ n ∣ F * (2 ^ a * w))
    (h2 : 2 ^ n ∣ σ₁ * (2 ^ a * w) + F * (2 ^ a * w + 1).choose 2)
    (h3 : 2 ^ n ∣ σ₂ * (2 ^ a * w) + σ₁ * (2 ^ a * w + 1).choose 2 +
      F * (2 ^ a * w + 2).choose 3) : n + 1 ≤ a := by
  refine Nat.lt_of_not_ge fun ha => ?_
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · simp only [pow_zero, one_mul] at h1 h2
    have hF : 2 ∣ F := (Nat.coprime_two_left.2 hw).dvd_of_dvd_mul_right
      ((dvd_pow_self 2 (by omega)).trans h1)
    exact (Nat.not_even_iff_odd.2 (hodd.mul hw)) <| even_iff_two_dvd.2 <|
      (Nat.dvd_add_left (Dvd.dvd.mul_right hF _)).1 ((dvd_pow_self 2 (by omega)).trans h2)
  · obtain ⟨v, hv, hC2⟩ := choose_eq_two_pow_mul_odd (c := 1) (r := 1) rfl hapos hw
    have hF3 : 2 ^ a ∣ F * (2 ^ a * w + 2).choose 3 :=
      Dvd.dvd.mul_left (two_pow_dvd_choose_succ (n := a) (c := 1) (r := 1) le_rfl rfl ⟨w, rfl⟩) F
    have h8 := (Nat.dvd_add_right (Dvd.dvd.mul_left ⟨w, rfl⟩ σ₂)).1
      ((Nat.dvd_add_left hF3).1 ((Nat.pow_dvd_pow 2 ha).trans h3))
    exact not_two_pow_dvd_mul_odd hapos (hodd.mul hv) (by rwa [hC2, mul_left_comm] at h8)

/-- **Order 1: the period does not depend on the seed.** For a single accumulator with seed
below `M`, the accumulator is back at its seed exactly at the multiples of `M / gcd F M`; an odd
seed does not help. -/
theorem map_acc_runState_eq_iff_order_one {M : ℕ} (F : ℕ) {u : Stage} (hu : u.acc < M) (t : ℕ) :
    (runState (step M) (fun _ => F) [u] t).map Stage.acc = [u.acc] ↔ M / Nat.gcd F M ∣ t := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hu
  simp only [runState_cons, runState_nil, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  rw [accum_eq hu, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm t F,
    add_mod_eq_iff_dvd hu, dvd_mul_iff_div_gcd hM]

private theorem acc_two_eq_iff {M F : ℕ} {u₁ u₂ : Stage} (h₁ : u₁.acc < M) (h₂ : u₂.acc < M)
    (t : ℕ) :
    (runState (step M) (fun _ => F) [u₁, u₂] t).map Stage.acc = [u₁.acc, u₂.acc] ↔
      M ∣ F * t ∧ M ∣ u₁.acc * t + F * (t + 1).choose 2 := by
  rw [map_acc_runState _ 1 (fun _ => F) _ (by simp [h₁, h₂]) (fun _ => by simp)]
  simp [accForm, consF, Finset.sum_range_succ, add_mod_eq_iff_dvd h₁, add_mod_eq_iff_dvd h₂]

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
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  have hs : ∀ u ∈ [u₁, u₂], u.acc < 2 ^ n := fun u hu => by
    have hm : u.acc ∈ [u₁.acc, u₂.acc] := by simpa using List.mem_map_of_mem (f := Stage.acc) hu
    rw [← h, List.mem_map] at hm
    obtain ⟨v, hv, hvu⟩ := hm
    exact hvu ▸ step_acc_lt (pow_pos two_pos n) _ _ v hv
  obtain ⟨h1, h2⟩ := (acc_two_eq_iff (hs u₁ (by simp)) (hs u₂ (by simp)) _).1 h
  cases n with
  | zero => simp
  | succ m =>
    have h3 : 2 ^ (m + 1) ∣ 2 * (u₁.acc * (t' + 1)) + F * (t' + 1) * (t' + 2) := by
      have hc := choose_two_mul (t' + 1)
      have hmul := Dvd.dvd.mul_left h2 2
      have heq : 2 * (u₁.acc * (t' + 1) + F * (t' + 1 + 1).choose 2) =
          2 * (u₁.acc * (t' + 1)) + F * (t' + 1) * (t' + 2) := by
        rw [show 2 * (u₁.acc * (t' + 1) + F * (t' + 1 + 1).choose 2) =
          2 * (u₁.acc * (t' + 1)) + F * ((t' + 1 + 1).choose 2 * 2) by ring, hc]
        ring
      rwa [heq] at hmul
    have h4 := (Nat.dvd_add_left (Dvd.dvd.mul_right h1 _)).1 h3
    rw [pow_succ', Nat.mul_dvd_mul_iff_left two_pos] at h4
    exact (Nat.Coprime.pow_left m (Nat.coprime_two_left.2 hodd)).dvd_of_dvd_mul_left h4

/-- The minimum of the order-2 row is attained as a return period: with input `2` and seeds
`(1, 0)`, the accumulators of the second-order MASH with modulus `2^n` (`n ≥ 2`) return exactly
at the multiples of `2^(n-1)`, a quarter of the maximal period `2^(n+1)`. -/
theorem map_acc_runState_eq_iff_order_two_two {n : ℕ} (hn : 2 ≤ n) (t : ℕ) :
    (runState (step (2 ^ n)) (fun _ => 2) [⟨1, 0⟩, ⟨0, 0⟩] t).map Stage.acc = [1, 0] ↔
      2 ^ (n - 1) ∣ t := by
  refine ⟨two_pow_dvd_of_map_acc_runState_order_two 2 (by decide), ?_⟩
  rintro ⟨w, rfl⟩
  rw [acc_two_eq_iff (Nat.one_lt_two_pow (by omega)) (pow_pos two_pos _)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have e2 := choose_two_mul (2 ^ (m + 1) * w)
  simp only [show m + 2 - 1 = m + 1 by omega]
  refine ⟨⟨w, by ring⟩, ⟨w * (2 ^ m * w + 1), ?_⟩⟩
  rw [mul_comm 2, e2]
  ring

/-- The maximum of the order-2 row as a return period: with an odd input, the accumulators of the
second-order MASH with modulus `2^n` return exactly at the multiples of the maximal period
`2^(n+1)`, from every seed. -/
theorem map_acc_runState_eq_iff_order_two_odd {n F : ℕ} (hn : 1 ≤ n) (hF : Odd F)
    {u₁ u₂ : Stage} (h₁ : u₁.acc < 2 ^ n) (h₂ : u₂.acc < 2 ^ n) (t : ℕ) :
    (runState (step (2 ^ n)) (fun _ => F) [u₁, u₂] t).map Stage.acc = [u₁.acc, u₂.acc] ↔
      2 ^ (n + 1) ∣ t := by
  rw [acc_two_eq_iff h₁ h₂]
  constructor
  · rintro ⟨h1, h2⟩
    have hFc : Nat.Coprime (2 ^ n) F := Nat.Coprime.pow_left n (Nat.coprime_two_left.2 hF)
    have d1 : 2 ^ n ∣ t := hFc.dvd_of_dvd_mul_left h1
    have d2 : 2 ^ n ∣ (t + 1).choose 2 :=
      hFc.dvd_of_dvd_mul_left ((Nat.dvd_add_right (Dvd.dvd.mul_left d1 _)).1 h2)
    have hP : period 2 (2 ^ n) = 2 ^ (n + 1) := by
      rw [period_two_pow (by norm_num) hn, show Nat.log 2 2 = 1 by decide]
    rw [← hP]
    refine (dvd_choose_iff (M := 2 ^ n) (by positivity) (by norm_num) t).1 fun i hi => ?_
    interval_cases i
    · simpa using d1
    · simpa using d2
  · rintro ⟨q, rfl⟩
    have hd : 2 ^ n ∣ 2 ^ (n + 1) * q := Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) q
    exact ⟨Dvd.dvd.mul_left hd F, dvd_add (Dvd.dvd.mul_left hd _)
      (Dvd.dvd.mul_left (two_pow_dvd_choose_of_dvd (c := 1) (r := 1) rfl (Dvd.intro q rfl)) F)⟩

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
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    have : u.acc = 0 := by simpa using hs u (by simp)
    simp [this] at hodd
  rw [map_acc_runState _ 1 (fun _ => F) _ hs (fun _ => by simp), accForm_eq_self_iff hs,
    List.length_cons]
  have hF : ∀ i ≤ ss.length, chainF (fun _ => F) (u :: ss) i i = F := fun i hi => by
    simpa using chainF_add (fun _ => F) (u :: ss) i 0 (by simp; omega)
  have hσ : ∀ i ≤ ss.length, chainF (fun _ => F) (u :: ss) (i + 1) i = u.acc :=
    fun i hi => chainF_first _ u ss hi
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact dvd_zero _
    obtain ⟨a, w, hw, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd ht.ne' 2 (by norm_num)
    have hwodd : Odd w := Nat.odd_iff.2 (Nat.two_dvd_ne_zero.1 hw)
    have ha : n + 1 ≤ a := le_of_odd_three_stages hn hodd hwodd
      (by simpa [Finset.sum_range_succ, hF 0 (by omega)] using h 0 (by omega))
      (by simpa [Finset.sum_range_succ, hσ 0 (by omega), hF 1 (by omega)] using h 1 (by omega))
      (by simpa [Finset.sum_range_succ, hσ 1 (by omega), hF 2 (by omega)] using h 2 (by omega))
    obtain ⟨r, hrc⟩ : ∃ r, r + 1 = 2 ^ (a + 1 - n) :=
      ⟨_, Nat.sub_add_cancel Nat.one_le_two_pow⟩
    have hkc : ss.length < r + 1 := by
      by_contra hlt
      have hst := h (r + 1) (by omega)
      rw [show 1 + (r + 1) = r + 1 + 1 by omega, Finset.sum_range_succ, hF _ (by omega)] at hst
      exact not_dvd_stage_sum hn hwodd ha hrc _ (by rwa [hσ _ (by omega)])
        (Dvd.dvd.mul_left (two_pow_dvd_choose_succ (by omega) hrc
          (Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by omega)) w)) F) hst
    have hlog : ∀ m, 0 < m → m < r + 1 → 2 ^ (n + Nat.log 2 m) ∣ 2 ^ a * w := fun m hm0 hm =>
      Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 (by
        have := Nat.log_lt_of_lt_pow hm0.ne' (hrc ▸ hm)
        omega)) w
    split_ifs with hFo
    · refine hlog _ (by omega) (lt_of_le_of_ne (by omega) fun hkeq => ?_)
      have hst := h r (by omega)
      rw [add_comm 1 r, ← add_zero (Finset.sum _ _)] at hst
      exact not_dvd_stage_sum hn hwodd ha hrc _ (by rwa [hF _ (by omega)]) (dvd_zero _) hst
    · exact hlog _ (by omega) hkc
  · intro h i hi
    split_ifs at h with hFo
    · exact Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (two_pow_dvd_choose_of_lt hn
        (by omega) h (by simp at hj; omega)) _
    · exact dvd_stage_sum_of_even hn (Nat.not_odd_iff_even.1 hFo) _ hF h hi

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
  have h := map_acc_runState_eq_iff_of_odd_seed (n := n) (F := F) (u := u₁) (ss := [u₂, u₃])
    le_rfl (by simp [h₁, h₂, h₃]) hodd t
  split_ifs at h <;> simpa [show Nat.log 2 3 = 1 by decide, show Nat.log 2 2 = 1 by decide] using h

/-! ### Output periods from any state -/

private theorem add_eq_of_bounded {u : ℕ → ℤ} {B : ℤ} {N t : ℕ} (hb : ∀ n, N ≤ n → |u n| ≤ B)
    (hd : ∀ n, N ≤ n → u (n + 1 + t) - u (n + t) = u (n + 1) - u n) :
    ∀ n, N ≤ n → u (n + t) = u n := by
  set c := u (N + t) - u N
  have hv : ∀ n, N ≤ n → u (n + t) - u n = c := fun n hn =>
    Nat.le_induction rfl (fun k hk ih => by linarith [hd k hk]) n hn
  have hm : ∀ m : ℕ, u (N + m * t) = u N + m * c := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show N + (m + 1) * t = N + m * t + t by ring]
      push_cast
      linarith [hv (N + m * t) (by omega)]
  have h0 : c = 0 := by
    by_contra hne
    have hB : 0 ≤ B := le_trans (abs_nonneg _) (hb N le_rfl)
    have h1 := abs_le.1 (hb (N + (2 * B.toNat + 1) * t) (by omega))
    have h2 := abs_le.1 (hb N le_rfl)
    rw [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Int.toNat_of_nonneg hB] at h1
    rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
  exact fun n hn => by linarith [hv n hn]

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
        simpa [runState_cons] using h n (by simpa using hn)
      · have hne₂ : ss₂ ≠ [] := List.length_pos_iff.1 (hl ▸ List.length_pos_iff.2 hne)
        have hsub := map_acc_eq_of_lastAcc ss₁ ss₂ hl hne _ _ N (fun n hn => by
          have := h n hn
          rwa [runState_cons, runState_cons,
            lastAcc_cons _ (by simp [← List.length_pos_iff, List.length_pos_iff.2 hne]),
            lastAcc_cons _ (by simp [← List.length_pos_iff, List.length_pos_iff.2 hne₂])] at this)
        intro n hn
        exact ⟨by simpa only [accum, Nat.mod_mod] using (hsub n hn).2, (hsub n hn).1⟩
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn; omega⟩
    have h1 := key n (by simp at hn; omega)
    have h2 := key (n + 1) (by simp at hn; omega)
    refine ⟨by simp [runState_cons, h2.1, h2.2], ?_⟩
    have e : (accum M u₁.acc x₁ (n + 1) + x₁ (n + 1)) % M =
        (accum M u₂.acc x₂ (n + 1) + x₂ (n + 1)) % M := h2.1
    rw [← h1.1] at e
    exact Nat.ModEq.add_left_cancel' _ e

private theorem map_acc_step_inj {M : ℕ} : ∀ {F : ℕ} {a b : List Stage},
    (∀ v ∈ a, v.acc < M) → (∀ v ∈ b, v.acc < M) →
      (step M F a).2.map Stage.acc = (step M F b).2.map Stage.acc →
        a.map Stage.acc = b.map Stage.acc
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, _, _, h | _, _ :: _, [], _, _, h => by
    have := congrArg List.length h
    simp at this
  | F, u :: a, v :: b, ha, hb, h => by
    simp only [List.mem_cons, forall_eq_or_imp, step, List.map_cons, List.cons.injEq] at ha hb h ⊢
    have huv : u.acc = v.acc := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] using
        Nat.ModEq.add_right_cancel' F h.1
    exact ⟨huv, map_acc_step_inj ha.2 hb.2 (huv ▸ h.2)⟩

private theorem lastAcc_add_eq_of_runOutput {M F : ℕ} (hM : 0 < M) {u : Stage} {ss : List Stage}
    {t : ℕ} (hy : ∀ n, ss.length + 1 ≤ n → runOutput (step M) (fun _ => F) (u :: ss) (n + t) =
      runOutput (step M) (fun _ => F) (u :: ss) n) (n : ℕ) (hn : ss.length + 1 ≤ n) :
    lastAcc (runState (step M) (fun _ => F) (u :: ss) (n + t + 1)) =
      lastAcc (runState (step M) (fun _ => F) (u :: ss) (n + 1)) := by
  set k := ss.length + 1
  set e : ℕ → ℤ := fun m => (lastAcc (runState (step M) (fun _ => F) (u :: ss) (m + 1)) : ℤ)
  have hb : ∀ m, |coeff m (mk e)| ≤ M := fun m => by
    have := lastAcc_lt hM (step_acc_lt hM F (runState (step M) (fun _ => F) (u :: ss) m))
    simp only [coeff_mk, e, runState_succ, abs_le]
    omega
  have hpeel : ∀ j,
      (∀ m, k ≤ m → coeff (m + t) ((1 - X) ^ j * mk e) = coeff m ((1 - X) ^ j * mk e)) →
      ∀ m, k ≤ m → coeff (m + t) (mk e) = coeff m (mk e) := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      exact fun hj => ih (add_eq_of_bounded (fun m _ => abs_coeff_one_sub_X_pow_le hb j m)
        fun m hm => by simpa only [pow_succ', mul_assoc, Nat.add_right_comm m 1 t,
          coeff_succ_one_sub_X_mul] using hj (m + 1) (by omega))
  have hD : ∀ m, k ≤ m → coeff m ((1 - X) ^ k * mk e) =
      F - M * runOutput (step M) (fun _ => F) (u :: ss) m := fun m hm => by
    have := congrArg (coeff m) (noise_transfer_state M u ss (fun _ => F))
    simp only [coeff_mk, map_sub, map_add, coeff_transientPoly M (u :: ss) m (by simp; omega),
      add_zero] at this
    linarith
  have := hpeel k (fun m hm => by rw [hD (m + t) (by omega), hD m hm, hy m hm]) n hn
  simp only [coeff_mk, e] at this
  exact_mod_cast this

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
  refine ⟨fun hy => ?_, fun h n hn => ?_⟩
  · obtain _ | ⟨u, ss⟩ := s
    · simp
    have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hs u (by simp))
    have hlast : ∀ n, ss.length + 1 ≤ n →
        lastAcc (runState (step M) (fun _ => F) (runState (step M) (fun _ => F) (u :: ss) t)
          (n + 1)) = lastAcc (runState (step M) (fun _ => F) (u :: ss) (n + 1)) := fun n hn => by
      rw [← runState_add, Nat.add_right_comm n 1 t]
      exact lastAcc_add_eq_of_runOutput hM hy n hn
    have hacc := (map_acc_eq_of_lastAcc _ (u :: ss) (by simp) (by simp [← List.length_pos_iff])
      _ _ (ss.length + 1) hlast (ss.length + 1 + (ss.length + 1)) (by simp)).1
    rw [← runState_add] at hacc
    exact map_acc_runState_eq_of_add hM hs _ hacc
  · rw [runOutput, runOutput, runState_add, ← runOutput, ← runOutput,
      runOutput_eq_of_map_acc _ h n (by simpa using hn)]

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
  let u' : Stage := ⟨u.acc % 2 ^ n, 0⟩
  let ss' : List Stage := ss.map fun v => ⟨v.acc % 2 ^ n, 0⟩
  have hs' : ∀ v ∈ u' :: ss', v.acc < 2 ^ n := by
    simp only [u', ss', List.mem_cons, List.mem_map]
    rintro v (rfl | ⟨_, _, rfl⟩) <;> exact Nat.mod_lt _ (by positivity)
  have hodd' : Odd u'.acc := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [u', Nat.odd_iff, pow_succ] using hodd
  have heq : ∀ r, ss.length + 1 ≤ r → runOutput (step (2 ^ n)) (fun _ => F) (u :: ss) r =
      runOutput (step (2 ^ n)) (fun _ => F) (u' :: ss') r := fun r hr =>
    runOutput_eq_of_map_acc_mod _ (by simp [u', ss', Function.comp_def]) r (by simpa using hr)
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
      -(MASH.accum M a x n : ℤ) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hd := Nat.div_add_mod (MASH.accum M a x n + x n) M
      simp only [runState_succ, ih, step, sub_neg_eq_add, MASH.accum]
      rw [add_comm (x n : ℤ), ← Nat.cast_add, ← Int.natCast_div]
      omega
  rw [MASH.runOutput_cons, MASH.runOutput_nil, runOutput, hs]
  simp only [step, sub_neg_eq_add]
  rw [add_comm (x n : ℤ), ← Nat.cast_add, ← Int.natCast_div]
  cases n <;> simp [MASH.prev]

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

/-- Stepping `EFM2` shifts the previous error `e1` into the `e2` register. -/
@[simp, scoped grind =] theorem step_snd_e2 (M : ℕ) (x : ℤ) (s : State) :
    (step M x s).2.e2 = s.e1 := rfl

/-- The quantizer identity for one `EFM2` step: `M · y = x − 2 e1 + e2 + e1'`. -/
@[scoped grind =] theorem mul_step_fst (M : ℕ) (x : ℤ) (s : State) :
    (M : ℤ) * (step M x s).1 = x - 2 * s.e1 + s.e2 + (step M x s).2.e1 := by
  simp only [step]
  ring

/-- **Noise transfer of the second-order error-feedback modulator.** From the zero state and for
every input sequence, `M Y = X + (1 − z⁻¹)² E` as formal power series over `ℤ`, where `E` has
the errors of the cycles. -/
theorem noise_transfer (M : ℕ) (x : ℕ → ℤ) :
    mk (fun n => (M : ℤ) * runOutput (step M) x ⟨0, 0⟩ n) =
      mk x + (1 - X) ^ 2 * mk (fun n => (runState (step M) x ⟨0, 0⟩ (n + 1)).e1) := by
  ext n
  rw [pow_two, mul_assoc, coeff_mk, map_add, coeff_mk, runOutput]
  rcases n with _ | _ | n <;> grind [coeff_mk]

private theorem runState_mem {M : ℕ} (x : ℕ → ℤ) {s : State}
    (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0) (n : ℕ) :
    (-(M : ℤ) < (runState (step M) x s n).e1 ∧ (runState (step M) x s n).e1 ≤ 0) ∧
      (-(M : ℤ) < (runState (step M) x s n).e2 ∧ (runState (step M) x s n).e2 ≤ 0) := by
  have hM' : (0 : ℤ) < M := by omega
  induction n with
  | zero => exact ⟨hs1, hs2⟩
  | succ n ih =>
    refine ⟨?_, by grind⟩
    simp only [runState_succ, step]
    set v := x n - 2 * (runState (step M) x s n).e1 + (runState (step M) x s n).e2
    have := Int.emod_nonneg v hM'.ne'
    have := Int.emod_lt_of_pos v hM'
    have := Int.mul_ediv_add_emod v M
    omega

/-- **Output range of the second-order error-feedback modulator.** For `0 < M`, inputs in
`[0, M]` and initial errors in `(−M, 0]`, every output lies in `[−1, 2]`, the range of the
second-order MASH modulator. -/
theorem output_mem_Icc {M : ℕ} (hM : 0 < M) {x : ℕ → ℤ} (hx : ∀ n, 0 ≤ x n ∧ x n ≤ M)
    {s : State} (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0) (n : ℕ) :
    runOutput (step M) x s n ∈ Set.Icc (-1 : ℤ) 2 := by
  have hM' : (0 : ℤ) < M := by omega
  obtain ⟨⟨h1, h1'⟩, ⟨h2, h2'⟩⟩ := runState_mem x hs1 hs2 n
  have hxn := hx n
  simp only [runOutput, step, Set.mem_Icc]
  exact ⟨(Int.le_ediv_iff_mul_le hM').2 (by omega),
    Int.le_of_lt_add_one ((Int.ediv_lt_iff_lt_mul hM').2 (by omega))⟩

/-! ### Period of the second-order error-feedback modulator -/

private def macc (M : ℕ) (s : State) : List ℕ :=
  [((s.e2 - s.e1) % (M : ℤ)).toNat, ((-s.e1) % (M : ℤ)).toNat]

private def toMASH (M : ℕ) (s : State) : List MASH.Stage := (macc M s).map fun a => ⟨a, 0⟩

private theorem macc_step {M : ℕ} (hM : 0 < M) (x : ℕ) (s : State) {ss : List MASH.Stage}
    (h : ss.map MASH.Stage.acc = macc M s) :
    (MASH.step M x ss).2.map MASH.Stage.acc = macc M (step M (x : ℤ) s).2 := by
  rcases ss with _ | ⟨u₁, _ | ⟨u₂, _ | ⟨_, _⟩⟩⟩ <;>
    simp only [macc, List.map_cons, List.map_nil, List.cons.injEq, reduceCtorEq, and_true,
      and_false] at h
  set q := ((x : ℤ) - 2 * s.e1 + s.e2) / M
  have c₁ : (((u₁.acc + x) % M : ℕ) : ℤ) = (s.e1 - (M * q - (x - 2 * s.e1 + s.e2))) % M := by
    push_cast
    rw [h.1, Int.natCast_toNat_emod hM, Int.emod_add_emod,
      show s.e1 - (M * q - (x - 2 * s.e1 + s.e2)) = s.e2 - s.e1 + x + M * -q by ring,
      Int.add_mul_emod_self_left]
  have c₂ : (((u₂.acc + (u₁.acc + x) % M) % M : ℕ) : ℤ) =
      (-(M * q - (x - 2 * s.e1 + s.e2))) % M := by
    rw [Int.natCast_emod, Nat.cast_add, c₁, h.2, Int.natCast_toNat_emod hM, ← Int.add_emod]
    congr 1
    ring
  simp only [MASH.step, macc, step, List.map_cons, List.map_nil, List.cons.injEq, and_true]
  exact ⟨by rw [← Int.toNat_natCast ((u₁.acc + x) % M), c₁],
    by rw [← Int.toNat_natCast ((u₂.acc + (u₁.acc + x) % M) % M), c₂]⟩

private theorem eq_of_macc_eq {M : ℕ} {s s' : State}
    (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0)
    (hs1' : -(M : ℤ) < s'.e1 ∧ s'.e1 ≤ 0) (hs2' : -(M : ℤ) < s'.e2 ∧ s'.e2 ≤ 0)
    (h : macc M s = macc M s') : s = s' := by
  have hM : 0 < M := by omega
  have hmod : ∀ x : ℤ, -(M : ℤ) < x → x ≤ 0 → (-x) % M = -x :=
    fun _ h1 h2 => Int.emod_eq_of_lt (by omega) (by omega)
  simp only [macc, List.cons.injEq, and_true] at h
  have e1 : s.e1 = s'.e1 := by
    have ha := h.2
    rw [hmod _ hs1.1 hs1.2, hmod _ hs1'.1 hs1'.2] at ha
    omega
  have hd : s.e2 + -s'.e1 ≡ s'.e2 + -s'.e1 [ZMOD M] := by
    simpa [Int.ModEq, Int.natCast_toNat_emod hM, e1, sub_eq_add_neg] using
      congrArg (fun n : ℕ => (n : ℤ)) h.1
  have h2 := (Int.ModEq.add_right_cancel' (-s'.e1) hd).neg
  rw [Int.ModEq, hmod _ hs2.1 hs2.2, hmod _ hs2'.1 hs2'.2] at h2
  cases s
  cases s'
  grind

private theorem runState_eq_iff {M : ℕ} (F : ℕ) {s : State}
    (hs1 : -(M : ℤ) < s.e1 ∧ s.e1 ≤ 0) (hs2 : -(M : ℤ) < s.e2 ∧ s.e2 ≤ 0) (t : ℕ) :
    runState (step M) (fun _ => (F : ℤ)) s t = s ↔
      (runState (MASH.step M) (fun _ => F) (toMASH M s) t).map MASH.Stage.acc =
        (toMASH M s).map MASH.Stage.acc := by
  have hM : 0 < M := by omega
  have hmacc : ∀ k, (runState (MASH.step M) (fun _ => F) (toMASH M s) k).map MASH.Stage.acc =
      macc M (runState (step M) (fun _ => (F : ℤ)) s k) := fun k => by
    induction k with
    | zero => simp [toMASH, Function.comp_def]
    | succ k ih => exact macc_step hM F _ ih
  rw [hmacc t, show (toMASH M s).map MASH.Stage.acc = macc M s by simp [toMASH, Function.comp_def]]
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
      Function.IsPeriodicPt (fun s => (MASH.step M F s).2) t (MASH.reset 2) := fun t => by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, Function.IsPeriodicPt, Function.IsFixedPt,
      ← runState_const, ← runState_const, runState_eq_iff F (by simp [hM]) (by simp [hM]), h0]
    refine ⟨fun h => MASH.runState_reset_eq_reset hM 2 _ t fun u hu => by
      simpa [MASH.reset] using (h ▸ List.mem_map_of_mem (f := MASH.Stage.acc) hu :
        u.acc ∈ (MASH.reset 2).map MASH.Stage.acc), fun h => by rw [h]⟩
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
  have hM : 0 < M := by omega
  apply Function.IsPeriodicPt.minimalPeriod_dvd
  rw [Function.IsPeriodicPt, Function.IsFixedPt, ← runState_const, runState_eq_iff F hs1 hs2]
  have hlt : ∀ a : ℤ, (a % (M : ℤ)).toNat < M := fun _ => Int.natMod_lt hM.ne'
  have hlen : (toMASH M s).length = 2 := rfl
  have hper := MASH.map_acc_runState_period hM F (s := toMASH M s) (by simp [toMASH, macc, hlt]) 1
  rwa [one_mul, hlen] at hper

end EFM2

end Cslib.Electrical.DeltaSigma
