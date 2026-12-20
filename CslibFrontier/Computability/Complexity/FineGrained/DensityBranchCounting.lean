/-
Copyright (c) 2026 Samuel Schlesinger, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.SharpCountingExponent
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Logics.Propositional.CNF.ModelCount
import CslibFrontier.Computability.Complexity.FineGrained.ContractionCounting
import CslibFrontier.Computability.Complexity.FineGrained.CountingNativeModelCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Tactic.NatLog

/-!
# One model counter with both Theorem 1.1 bounds on plain CNF formulas

For every fixed clause width `k`, one machine computes the number of satisfying assignments
`CNF.modelCount φ` of every formula `φ` whose clauses have at most `k` literals, in polynomial
space, with a single time function `T` that satisfies three bounds at once
(`DensityBranchCounting.exists_modelCounter`). Write `n` for the number of variables, `m` for
the number of clauses, `L` for the encoding length and `ν = ⌈log₂ ⌈log₂ n⌉⌉`.

* On every formula, `T` is `2 ^ O_k(sharpCountingExponent n)` times a polynomial in `L`, where
  `sharpCountingExponent n = n log (log (n + 16)) / √log (n + 16)` is the arbitrary-density
  exponent of Theorem 1.1 and Appendix D.3 of [OpenAI2026ETH].
* On formulas with `m ≤ n ν`, it is `2 ^ O_k(n ν / √log n)` times a polynomial.
* For each density `D`, on formulas with `m ≤ D n` it is `2 ^ O_{k,D}(n / √log n)` times a
  polynomial. Only the constant in the exponent depends on `D`; the machine, `T` and the degree
  of the polynomial do not.

The machine is the single algorithm in the last paragraph of Appendix D.3 of [OpenAI2026ETH]
(`quantitative-reduction.tex`, lines 363–369, at `7ef5c0cc5c`): it tests `m ≤ n ν`
(`DensityBranchCounting.threshold`), runs the tensor-contraction counter
`ContractionCounting.exists_modelCounter` when the test passes, and otherwise runs the
arbitrary-density counter `CountingNativeEndpoint.exists_modelCounter` backed by
`Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity`.

As in the two counters it combines, `n` is the number of variables occurring in `φ`
(`CNF.numVars`); the declared-variable statement of Theorem 1.1 is
`Theorem11BoundedDensity.exists_theorem11Counter_boundedDensity`.

## Main definitions

* `Cslib.Complexity.DensityBranchCounting.threshold`: the clause-count threshold `n ν`.

## Main results

* `Cslib.Complexity.DensityBranchCounting.exists_modelCounter`: the counter and its three bounds.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], Theorem 1.1
  (`main_full_version.tex`, lines 73–85) and the last paragraph of Appendix D.3
  (`quantitative-reduction.tex`, lines 363–369, at `7ef5c0cc5c`).
-/

public section

namespace Cslib.Complexity.DensityBranchCounting

open Cslib.Logic.PL Turing.MultiTapeTM SubexponentialSAT

/-- The clause-count threshold of the single algorithm, `n ⌈log₂ ⌈log₂ n⌉⌉` for `n` variables.
Formulas with at most this many clauses are counted by tensor contraction. -/
@[expose] def threshold (n : ℕ) : ℕ := n * Nat.clog 2 (Nat.clog 2 n)

/-- The test of the single algorithm: at most `threshold n` clauses. -/
private def guard (φ : CNF ℕ) : Bool := decide (φ.length ≤ threshold φ.numVars)

private theorem computableInPolyTime_guard : ComputableInPolyTime guard encCNF encBool := by
  fun_prop [guard, threshold]

/-! ### Arithmetic of the exponents -/

/-- The divisor `√⌊log₂ (n + 2)⌋` of the contraction exponent is positive. -/
private theorem one_le_sqrt_log (n : ℕ) : 1 ≤ Nat.sqrt (Nat.log 2 (n + 2)) :=
  Nat.le_sqrt.mpr (by nat_log)

/-- `2 ^ (A m / √⌊log₂ (n + 2)⌋)` on formulas with at most `threshold n` clauses is at most
`2 ^ O(sharpCountingExponent n)` times a polynomial in the encoding length: the contraction branch
obeys the Theorem 1.1 arbitrary-density bound. -/
private theorem two_pow_le_of_le_threshold (A₁ : ℕ) {φ : CNF ℕ}
    (hφ : φ.length ≤ threshold φ.numVars) :
    2 ^ (A₁ * φ.length / Nat.sqrt (Nat.log 2 (φ.numVars + 2))) ≤
      ⌈(2 : ℝ) ^ (((16 * A₁ : ℕ) : ℝ) * sharpCountingExponent φ.numVars)⌉₊ *
        ((encCNF φ).length + 1) ^ (32 * A₁) := by
  set E := A₁ * φ.length / Nat.sqrt (Nat.log 2 (φ.numVars + 2))
  set X := (2 : ℝ) ^ (((16 * A₁ : ℕ) : ℝ) * sharpCountingExponent φ.numVars)
  set Y := (encCNF φ).length + 1
  have hX : 1 ≤ ⌈X⌉₊ := Nat.one_le_ceil_iff.mpr (by positivity)
  have hY : 1 ≤ Y := Nat.le_add_left 1 _
  rcases Nat.lt_or_ge φ.numVars 16 with hn | hn
  · have : Nat.clog 2 φ.numVars ≤ 4 := by nat_log
    have hE : E ≤ 32 * A₁ := (Nat.div_le_self _ _).trans
      (by nlinarith [hφ.trans (Nat.mul_le_mul (by omega : φ.numVars ≤ 16)
        (by nat_log : Nat.clog 2 (Nat.clog 2 φ.numVars) ≤ 2))])
    rcases Nat.eq_zero_or_pos φ.length with h0 | h0
    · simp only [E, h0, Nat.mul_zero, Nat.zero_div, pow_zero]
      exact Nat.mul_pos hX (Nat.one_le_pow _ _ hY)
    · have h2Y : 2 ≤ Y := Nat.succ_le_succ (h0.trans_le (length_le_length_encList _ φ))
      exact ((Nat.pow_le_pow_left h2Y E).trans (Nat.pow_le_pow_right hY hE)).trans
        (Nat.le_mul_of_pos_left _ hX)
  · have hER : (E : ℝ) ≤ ((16 * A₁ : ℕ) : ℝ) * sharpCountingExponent φ.numVars := by
      refine Nat.cast_div_le.trans ?_
      rw [Nat.cast_mul, mul_div_assoc, Nat.cast_mul, Nat.cast_ofNat, mul_assoc (16 : ℝ),
        mul_left_comm (16 : ℝ)]
      gcongr
      refine (?_ : (φ.length : ℝ) / _ ≤ ((threshold φ.numVars : ℕ) : ℝ) /
        ↑(Nat.sqrt (Nat.log 2 φ.numVars))).trans (div_mul_clog_le_sharpCountingExponent hn)
      have : 0 < Nat.sqrt (Nat.log 2 φ.numVars) := Nat.sqrt_pos.mpr (by nat_log)
      gcongr
      exact Nat.le_add_right _ 2
    refine (Nat.cast_le (α := ℝ).mp ?_).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ hY))
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hER).trans (Nat.le_ceil X)

/-! ### The counter -/

/-- The contraction counter of `ContractionCounting.exists_modelCounter`, with the exponent
`A m / √⌊log₂ (n + 2)⌋` in place of `A (m + 1) / √⌊log₂ (n + 2)⌋`. -/
private theorem exists_contractionCounter (k : ℕ) :
    ∃ (count : CNF ℕ → ℕ) (A e b : ℕ),
      (∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → count φ = φ.modelCount) ∧
      ComputableInOWithOutput count encCNF encNat
        (fun φ => 2 ^ (A * φ.length / Nat.sqrt (Nat.log 2 (φ.numVars + 2))) *
          ((encCNF φ).length + 1) ^ e)
        (fun φ => ((encCNF φ).length + 1) ^ b) := by
  obtain ⟨count, A, e, b, hcount, hc⟩ := ContractionCounting.exists_modelCounter k
  refine ⟨count, A, e, b, hcount, hc.mono (2 ^ A) (fun φ => ?_) fun φ =>
    (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos A)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  set s := Nat.sqrt (Nat.log 2 (φ.numVars + 2))
  have hdiv : A * (φ.length + 1) / s ≤ A * φ.length / s + A := by
    rw [← Nat.add_mul_div_left _ _ (one_le_sqrt_log _)]
    exact Nat.div_le_div_right (by nlinarith [one_le_sqrt_log φ.numVars])
  refine (?_ : _ ≤ 2 ^ A * (2 ^ (A * φ.length / s) * ((encCNF φ).length + 1) ^ e)).trans
    (Nat.mul_le_mul_left _ (Nat.le_succ _))
  rw [← mul_assoc, ← pow_add, Nat.add_comm A]
  gcongr

/-- **One model counter with both Theorem 1.1 bounds on plain CNF formulas.** For each clause
width `k`, one machine computes `φ.modelCount` on every formula `φ` whose clauses have at most `k`
literals, in polynomial space, and its time function `T` satisfies, for `n` variables, `m` clauses
and encoding length `L`:

* on every formula, `T φ ≤ ⌈2 ^ (A · sharpCountingExponent n)⌉ (L + 1) ^ e`;
* when `m ≤ threshold n = n ⌈log₂ ⌈log₂ n⌉⌉`,
  `T φ ≤ 2 ^ (A · threshold n / √⌊log₂ (n + 2)⌋) (L + 1) ^ e`;
* for each density bound `D`, when `m ≤ D n`, `T φ ≤ 2 ^ (A' n / √⌊log₂ (n + 2)⌋) (L + 1) ^ e`
  for a constant `A'` depending on `D`.

The machine, `T`, `S` and the constants `A`, `e`, `b` are fixed before `D`; only `A'` depends on
`D`. -/
theorem exists_modelCounter (k : ℕ) :
    ∃ (count : CNF ℕ → ℕ) (T S : CNF ℕ → ℕ) (A e b : ℕ),
      (∀ φ : CNF ℕ, (∀ c ∈ φ, c.length ≤ k) → count φ = φ.modelCount) ∧
      ComputableInOWithOutput count encCNF encNat T S ∧
      (∀ φ, S φ = ((encCNF φ).length + 1) ^ b) ∧
      (∀ φ, T φ ≤ ⌈(2 : ℝ) ^ ((A : ℝ) * sharpCountingExponent φ.numVars)⌉₊ *
        ((encCNF φ).length + 1) ^ e) ∧
      (∀ φ : CNF ℕ, φ.length ≤ threshold φ.numVars →
        T φ ≤ 2 ^ (A * threshold φ.numVars / Nat.sqrt (Nat.log 2 (φ.numVars + 2))) *
          ((encCNF φ).length + 1) ^ e) ∧
      ∀ D : ℕ, ∃ A' : ℕ, ∀ φ : CNF ℕ, φ.length ≤ D * φ.numVars →
        T φ ≤ 2 ^ (A' * φ.numVars / Nat.sqrt (Nat.log 2 (φ.numVars + 2))) *
          ((encCNF φ).length + 1) ^ e := by
  obtain ⟨count₁, A₁, e₁, b₁, hcount₁, hc₁⟩ := exists_contractionCounter k
  obtain ⟨count₂, A₂, e₂, b₂, hcount₂, hc₂⟩ := CountingNativeEndpoint.exists_modelCounter k
  obtain ⟨d, _, hd⟩ := computableInPolyTime_guard.exists_degree
  set e₀ := d + e₁ + e₂
  set A := 16 * A₁ + A₂
  set e := e₀ + 32 * A₁ with he
  set b := d + b₁ + b₂
  set q : CNF ℕ → ℕ := fun φ => Nat.sqrt (Nat.log 2 (φ.numVars + 2))
  set Y : CNF ℕ → ℕ := fun φ => (encCNF φ).length + 1
  set T : CNF ℕ → ℕ := fun φ => if guard φ then 2 ^ (A₁ * φ.length / q φ) * Y φ ^ e₀
    else ⌈(2 : ℝ) ^ ((A₂ : ℝ) * sharpCountingExponent φ.numVars)⌉₊ * Y φ ^ e₀
  have hpow {u v : ℕ} (h : u ≤ v) (φ : CNF ℕ) : Y φ ^ u ≤ Y φ ^ v :=
    Nat.pow_le_pow_right (Nat.le_add_left 1 _) h
  refine ⟨fun φ => if guard φ then count₁ φ else count₂ φ, T, fun φ => Y φ ^ b, A, e, b,
    fun φ hφ => by by_cases hg : guard φ <;> simp [hg, hcount₁ φ hφ, hcount₂ φ hφ],
    (hd.inO.ite hc₁ hc₂).mono 2 (fun φ => ?_) (fun φ => ?_), fun _ => rfl,
    fun φ => ?_, fun φ hφ => ?_, fun D => ?_⟩
  · refine (Nat.add_le_add (b := T φ) (d := T φ) ((hpow (v := e₀) (by omega) φ).trans ?_) ?_).trans
      (by omega)
    · dsimp only [T]
      split_ifs
      exacts [Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
        Nat.le_mul_of_pos_left _ (Nat.one_le_ceil_iff.mpr (by positivity))]
    · dsimp only [T]
      split_ifs <;> exact Nat.mul_le_mul_left _ (hpow (by omega) φ)
  · refine (Nat.add_le_add (b := Y φ ^ b) (d := Y φ ^ b) (hpow (by omega) φ) ?_).trans (by omega)
    split_ifs <;> exact hpow (by omega) φ
  · have hceil {c : ℕ} (hc : c ≤ A) : ⌈(2 : ℝ) ^ ((c : ℝ) * sharpCountingExponent φ.numVars)⌉₊ ≤
        ⌈(2 : ℝ) ^ ((A : ℝ) * sharpCountingExponent φ.numVars)⌉₊ :=
      Nat.ceil_le_ceil (Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sharpCountingExponent_nonneg _)))
    dsimp only [T]
    split_ifs with hg
    · rw [he, Nat.add_comm e₀, pow_add (Y φ) (32 * A₁) e₀, ← mul_assoc]
      exact Nat.mul_le_mul_right _
        ((two_pow_le_of_le_threshold A₁ (of_decide_eq_true hg)).trans
          (Nat.mul_le_mul_right _ (hceil (by omega))))
    · exact Nat.mul_le_mul (hceil (by omega)) (hpow (by omega) φ)
  · simp only [T, guard, decide_eq_true hφ, ↓reduceIte]
    have := hpow (u := e₀) (v := e) (by omega) φ
    gcongr
    omega
  · set K := (Finset.range (2 ^ 2 ^ D)).sup
      fun n => ⌈(2 : ℝ) ^ ((A₂ : ℝ) * sharpCountingExponent n)⌉₊
    refine ⟨A₁ * D + K, fun φ hφ => ?_⟩
    have hYe := hpow (u := e₀) (v := e) (by omega) φ
    dsimp only [T]
    split_ifs with hg
    · have hmul : A₁ * φ.length ≤ (A₁ * D + K) * φ.numVars := by nlinarith
      gcongr
    · have hsmall : φ.numVars < 2 ^ 2 ^ D := not_le.mp fun hbig => by
        have h2 : D ≤ Nat.clog 2 (Nat.clog 2 φ.numVars) := by
          simpa only [Nat.clog_pow 2 _ one_lt_two] using
            Nat.clog_mono_right 2 (Nat.clog_mono_right 2 hbig)
        have hgt : threshold φ.numVars < φ.length := by simpa [guard] using hg
        nlinarith [show threshold φ.numVars = _ * Nat.clog 2 (Nat.clog 2 φ.numVars) from rfl]
      have hn : 1 ≤ φ.numVars := Nat.pos_of_ne_zero fun h0 => by simp_all [guard, threshold]
      have hsq : q φ ≤ φ.numVars := (Nat.sqrt_le_self _).trans <| Nat.lt_succ_iff.mp <|
        Nat.log_lt_of_lt_pow (by omega)
          (by linarith [Nat.lt_two_pow_self (n := φ.numVars), Nat.pow_succ 2 φ.numVars])
      have hexp : K ≤ (A₁ * D + K) * φ.numVars / q φ :=
        (Nat.le_add_left _ _).trans <| (Nat.mul_div_cancel _ hn).symm.trans_le
          (Nat.div_le_div_left hsq (one_le_sqrt_log _))
      exact Nat.mul_le_mul ((Finset.le_sup (f := fun n =>
        ⌈(2 : ℝ) ^ ((A₂ : ℝ) * sharpCountingExponent n)⌉₊)
        (Finset.mem_range.mpr hsmall)).trans (Nat.lt_two_pow_self.le.trans (by gcongr))) hYe

end Cslib.Complexity.DensityBranchCounting
