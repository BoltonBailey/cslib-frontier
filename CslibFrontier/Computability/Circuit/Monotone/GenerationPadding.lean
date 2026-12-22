/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
import CslibFrontier.Computability.Circuit.Monotone.GenerationLowerBound

/-!
# Linear monotone circuits versus monotone formulas at every large input length

We select the largest parameter for which the circuit construction is guaranteed to fit and
use the first input coordinates for that construction. A left inverse to the inclusion turns
any formula on the larger domain into one on the original domain with the same input leaf count.

## Main results

* `Cslib.Circuits.Monotone.exists_linear_circuit_hard_formula_of_le`: for every `n ≥ 2^41`,
  some monotone Boolean function on `n` inputs has a circuit with at most `4n` gates but
  requires more than `2^⌊n/(2^33 ⌊log₂ n⌋)⌋` input leaves in every monotone formula.
  This is an original lower bound in the binary AND/OR basis with Boolean constants.
-/

public section

namespace Cslib.Circuits.Monotone

/-- Choose the largest parameter whose upper size estimate still fits. Here `2^a` is the
leading size constant, `2^b` the loss in the exponent, and `t` the first available parameter. -/
theorem exists_generation_parameter {n : ℕ} (a b t : ℕ)
    (ht : 2 ≤ t) (hb : b ≤ t) (hn : 2 ^ a * t * 2 ^ t ≤ n) :
    ∃ k : ℕ, t ≤ k ∧ 2 ^ a * k * 2 ^ k ≤ n ∧
      n / (2 ^ (a + b + 1) * Nat.log 2 n) < 2 ^ (k - b) := by
  let P (i : ℕ) := 2 ^ a * i * 2 ^ i ≤ n
  let k := Nat.findGreatest P (Nat.log 2 n)
  have h₀ : t ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.two_pow_pos _) (by omega))).trans hn)
  have hk : t ≤ k := Nat.le_findGreatest (P := P) h₀ hn
  have hfit : 2 ^ a * k * 2 ^ k ≤ n := Nat.findGreatest_spec (P := P) h₀ hn
  have hlog : k + 1 ≤ Nat.log 2 n := by
    apply Nat.le_log_of_pow_le (by decide)
    rw [Nat.pow_succ, Nat.mul_comm]
    exact (Nat.mul_le_mul_right _
      ((ht.trans hk).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)))).trans hfit
  have hnext : n < 2 ^ a * (k + 1) * 2 ^ (k + 1) :=
    Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P := P) (Nat.lt_succ_self k) hlog)
  refine ⟨k, hk, hfit, (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.two_pow_pos _) (by omega))).mpr ?_⟩
  calc
    n < 2 ^ a * (k + 1) * 2 ^ (k + 1) := hnext
    _ ≤ 2 ^ a * Nat.log 2 n * 2 ^ (k + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog)
    _ = 2 ^ (k - b) * (2 ^ (a + b + 1) * Nat.log 2 n) := by
      rw [Nat.mul_right_comm, ← Nat.pow_add, show a + (k + 1) = k - b + (a + b + 1) by omega,
        Nat.pow_add, Nat.mul_assoc]

/-- Wiring a circuit into a larger input domain preserves monotonicity and the linear bound. -/
theorem monotone_and_exists_circuit_of_wiring {m n : ℕ} {f : BooleanFunction m}
    (incl : Fin m ↪ Fin n) {C : Circuit signature m 1}
    (hC : C.Computes interpretation (single f)) (hs : C.size ≤ 4 * m) :
    Monotone (fun x : BitString n => f (x ∘ incl)) ∧
      ∃ D : Circuit signature n 1,
        D.Computes interpretation (single (fun x => f (x ∘ incl))) ∧ D.size ≤ 4 * n := by
  refine ⟨?_, C.mapInputs incl, ?_, ?_⟩
  · intro x y hxy
    have h := Circuit.eval_mono C (a := x ∘ incl) (b := y ∘ incl) (fun i => hxy (incl i)) 0
    rw [hC, hC] at h
    exact h
  · intro x
    rw [Circuit.eval_mapInputs]
    exact hC (x ∘ incl)
  · have hmn : m ≤ n := by simpa using Fintype.card_le_of_embedding incl
    exact hs.trans (Nat.mul_le_mul_left 4 hmn)

/-- At each sufficiently large input length there exists a linear-size monotone circuit
whose function requires exponentially many formula leaves in the ratio `n / log n`.
Circuits count all gates and formulas count input leaves. Padding inputs may be unused. -/
theorem exists_linear_circuit_hard_formula_of_le (n : ℕ) (hn : 2 ^ 41 ≤ n) :
    ∃ f : BooleanFunction n, Monotone f ∧
      (∃ C : Circuit signature n 1, C.Computes interpretation (single f) ∧ C.size ≤ 4 * n) ∧
      ∀ F : Formula signature n, F.Computes interpretation f →
        2 ^ (n / (2 ^ 33 * Nat.log 2 n)) < F.leafSize := by
  obtain ⟨k, hk, hfit, hgap⟩ := exists_generation_parameter (n := n) 21 11 16
    (by decide) (by decide) hn
  obtain ⟨m, f, hm, hm', ⟨C, hC, hs⟩, hF⟩ := exists_linear_circuit_hard_formula k hk
  let incl := Fin.castLEEmb (hm'.trans hfit)
  let : Nonempty (Fin m) := ⟨⟨0, (Nat.two_pow_pos _).trans_le hm⟩⟩
  obtain ⟨hmono, hsize⟩ := monotone_and_exists_circuit_of_wiring incl hC hs
  refine ⟨fun x => f (x ∘ incl), hmono, hsize, ?_⟩
  intro F h
  let ret := Function.invFun incl
  have hret : Function.LeftInverse ret incl :=
    Function.leftInverse_invFun incl.injective
  have hc : (F.rename ret).Computes interpretation f := by
    intro x
    rw [Formula.eval_rename, h]
    exact congrArg f (funext fun i => congrArg x (hret i))
  rw [← Formula.leafSize_rename ret F]
  exact (Nat.pow_le_pow_right (by decide) hgap.le).trans_lt (hF _ hc)

end Cslib.Circuits.Monotone
