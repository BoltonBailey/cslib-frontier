/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BQP
public import CslibFrontier.Computability.Complexity.Classes.FunctionTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ResourceFacts

/-!
# Quantum time classes

`BQTIME enc t` (`Cslib.Complexity.BQTIME`) is the class of problems decided with bounded error by
the polynomial-time uniform families of quantum circuits of `Cslib.Complexity.BQP` that are
`t`-time uniform (`Cslib.Quantum.UniformCircuitFamily.IsTimeUniform`): given the input length `n`
in unary, both the ancilla count `F.width n - n` (in unary; exact since `n ≤ F.width n`) and the
gate-code list `F.gates n` (encoded via `encList encGateCode`) are computable by a deterministic
multi-tape Turing machine in time `c₁ * t n + c₂`, for constants `c₁` and `c₂`
(`Cslib.Complexity.FTIME`).

Because each gate contributes at least one bit to `encList encGateCode (F.gates n)` and a machine
running in time `c₁ * t n + c₂` writes at most that many output bits, `t`-time uniformity implies
a gate-count bound `(F.gates n).length ≤ c₁ * t n + c₂`
(`Cslib.Quantum.UniformCircuitFamily.IsTimeUniform.exists_gate_bound`), while preventing the
classical generator from executing an arbitrary polynomial-time computation on `1 ^ n` and
hardcoding the answer into a small circuit. Because `encGateCode` writes wire indices in unary,
producing `m` gates touching wires up to `w` pays for their unary serialization (up to `O(m * w)`
bits); this shifts polynomial time bounds by at most a polynomial factor (for instance, `n` gates
spanning `n` wires sit at `t n = n ^ 2` rather than `t n = n`), and sublinear bounds `t n = o(n)`
collapse the generator to constant time on unary inputs (compare
`Cslib.Complexity.DTIME_eq_const_of_isLittleO`).

The families remain polynomial-time uniform (`Cslib.Quantum.UniformCircuitFamily`), so every
circuit has polynomially many gates anyway, and `BQTIME enc t` is only meaningful for polynomially
bounded `t`: it always lies in `BQP` (`Cslib.Complexity.BQTIME_subset_BQP`), and the `t`-time
uniformity condition no longer constrains the family once `t` dominates every polynomial. `BQP` is
the union of the classes `BQTIME[n ^ k]` (`Cslib.Complexity.BQP_eq_iUnion_BQTIME`).

The same `t`-time uniform families define three more classes, by other acceptance conditions:

* **Nondeterministic quantum time** `NQTIME enc t` (`Cslib.Complexity.NQTIME`): members are the
  instances accepted with nonzero probability. It is the time-`t` circuit analogue of the class
  `NQP` of Adleman, DeMarrais and Huang, defined for quantum Turing machines in [Fenner, Green,
  Homer, Pruim][FennerGreenHomerPruim1999], Definition 2.1, who show `NQP = coC₌P` (Theorem 1.1),
  and in Section 4 that `coC₌P` is already in `NQP` with amplitudes in `{0, ±1/√2, ±1}`.
* **Exact quantum time** `EQTIME enc t` (`Cslib.Complexity.EQTIME`): members are accepted with
  probability `1` and other instances with probability `0`, as `EQTime(T(n))` in
  [Bernstein, Vazirani][BernsteinVazirani1997], Definition 8.1, for quantum Turing machines.
  Exactness depends on the gate set: approximating one gate set by another preserves bounded error
  but not zero error, so this is exact quantum time over the Hadamard, NOT, CNOT and Toffoli gates,
  and it is not claimed to equal exact quantum time over other gate sets or quantum Turing
  machines. It lies in `NQTIME` and in `BQTIME` (`Cslib.Complexity.EQTIME_subset_NQTIME`,
  `Cslib.Complexity.EQTIME_subset_BQTIME`).
* **Postselected bounded-error quantum time** `PostBQTIME enc t` (`Cslib.Complexity.PostBQTIME`):
  qubit `1` reads `1` with nonzero probability, and conditioned on that, qubit `0` reads `1` with
  probability at least `2 / 3` on members and at most `1 / 3` otherwise. It is the time-`t`
  analogue of `PostBQP`, [Aaronson][Aaronson2005Postselection], Definition 1, with his first
  (postselected) and second (output) qubits exchanged; he shows `PostBQP = PP` (Theorem 4).

## Main definitions

* `Cslib.Quantum.UniformCircuitFamily.IsTimeUniform`: `t`-time uniformity of a circuit family.
* `Cslib.Complexity.BQTIME`, `Cslib.Complexity.NQTIME`, `Cslib.Complexity.EQTIME`,
  `Cslib.Complexity.PostBQTIME`.

## Main results

* `Cslib.Complexity.BQTIME_subset_BQP`: every `BQTIME` class lies in `BQP`.
* `Cslib.Complexity.BQP_eq_iUnion_BQTIME`: `BQP = ⋃ k, BQTIME[n ^ k]`.
* `Cslib.Complexity.EQTIME_subset_NQTIME`, `Cslib.Complexity.EQTIME_subset_BQTIME`: exact quantum
  time is nondeterministic and bounded-error quantum time.

## References

* [E. Bernstein, U. Vazirani, *Quantum complexity theory*][BernsteinVazirani1997]
* [S. Fenner, F. Green, S. Homer, R. Pruim, *Determining acceptance possibility for a quantum
  computation is hard for the polynomial hierarchy*][FennerGreenHomerPruim1999]
* [S. Aaronson, *Quantum computing, postselection, and probabilistic
  polynomial-time*][Aaronson2005Postselection]
-/
@[expose] public section

namespace Cslib.Complexity

open Quantum Turing.MultiTapeTM

variable {α : Type}

/-- A polynomial-time uniform quantum circuit family is **`t`-time uniform** when, given the input
length `n` in unary, both its ancilla count `F.width n - n` (in unary; exact since `F.le_width n`
gives `n ≤ F.width n`) and its gate-code list `F.gates n` (in `encList encGateCode`) are computable
in deterministic time `O(t n)` (`Cslib.Complexity.FTIME`). -/
def _root_.Cslib.Quantum.UniformCircuitFamily.IsTimeUniform (F : UniformCircuitFamily)
    (t : ℕ → ℕ) : Prop :=
  (fun n => F.width n - n) ∈ FTIME encUnary encUnary t ∧
    F.gates ∈ FTIME encUnary (encList encGateCode) t

/-- **Bounded-error quantum time** `t`: the problems decided with bounded error, with respect to
the encoding `enc` of instances, by a `t`-time uniform
(`Cslib.Quantum.UniformCircuitFamily.IsTimeUniform`) polynomial-time uniform family of quantum
circuits over the Hadamard, NOT, CNOT and Toffoli gates (`Cslib.Quantum.UniformCircuitFamily`).
Members are accepted with probability at least `2 / 3` and other instances with probability at most
`1 / 3`.

Since the families remain polynomial-time uniform, their circuits have polynomially many gates in
any case, so the class is only meaningful for polynomially bounded `t`. -/
def BQTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ F : UniformCircuitFamily, F.IsTimeUniform t ∧
    ∀ a, (a ∈ A → 2 / 3 ≤ F.acceptProb (enc a)) ∧ (a ∉ A → F.acceptProb (enc a) ≤ 1 / 3)}

/-- **Nondeterministic quantum time** `t`: the problems whose members, with respect to the encoding
`enc` of instances, are exactly the instances accepted with nonzero probability by a `t`-time
uniform (`Cslib.Quantum.UniformCircuitFamily.IsTimeUniform`) polynomial-time uniform family of
quantum circuits over the Hadamard, NOT, CNOT and Toffoli gates
(`Cslib.Quantum.UniformCircuitFamily`). -/
def NQTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ F : UniformCircuitFamily, F.IsTimeUniform t ∧
    ∀ a, a ∈ A ↔ 0 < F.acceptProb (enc a)}

/-- **Exact quantum time** `t` over the Hadamard, NOT, CNOT and Toffoli gates: the problems decided
without error, with respect to the encoding `enc` of instances, by a `t`-time uniform
(`Cslib.Quantum.UniformCircuitFamily.IsTimeUniform`) polynomial-time uniform family of quantum
circuits. Members are accepted with probability `1` and other instances with probability `0`. -/
def EQTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ F : UniformCircuitFamily, F.IsTimeUniform t ∧
    ∀ a, (a ∈ A → F.acceptProb (enc a) = 1) ∧ (a ∉ A → F.acceptProb (enc a) = 0)}

/-- **Postselected bounded-error quantum time** `t`: the problems decided with bounded error after
postselection, with respect to the encoding `enc` of instances, by a `t`-time uniform
(`Cslib.Quantum.UniformCircuitFamily.IsTimeUniform`) polynomial-time uniform family of quantum
circuits over the Hadamard, NOT, CNOT and Toffoli gates. On every instance qubit `1` reads `1` with
nonzero probability, and conditioned on that
(`Cslib.Quantum.UniformCircuitFamily.postselectedAcceptProb`) members are accepted with probability
at least `2 / 3` and other instances with probability at most `1 / 3`. -/
def PostBQTIME (enc : α ↪ List Bool) (t : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ F : UniformCircuitFamily, F.IsTimeUniform t ∧
    ∀ a, 0 < F.onesProb [1] (enc a) ∧ (a ∈ A → 2 / 3 ≤ F.postselectedAcceptProb (enc a)) ∧
      (a ∉ A → F.postselectedAcceptProb (enc a) ≤ 1 / 3)}

variable {enc : α ↪ List Bool}

/-- **Exact quantum time is nondeterministic quantum time**: a probability that is `0` or `1` is
positive exactly when it is `1`. -/
theorem EQTIME_subset_NQTIME (t : ℕ → ℕ) : EQTIME enc t ⊆ NQTIME enc t :=
  fun _ ⟨F, hF, hacc⟩ =>
  ⟨F, hF, fun a => ⟨fun ha => (hacc a).1 ha ▸ one_pos,
    fun hp => by_contra fun ha => lt_irrefl (0 : ℝ) ((hacc a).2 ha ▸ hp)⟩⟩

/-- **Exact quantum time is bounded-error quantum time.** -/
theorem EQTIME_subset_BQTIME (t : ℕ → ℕ) : EQTIME enc t ⊆ BQTIME enc t :=
  fun _ ⟨F, hF, hacc⟩ => ⟨F, hF, fun a =>
    ⟨fun ha => (hacc a).1 ha ▸ by norm_num, fun ha => (hacc a).2 ha ▸ by norm_num⟩⟩

/-- Every `BQTIME` class lies in `BQP`. -/
theorem BQTIME_subset_BQP (t : ℕ → ℕ) : BQTIME enc t ⊆ BQP enc :=
  fun _ ⟨F, _, hacc⟩ => ⟨F, hacc⟩

/-- The gate count of a `t`-time uniform circuit family is bounded by `c₁ * t n + c₂` for constants
`c₁` and `c₂`, since each gate contributes at least one bit to `encList encGateCode (F.gates n)`. -/
theorem _root_.Cslib.Quantum.UniformCircuitFamily.IsTimeUniform.exists_gate_bound
    {F : UniformCircuitFamily} {t : ℕ → ℕ} (h : F.IsTimeUniform t) :
    ∃ c₁ c₂ : ℕ, ∀ n, (F.gates n).length ≤ c₁ * t n + c₂ := by
  obtain ⟨c₁, c₂, _, hg⟩ := h.2
  refine ⟨c₁, c₂, fun n => (length_le_length_encList encGateCode (F.gates n)).trans ?_⟩
  simpa [encUnary_apply] using hg.length_le n

private theorem exists_pow_mem_FTIME {β : Type} {encOut : β ↪ List Bool} {f : ℕ → β}
    (hf : ComputableInPolyTime f encUnary encOut) :
    ∃ d : ℕ, ∀ k, d ≤ k → f ∈ FTIME encUnary encOut fun n => n ^ k := by
  obtain ⟨tf, sf, htf, _, hcomp⟩ := hf
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.mp htf
  refine ⟨d, fun k hdk => ⟨c * 2 ^ k, c, sf, hcomp.mono (fun n => ?_) fun _ => le_rfl⟩⟩
  have h1 : (n + 1) ^ d ≤ (n + 1) ^ k := Nat.pow_le_pow_right (Nat.succ_pos n) hdk
  have h2 : (n + 1) ^ k ≤ 2 ^ k * n ^ k + 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases Nat.eq_zero_or_pos k with rfl | hk <;> simp
    · calc (n + 1) ^ k ≤ (2 * n) ^ k := Nat.pow_le_pow_left (by omega) k
        _ = 2 ^ k * n ^ k := mul_pow 2 n k
        _ ≤ _ := Nat.le_succ _
  have h3 := (hcd (encUnary n).length).trans (Nat.mul_le_mul_left c (by
    simpa [encUnary_apply] using h1.trans h2))
  simp only [encUnary_apply, List.length_replicate] at h3 ⊢
  calc tf n ≤ c * (2 ^ k * n ^ k + 1) := h3
    _ = c * 2 ^ k * n ^ k + c := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]

/-- Every polynomial-time uniform circuit family is `n ^ d`-time uniform for some degree `d`. -/
theorem _root_.Cslib.Quantum.UniformCircuitFamily.exists_polynomial_timeUniform
    (F : UniformCircuitFamily) : ∃ d : ℕ, F.IsTimeUniform fun n => n ^ d := by
  have hanc : ComputableInPolyTime (fun n => F.width n - n) encUnary encUnary :=
    F.computableInPolyTime_width.unary_sub' .id'
  obtain ⟨d₁, h₁⟩ := exists_pow_mem_FTIME hanc
  obtain ⟨d₂, h₂⟩ := exists_pow_mem_FTIME F.computableInPolyTime_gates
  exact ⟨max d₁ d₂, h₁ _ (le_max_left _ _), h₂ _ (le_max_right _ _)⟩

/-- The gate count of a polynomial-time uniform circuit family has a polynomial bound in the
length of the input. -/
theorem _root_.Cslib.Quantum.UniformCircuitFamily.exists_polynomial_gate_bound
    (F : UniformCircuitFamily) : ∃ d c₁ c₂ : ℕ, ∀ n, (F.gates n).length ≤ c₁ * n ^ d + c₂ :=
  let ⟨d, hd⟩ := F.exists_polynomial_timeUniform
  ⟨d, hd.exists_gate_bound⟩

/-- **`BQP` is the union of the polynomial quantum time classes** `BQTIME[n ^ k]`: every
polynomial-time uniform family is `n ^ d`-time uniform for some `d`. -/
theorem BQP_eq_iUnion_BQTIME : BQP enc = ⋃ k : ℕ, BQTIME enc fun n => n ^ k := by
  refine Set.Subset.antisymm (fun A ⟨F, hF⟩ => ?_) (Set.iUnion_subset fun _ => BQTIME_subset_BQP _)
  obtain ⟨d, hd⟩ := F.exists_polynomial_timeUniform
  exact Set.mem_iUnion.mpr ⟨d, F, hd, hF⟩

end Cslib.Complexity
