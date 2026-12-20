/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.Exponential.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.Oracle.Normalization
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.SuccPow

/-! # Internal halting-clock enlargement for exponential oracle time

These machine proofs preserve the explicit exponential preparation charge and the complete
joint stateful-oracle law. The numerical exponential-time contract is defined separately.
-/

public section

namespace Cslib.Probability

open _root_.Turing.MultiTapePTM.Internal.Oracle
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM

variable {Operation α β γ : Type} [DecidableEq Operation]
  {input : α ↪ List Bool} {middle : β ↪ List Bool} {output : γ ↪ List Bool}

private theorem IsOracleExpTimeOn.of_computesTidily [Finite Operation] {k : ℕ} {Control : Type}
    [Finite Control] {program : α → FunctionOracleComp Operation γ}
    (machine : Turing.MultiTapePTM k Bool Control Operation) (c d : ℕ) {time : α → ℕ}
    (htime : ∀ a, time a ≤ c * 2 ^ (d * (input a).length))
    (h : ∀ a, machine.ComputesTidily (input a) (time a) (output <$> program a)) :
    IsOracleExpTimeOn input output program :=
  ⟨inferInstance, k, Control, inferInstance, machine, c, d, fun a _ oracle s =>
    (((h a).mono (htime a)).runOracle oracle s).symm⟩

/-- **A polynomial clock is an exponential clock.** The clean realization of a strict oracle PPT
certificate keeps its result once it halts, so its polynomial clock can be raised to
`c * 2 ^ (d * n)`. -/
theorem IsOraclePPTOn.isOracleExpTimeOn {program : α → FunctionOracleComp Operation γ}
    (h : IsOraclePPTOn input output program) : IsOracleExpTimeOn input output program := by
  obtain ⟨_, _, _, _, machine, c, d, hmachine⟩ := h.oraclePhase
  exact IsOracleExpTimeOn.of_computesTidily machine c d
    (fun a => Nat.mul_le_mul_left c (Nat.succ_pow_le_two_pow_mul _ d)) hmachine

private theorem preprocess_exp_bound (C c₂ d₂ X : ℕ) (hX : 1 ≤ X) :
    5 * (C * (X + 1)) + c₂ * (C * (X + 1) + 1) ^ d₂ + 9 ≤
      (5 * (2 * C) + c₂ * (2 * C + 1) ^ d₂ + 9) * X ^ (d₂ + 1) := by
  have hCX : C * (X + 1) ≤ 2 * C * X := by
    have hC := Nat.le_mul_of_pos_right C hX
    rw [Nat.mul_add, Nat.mul_one, show 2 * C * X = C * X + C * X by rw [Nat.two_mul, Nat.add_mul]]
    omega
  have hbase : C * (X + 1) + 1 ≤ (2 * C + 1) * X := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpow : (C * (X + 1) + 1) ^ d₂ ≤ (2 * C + 1) ^ d₂ * X ^ (d₂ + 1) :=
    (Nat.pow_le_pow_left hbase d₂).trans ((Nat.mul_pow ..).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX (Nat.le_succ d₂))))
  have hlin : 5 * (C * (X + 1)) ≤ 5 * (2 * C) * X ^ (d₂ + 1) :=
    (Nat.mul_le_mul_left 5 (hCX.trans (Nat.mul_le_mul_left (2 * C)
      (Nat.le_self_pow (Nat.succ_ne_zero d₂) X)))).trans_eq (Nat.mul_assoc ..).symm
  have hc : c₂ * (C * (X + 1) + 1) ^ d₂ ≤ c₂ * (2 * C + 1) ^ d₂ * X ^ (d₂ + 1) :=
    (Nat.mul_le_mul_left _ hpow).trans_eq (Nat.mul_assoc ..).symm
  have h9 : 9 ≤ 9 * X ^ (d₂ + 1) := Nat.le_mul_of_pos_right 9 (Nat.one_le_pow _ _ hX)
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- **Exponential-time preparation, then a strict oracle PPT program.** If `prepare` is
computable within time `O(2 ^ (d * n))` and `program` is strict oracle PPT on the prepared
instances, the composite is realized within time `2 ^ O(n)`. The prepared word may be
exponentially long; the polynomial clock of `program` is then exponential in `n`. -/
theorem IsOraclePPTOn.preprocess_exp {program : β → FunctionOracleComp Operation γ}
    {prepare : α → β} {S : α → ℕ} {d : ℕ}
    (hprogram : IsOraclePPTOn middle output program)
    (hprepare :
      ComputableInOWithOutput prepare input middle (fun a => 2 ^ (d * (input a).length)) S) :
    IsOracleExpTimeOn input output (fun a => program (prepare a)) := by
  classical
  obtain ⟨_, _, _, _, target, c₂, d₂, htarget⟩ := hprogram.oraclePhase
  obtain ⟨C, ⟨k₁, State₁, _, tm, htm⟩, -⟩ := Internal.NormalForm.inO hprepare
  let source : MultiTapePTM k₁ Bool State₁ Operation := ofDeterministic tm
  let firstTime a := C * (2 ^ (d * (input a).length) + 1)
  have hsource a : source.ComputesTidily (input a) (firstTime a) (pure (middle (prepare a))) :=
    ComputesTidily.of_deterministic (htm a)
  let continuation := Function.extend middle (fun b => output <$> program b) (fun _ => pure [])
  have hcontinuation b : continuation (middle b) = output <$> program b :=
    middle.injective.extend_apply ..
  refine IsOracleExpTimeOn.of_computesTidily (target.tidyComp source true)
    (5 * (2 * C) + c₂ * (2 * C + 1) ^ d₂ + 9) (d * (d₂ + 1))
    (time := fun a => 5 * firstTime a + c₂ * (firstTime a + 1) ^ d₂ + 9)
    (fun a => (preprocess_exp_bound C c₂ d₂ _
      (Nat.one_le_two_pow (n := d * (input a).length))).trans_eq
      (by rw [← Nat.pow_mul, Nat.mul_right_comm]))
    (fun a => ?_)
  have hcomp := (hsource a).comp true (prog₂ := continuation) (t₂ := c₂ * (firstTime a + 1) ^ d₂)
    fun _ _ oracle s _ hword => by
      have hlen := (hsource a).length_output_le oracle s hword
      simp only [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hword
      obtain ⟨rfl, -⟩ := hword
      rw [hcontinuation]
      exact (htarget (prepare a)).mono
        (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (Nat.add_le_add_right hlen 1) d₂))
  simpa only [pure_bind, hcontinuation] using hcomp

end Cslib.Probability
