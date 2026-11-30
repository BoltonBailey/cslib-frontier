/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.MachineLearning.UniformLearning.CIKK.Circuit
import CslibFrontier.MachineLearning.UniformLearning.CIKK.SupportCompression
import CslibFrontier.MachineLearning.UniformLearning.NonadaptiveCircuit.Oracle

/-!
# Tests: non-adaptive circuits and support compression for the CIKK learner

Ordinary-import client checks exercising:
* `hasCircuit_cikkLearner_two_pow` composed with `learns_cikkLearner_of_lt_complexity` and
  `QueryLearner.HasCircuit.exists_oracleCircuit` on the authoritative `cikkLearner`;
* `hasCircuit_bestOf` and `QueryLearner.selectBest_eq_iff` at the `t = 0` tie-breaking boundary;
* `exists_dependsOn_card_le_of_mem_computableFunctions` with the sharp `s + 1` bound;
* a checked non-vacuous instantiation of `learns_cikkCompressedBase` and
  `hasCircuit_cikkCompressedBase` discharging every hypothesis from `exists_heavy_influence_samples`
  and Shannon's counting bound (`two_pow_two_pow_le_two_mul_ncard_setOf_lt_complexity`).
-/

set_option linter.privateModule false

namespace CslibFrontierTests.CIKKCircuit

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.MachineLearning.UniformLearning Finset

/-- `hasCircuit_cikkLearner_two_pow` composes directly with `learns_cikkLearner_of_lt_complexity`
and `QueryLearner.HasCircuit.exists_oracleCircuit` on `cikkLearner`. -/
example {n ℓ : ℕ} (s e g h : ℕ) (D : Set (BooleanFunction ℓ))
    (hdense : 2 ^ 2 ^ ℓ * 2 ^ (ℓ + 1) ≤ 2 ^ g * D.ncard)
    (huse : ∀ F ∈ D, cikkPPolyBound n ℓ e g s < complexity interpretation (single F))
    (ω : CikkSeedType n ℓ e g h) :
    (cikkLearner n ℓ e g h (truthTableTest D)).Learns (cikkSeed n ℓ e g h)
      {f | complexity interpretation (single f) ≤ s} (1 / 2 ^ e) (1 / 2 ^ h) ∧
      ∃ C : Circuit oracleSignature n 1,
        C.size ≤
          (h + 1) ^ 5 * 2 ^ (58 * g + 38 * e + 3 * ℓ + 344) *
              (complexity interpretation (single (truthTableTest D)) + 1) +
            (h + 1) * 2 ^ (2 * ℓ + 10 * g + 6 * e + 59) + 2 ∧
          C.program.cost OracleOp.queryWeight =
            (h + 1) * 2 ^ (2 * ℓ + 10 * g + 6 * e + 59) ∧
          C.depthWith OracleOp.queryWeight ≤ 1 ∧
          C.FanInAtMost (max n 2) ∧
          ∀ (O : Language Bool) (f : BooleanFunction n), O.slice n = f →
            ∀ x, C.eval (oracleInterpretation O) x 0 =
              (cikkLearner n ℓ e g h (truthTableTest D) ω).eval f x :=
  ⟨learns_cikkLearner_of_lt_complexity s e g h hdense huse,
    (hasCircuit_cikkLearner_two_pow n ℓ e g h (truthTableTest D)).exists_oracleCircuit ω⟩

/-- Toy zero-query learner on `BitString 2` that outputs coordinate `j` on seed `j : Fin 2`. -/
private def projLearner : QueryLearner (Fin 2) (Fin 2) :=
  QueryLearner.ofNonadaptive (fun _ => []) fun _ j x => x j

private theorem hasCircuit_projLearner : projLearner.HasCircuit 0 0 :=
  QueryLearner.hasCircuit_ofNonadaptive (fun _ _ _ _ => rfl) fun j =>
    ⟨Fin.elim0, fun z => z (Fin.natAdd 0 j),
      le_of_eq (complexity_wiring (I := interpretation) fun _ : Fin 1 => Fin.natAdd 0 j),
      fun f x => (Fin.append_right (fun i : Fin 0 => f i.elim0) x j).symm⟩

/-- Boundary witness for `hasCircuit_bestOf` at `t = 0`: when two runs output distinct hypotheses
(`x 0` vs `x 1`) and tie with agreement count `0` on the empty sample, the circuit witness
evaluates to run `0`'s hypothesis (first-maximizer tie-breaking). -/
example (f : BooleanFunction 2) (x : BitString 2) :
    ∃ (pts : Fin (2 * 0 + 0) → BitString 2) (F : BooleanFunction ((2 * 0 + 0) + 2)),
      complexity interpretation (single F) ≤ bestOfCircuitBound 2 0 0 ∧
        F (Fin.append (fun i => f (pts i)) x) = x 0 := by
  let ω : Fin 2 → Fin 2 := id
  obtain ⟨pts, F, hcomp, hev⟩ := hasCircuit_bestOf (k := 2) (t := 0) hasCircuit_projLearner
    (ω, Fin.elim0)
  refine ⟨pts, F, hcomp, ?_⟩
  rw [← hev f x, QueryLearner.eval_bestOf]
  have hsel : QueryLearner.selectBest f (fun j => (projLearner (ω j)).eval f) Fin.elim0 = 0 := by
    rw [QueryLearner.selectBest_eq_iff]
    intro j'
    have hnot : ¬(j'.val < (0 : Fin 2).val) := Nat.not_lt_zero _
    simp only [hnot, ↓reduceIte, QueryLearner.agreeCount_eq_card]
    exact le_rfl
  rw [hsel]
  exact congrFun (QueryLearner.eval_ofNonadaptive (fun _ _ _ _ => rfl) f (ω 0)) x

/-- Sharp support bound: every function of De Morgan complexity `≤ s` depends on at most `s + 1`
coordinates. -/
example {n s : ℕ} {f : BooleanFunction n} (hf : f ∈ Boolean.computableFunctions n s) :
    ∃ S : Finset (Fin n), #S ≤ s + 1 ∧ DependsOn f (S : Set (Fin n)) :=
  exists_dependsOn_card_le_of_mem_computableFunctions hf

/-- Named fields on `CikkCompressedSeed` are directly accessible without tuple projection chains. -/
example {n m₀ ℓ e' g : ℕ} (s : CikkCompressedSeed n m₀ ℓ e' g) :
    CikkCompressedSeed n m₀ ℓ e' g :=
  ⟨s.hash, s.pad, s.inner⟩

private theorem cikkCompressedBase_nonvacuous (n ℓ : ℕ) (hℓ : ℓ = 220) :
    let M := ⌈((computableFunctionsLogBound n 1 : ℝ) + (n : ℝ) + 2) / (1 / 16 : ℝ)⌉₊
    let D : Set (BooleanFunction ℓ) :=
      {F | 2 ^ ℓ / (5 * ℓ) < complexity interpretation (single F)}
    ∃ xs : Fin M → BitString n,
      (cikkCompressedBase (m₀ := 32) (ℓ := ℓ) (e' := 3) (g := ℓ + 2) xs (truthTableTest D)).Learns
        (cikkCompressedSeed n 32 ℓ 3 (ℓ + 2))
        (Boolean.computableFunctions n 1) ((1 : ℝ) / 2) (1 - 1 / 4) ∧
      (cikkCompressedBase (m₀ := 32) (ℓ := ℓ) (e' := 3) (g := ℓ + 2) xs
        (truthTableTest D)).HasCircuit
        (M + M * n + 2 ^ (2 * ℓ + 10 * (ℓ + 2) + 6 * 3 + 61))
        (2 ^ (58 * (ℓ + 2) + 38 * 3 + 3 * ℓ + 354) *
            (complexity interpretation (single (truthTableTest D)) + 1) +
          32 * (2 * (n * (M * 6 + 4) + 1) + 5)) := by
  intro M D
  obtain ⟨xs, hxs⟩ := exists_heavy_influence_samples n 1 (τ := 1 / 16) (by norm_num) (by norm_num)
  refine ⟨xs, ?_, hasCircuit_cikkCompressedBase xs (truthTableTest D)⟩
  have hdense : 2 ^ 2 ^ ℓ * 2 ^ (ℓ + 1) ≤ 2 ^ (ℓ + 2) * D.ncard := by
    have hhalf := two_pow_two_pow_le_two_mul_ncard_setOf_lt_complexity (n := ℓ) (by omega)
    calc 2 ^ 2 ^ ℓ * 2 ^ (ℓ + 1)
        ≤ 2 * D.ncard * 2 ^ (ℓ + 1) := Nat.mul_le_mul_right _ hhalf
      _ = 2 ^ (ℓ + 2) * D.ncard := by
          rw [show 2 * D.ncard * 2 ^ (ℓ + 1) = (2 * 2 ^ (ℓ + 1)) * D.ncard by ring,
            ← pow_succ']
  have hbound : cikkPPolyBound 32 ℓ 3 (ℓ + 2) 1 ≤ 2 ^ ℓ / (5 * ℓ) := by
    rw [cikkPPolyBound_def]
    have hk : cikkK 3 (ℓ + 2) ≤ 2 ^ 24 := by
      calc cikkK 3 (ℓ + 2) ≤ 2 ^ (3 + 10) * (6 * (ℓ + 2) + 3 * 3 + 36) := cikkK_le 3 (ℓ + 2)
        _ ≤ 2 ^ 13 * 2 ^ 11 := Nat.mul_le_mul_left _ (by omega)
        _ = 2 ^ 24 := by rw [← pow_add]
    have h33k : cikkK 3 (ℓ + 2) * 32 + cikkK 3 (ℓ + 2) ≤ 2 ^ 30 := by
      calc cikkK 3 (ℓ + 2) * 32 + cikkK 3 (ℓ + 2) = 33 * cikkK 3 (ℓ + 2) := by ring
        _ ≤ 2 ^ 6 * 2 ^ 24 := Nat.mul_le_mul (by omega) hk
        _ = 2 ^ 30 := by rw [← pow_add]
    have hbase : ℓ + (cikkK 3 (ℓ + 2) * 1 + 6 * (cikkK 3 (ℓ + 2) * 32 + cikkK 3 (ℓ + 2)) ^ 2 + 3) +
        1 ≤ 2 ^ 63 := by
      have hsq : (cikkK 3 (ℓ + 2) * 32 + cikkK 3 (ℓ + 2)) ^ 2 ≤ 2 ^ 60 := by
        calc (cikkK 3 (ℓ + 2) * 32 + cikkK 3 (ℓ + 2)) ^ 2 ≤ (2 ^ 30) ^ 2 :=
              Nat.pow_le_pow_left h33k 2
          _ = 2 ^ 60 := by rw [← pow_mul]
      have hk60 : cikkK 3 (ℓ + 2) ≤ 2 ^ 60 :=
        hk.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hℓ4 : ℓ + 4 ≤ 2 ^ 60 :=
        (by omega : ℓ + 4 ≤ 2 ^ 8).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      calc ℓ + (cikkK 3 (ℓ + 2) * 1 + 6 * (cikkK 3 (ℓ + 2) * 32 + cikkK 3 (ℓ + 2)) ^ 2 + 3) + 1
          = (ℓ + 4) + cikkK 3 (ℓ + 2) + 6 * (cikkK 3 (ℓ + 2) * 32 + cikkK 3 (ℓ + 2)) ^ 2 := by ring
        _ ≤ 2 ^ 60 + 2 ^ 60 + 6 * 2 ^ 60 :=
            Nat.add_le_add (Nat.add_le_add hℓ4 hk60) (Nat.mul_le_mul_left 6 hsq)
        _ = 2 ^ 3 * 2 ^ 60 := by ring
        _ = 2 ^ 63 := by rw [← pow_add]
    have hpoly : 280 *
        (ℓ + (cikkK 3 (ℓ + 2) * 1 + 6 * (cikkK 3 (ℓ + 2) * 32 + cikkK 3 (ℓ + 2)) ^ 2 + 3) + 1) ^ 3 ≤
        2 ^ 198 := by
      calc 280 *
            (ℓ + (cikkK 3 (ℓ + 2) * 1 + 6 * (cikkK 3 (ℓ + 2) * 32 + cikkK 3 (ℓ + 2)) ^ 2 + 3) +
              1) ^ 3
          ≤ 2 ^ 9 * (2 ^ 63) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hbase 3)
        _ = 2 ^ 9 * 2 ^ 189 := by rw [← pow_mul]
        _ = 2 ^ 198 := by rw [← pow_add]
    refine hpoly.trans ((Nat.le_div_iff_mul_le (by omega)).2 ?_)
    calc 2 ^ 198 * (5 * ℓ) ≤ 2 ^ 198 * 2 ^ 11 := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ 209 := by rw [← pow_add]
      _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact learns_cikkCompressedBase (ε := 1) (τ := 1 / 16)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hxs hdense fun F hF => hbound.trans_lt hF

/-- Unconditional non-vacuous instantiation of `learns_cikkCompressedBase` and
`hasCircuit_cikkCompressedBase` for `Boolean.computableFunctions n 1` at `ℓ = 220`. -/
example (n : ℕ) :
    let M := ⌈((computableFunctionsLogBound n 1 : ℝ) + (n : ℝ) + 2) / (1 / 16 : ℝ)⌉₊
    let D : Set (BooleanFunction 220) :=
      {F | 2 ^ 220 / (5 * 220) < complexity interpretation (single F)}
    ∃ xs : Fin M → BitString n,
      (cikkCompressedBase (m₀ := 32) (ℓ := 220) (e' := 3) (g := 220 + 2) xs
        (truthTableTest D)).Learns
        (cikkCompressedSeed n 32 220 3 (220 + 2))
        (Boolean.computableFunctions n 1) ((1 : ℝ) / 2) (1 - 1 / 4) ∧
      (cikkCompressedBase (m₀ := 32) (ℓ := 220) (e' := 3) (g := 220 + 2) xs
        (truthTableTest D)).HasCircuit
        (M + M * n + 2 ^ (2 * 220 + 10 * (220 + 2) + 6 * 3 + 61))
        (2 ^ (58 * (220 + 2) + 38 * 3 + 3 * 220 + 354) *
            (complexity interpretation (single (truthTableTest D)) + 1) +
          32 * (2 * (n * (M * 6 + 4) + 1) + 5)) :=
  cikkCompressedBase_nonvacuous n 220 rfl

end CslibFrontierTests.CIKKCircuit
