/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.MachineLearning.UniformLearning.CryptoHardness.NaturalProperty

/-!
# Tests: low-agreement `P/poly`-natural property step

Two concrete checked clients for the intermediate `P/poly`-natural step in
`CslibFrontier.MachineLearning.UniformLearning.CryptoHardness.NaturalProperty`:

* `zeroLearner`: makes no queries and outputs the constant `false`. It learns `{fun _ => false}`
  exactly with one seed; its low-agreement property at threshold `1` excludes the constant, holds
  for at least half of all functions, and is `P/poly`-natural and useful against every class of
  languages whose slices are eventually constant `false`.
* `projLearner`: queries the `n` standard basis vectors and outputs `⋁ i, f e_i ∧ x i`. By
  `one_le_complexity_single`, every function of De Morgan circuit complexity `≤ 0` is a coordinate
  projection, so at every `n ≥ 1` `projLearner` learns the `n`-bit slices of the nonempty class
  `SIZE projSize` (`projSize 0 = 1`, `projSize (n + 1) = 0`) exactly with one seed, `n` queries
  and `2 n + 1` gates, witnessing non-vacuity of
  `isNatural_PPoly_and_isUseful_SIZE_of_card_le_of_gap`.
-/

namespace CslibFrontierTests.LearningNaturalProperty

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.NaturalProof
  Cslib.MachineLearning.UniformLearning Filter

variable {n : ℕ}

/-- Make no queries and output the constant `false`. -/
private noncomputable def zeroLearner : QueryLearner (Fin n) Unit :=
  QueryLearner.ofNonadaptive (fun _ => []) fun _ _ _ => false

private theorem eval_zeroLearner (f : BooleanFunction n) :
    (zeroLearner ()).eval f = fun _ => false :=
  QueryLearner.eval_ofNonadaptive (fun _ _ _ _ => rfl) f ()

/-- The toy learner has no queries and a circuit with one gate: a constant. -/
private theorem hasCircuit_zeroLearner : (zeroLearner (n := n)).HasCircuit 0 1 :=
  QueryLearner.hasCircuit_ofNonadaptive (fun _ _ _ _ => rfl)
    fun _ => ⟨Fin.elim0, fun _ => false, (Synthesis.const false).complexity_le, fun _ _ => rfl⟩

/-- The toy learner learns the constant exactly, with probability one. -/
private theorem learns_zeroLearner :
    (zeroLearner (n := n)).Learns (Cslib.Probability.PMF.uniformOfFintype Unit)
      {fun _ => false} 0 0 := by
  rw [QueryLearner.learns_iff]
  rintro f rfl
  simp [eval_zeroLearner]

private theorem queriesAtMost_zeroLearner : (zeroLearner (n := n)).QueriesAtMost 0 :=
  fun ω => QueryLearner.depth_ofNonadaptive_le _ _ ω

/-- **Usefulness.** The constant is not in the property. -/
example : (fun _ => false) ∉ (zeroLearner (n := n)).lowAgreement ((1 - 0) * (1 - 0)) :=
  QueryLearner.notMem_lowAgreement learns_zeroLearner zero_le_one le_rfl rfl

/-- **Largeness.** At least `1 - (1 / 2 + 0 / 2 ^ (n + 1)) = 1 / 2` of all functions are in the
property. -/
example [DecidablePred (· ∈ (zeroLearner (n := n)).lowAgreement 1)] :
    (1 / 2 : ℝ) ≤ (Finset.dens {g | g ∈ (zeroLearner (n := n)).lowAgreement 1} : ℝ) := by
  have h := QueryLearner.sub_le_dens_lowAgreement (A := zeroLearner (n := n))
    queriesAtMost_zeroLearner le_rfl
  norm_num at h
  convert h using 1

/-- **Asymptotically natural and useful** for the constant-`false` class. -/
example {Λ : Set (Language Bool)} (hΛ : ∀ L ∈ Λ, ∀ᶠ n in atTop, L.slice n = fun _ => false) :
    IsNatural PPoly (fun n => (zeroLearner (n := n)).lowAgreement ((1 - 0) * (1 - 0))) ∧
      IsUseful Λ fun n => (zeroLearner (n := n)).lowAgreement ((1 - 0) * (1 - 0)) := by
  refine ⟨isNatural_PPoly_lowAgreement_of_card_le_of_gap (q := fun _ => 0) (t := fun _ => 1 + 7)
    (c := 3) (fun n => ?_) (fun n => ?_) (fun n => hasCircuit_zeroLearner.hasCircuitTests)
    (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => le_rfl) ?_,
    isUseful_lowAgreement (Eventually.of_forall fun n => learns_zeroLearner)
      (fun _ => zero_le_one) (fun _ => le_rfl) hΛ⟩
  · simp only [Fintype.card_unit]
    exact Nat.one_le_two_pow
  · calc 1 + 7 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (3 * (n + 1)) := Nat.pow_le_pow_right two_pos (by omega)
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h : (2 : ℝ) ≤ 2 ^ (3 * n) := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (3 * n) := pow_le_pow_right₀ one_le_two (by omega)
    have h' : ((2 : ℝ) ^ (3 * n))⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    norm_num
    linarith

/-- The `i`-th standard basis vector on `n` bits. -/
private def basisVec (i : Fin n) : BitString n := fun j => decide (i = j)

/-- Query all `n` standard basis vectors and output `⋁ i, f (basisVec i) ∧ x i`. -/
private noncomputable def projLearner : QueryLearner (Fin n) Unit :=
  QueryLearner.ofNonadaptive (fun _ => List.ofFn basisVec)
    fun f _ x => decide (∃ i : Fin n, (f (basisVec i) && x i) = true)

private theorem projLearner_congr {f₁ f₂ : BooleanFunction n}
    (h : ∀ y ∈ List.ofFn basisVec, f₁ y = f₂ y) :
    (fun x : BitString n => decide (∃ i : Fin n, (f₁ (basisVec i) && x i) = true)) =
      fun x : BitString n => decide (∃ i : Fin n, (f₂ (basisVec i) && x i) = true) := by
  funext x
  have hmem : ∀ i : Fin n, f₁ (basisVec i) = f₂ (basisVec i) := fun i =>
    h _ (List.mem_ofFn.2 ⟨i, rfl⟩)
  simp only [hmem]

private theorem eval_projLearner (f : BooleanFunction n) :
    (projLearner ()).eval f = fun x => decide (∃ i : Fin n, (f (basisVec i) && x i) = true) :=
  QueryLearner.eval_ofNonadaptive (fun _ _ _ h => projLearner_congr h) f ()

/-- `projLearner` has `n` non-adaptive queries and a circuit of at most `2 * n + 1` gates. -/
private theorem hasCircuit_projLearner : (projLearner (n := n)).HasCircuit n (2 * n + 1) := by
  refine QueryLearner.hasCircuit_ofNonadaptive (fun _ _ _ h => projLearner_congr h) fun _ => ?_
  let F : BooleanFunction (n + n) := fun y =>
    decide (∃ i : Fin n, (y (Fin.castAdd n i) && y (Fin.natAdd n i)) = true)
  obtain ⟨g, hg, hsyn⟩ := Synthesis.exists_exists_mem (s := inputs (n + n))
    (Finset.univ : Finset (Fin n))
    (fun i (y : BitString (n + n)) => y (Fin.castAdd n i) && y (Fin.natAdd n i))
    (c := 1) (m := n) (by simp) fun i _ =>
      (Synthesis.of_mem (s := inputs (n + n)) ⟨Fin.castAdd n i, rfl⟩).and
        (Synthesis.of_mem (s := inputs (n + n)) ⟨Fin.natAdd n i, rfl⟩)
  have hFg : F = g := funext fun y => Bool.eq_iff_iff.2 <| by
    simp only [F, decide_eq_true_iff, hg, Finset.mem_univ, true_and]
  refine ⟨basisVec, F, ?_, fun f x => ?_⟩
  · simpa only [hFg, Nat.mul_comm] using hsyn.complexity_le
  · simp only [F, Fin.append_left, Fin.append_right]

/-- `projLearner` learns every function of De Morgan circuit complexity `≤ 0` (the coordinate
projections) exactly, with one seed. -/
private theorem learns_projLearner_zero :
    (projLearner (n := n)).Learns (Cslib.Probability.PMF.uniformOfFintype Unit)
      {f | complexity interpretation (single f) ≤ 0} 0 0 := by
  rw [QueryLearner.learns_iff]
  intro f hf
  change complexity interpretation (single f) ≤ 0 at hf
  have hex : ∃ i : Fin n, f = fun x => x i := by
    by_contra h
    push Not at h
    have := one_le_complexity_single (I := interpretation) h
    omega
  obtain ⟨i, rfl⟩ := hex
  have heval : (projLearner ()).eval (fun x => x i) = fun x => x i := by
    rw [eval_projLearner]
    funext x
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    constructor
    · rintro ⟨j, hj⟩
      simp only [Bool.and_eq_true, basisVec, decide_eq_true_iff] at hj
      exact hj.1 ▸ hj.2
    · intro hx
      exact ⟨i, by simp [basisVec, hx]⟩
  simp [heval]

/-- Size schedule `1` at `n = 0` and `0` at `n ≥ 1`, so `SIZE projSize` is nonempty (at `n = 0`
every function needs at least one gate by `one_le_complexity_single`, while at `n ≥ 1` the
coordinate projections cost `0` gates). -/
private def projSize : ℕ → ℕ
  | 0 => 1
  | _ + 1 => 0

/-- Checked witness that `SIZE projSize` is nonempty: the language whose slice is constant `false`
at `n = 0` and the first-bit dictator `x ↦ x 0` at `n ≥ 1` lies in `SIZE projSize`. -/
example :
    Language.ofSlices (fun | 0 => fun _ => false | _ + 1 => fun x => x 0) ∈ SIZE projSize := by
  rintro (_ | n)
  · simp only [Language.slice_ofSlices, projSize]
    exact (Synthesis.const false).complexity_le
  · simp only [Language.slice_ofSlices, projSize, complexity_single_proj, le_rfl]

/-- **Checked non-vacuous instance of `isNatural_PPoly_and_isUseful_SIZE_of_card_le_of_gap`** for
the nonempty class `SIZE projSize`: for all `n ≥ 1`, `projLearner` learns all `n` coordinate
projections (`complexity ≤ 0`) with `n` queries, `2 * n + 1` gates and one seed, yielding a
`P/poly`-natural property useful against `SIZE projSize`. -/
example :
    IsNatural PPoly (fun n => (projLearner (n := n)).lowAgreement ((1 - 0) * (1 - 0))) ∧
      IsUseful (SIZE projSize)
        fun n => (projLearner (n := n)).lowAgreement ((1 - 0) * (1 - 0)) := by
  refine isNatural_PPoly_and_isUseful_SIZE_of_card_le_of_gap
    (q := fun n => n) (t := fun n => 2 * n + 1 + 7) (c := 3)
    (fun n => ?_) (fun n => ?_) (fun n => hasCircuit_projLearner.hasCircuitTests) ?_
    (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ => le_rfl) ?_
  · simp only [Fintype.card_unit]
    exact Nat.one_le_two_pow
  · have hn : n < 2 ^ n := Nat.lt_two_pow_self
    have hpow : 2 ^ n * 8 ≤ 2 ^ (3 * (n + 1)) := by
      rw [show 8 = 2 ^ 3 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right two_pos (by omega)
    omega
  · filter_upwards [eventually_ge_atTop 1] with n hn
    cases n with
    | zero => omega
    | succ k => exact learns_projLearner_zero
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h4n : (4 * n : ℝ) ≤ 2 ^ (n + 1) := by
      have hnat : 4 * n ≤ 2 ^ (n + 1) := by
        induction n, hn using Nat.le_induction with
        | base => norm_num
        | succ k hk ih =>
            have hk4 : 4 ≤ 2 ^ (k + 1) := le_trans (by norm_num)
              (Nat.pow_le_pow_right two_pos (by omega : 2 ≤ k + 1))
            rw [pow_succ]
            omega
      exact_mod_cast hnat
    have hq : (n : ℝ) / 2 ^ (n + 1) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hpow : (4 : ℝ) ≤ 2 ^ (3 * n) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (3 * n) := pow_le_pow_right₀ one_le_two (by omega)
    have hinv : ((2 : ℝ) ^ (3 * n))⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    norm_num
    linarith

end CslibFrontierTests.LearningNaturalProperty
