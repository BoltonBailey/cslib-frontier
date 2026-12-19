/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.Defs
import CslibFrontier.Computability.PCP.TwoProverGame.XORGameParallelRepetition.BilinearSDP
import CslibFrontier.Computability.PCP.TwoProverGame.EntangledRepetition
import CslibFrontier.Foundations.Quantum.POVM.Postprocessing
import CslibFrontier.Tactic.SumRing

/-!
# CSUU Theorems 1 and 2: XOR composition and perfect parallel repetition

Proves both main theorems of [Cleve, Slofstra, Unger, Upadhyay][CleveSlofstraUngerUpadhyay2008]:
exact entangled bias multiplicativity under binary and `k`-fold XOR composition (`xorBias_xorProd`,
`xorBias_xorPow`), operational POVM pushforward equivalence with `k`-bit answer parity games
(`quantumValue_xorParityPow`), and exact conjunctive parallel repetition
(`quantumValue_pow_of_isStrictXORGame`).

## Main definitions

* `Cslib.PCP.QuantumStrategy.mapAnswers`: pushforward of a quantum strategy along answer maps.
* `Cslib.PCP.QuantumStrategy.xorTensor`: tensor-XOR composition of two binary quantum strategies.

## Main results

* `Cslib.PCP.TwoProverGame.xorBias_xorProd`, `Cslib.PCP.TwoProverGame.xorBias_xorPow`,
  `Cslib.PCP.TwoProverGame.quantumValue_xorPow`: CSUU Theorem 1.
* `Cslib.PCP.TwoProverGame.quantumValue_xorParityPow`: multi-bit parity equivalence.
* `Cslib.PCP.TwoProverGame.quantumValue_pow_of_isStrictXORGame`: CSUU Theorem 2.

## References

* [R. Cleve, W. Slofstra, F. Unger, S. Upadhyay, *Perfect parallel repetition theorem for quantum
  XOR proof systems*][CleveSlofstraUngerUpadhyay2008]
-/

public section

namespace Cslib.PCP

open Matrix Quantum Finset Real
open Cslib.BitString (signVal signVal_xor)
open scoped Kronecker ComplexOrder

namespace TwoProverGame

/-! ### CSUU Theorem 1: exact bias multiplicativity under XOR composition -/

section ParallelRepetition

/-- **CSUU Theorem 1 (product of two XOR games)**
([Cleve, Slofstra, Unger, Upadhyay, Theorem 1][CleveSlofstraUngerUpadhyay2008]):
the entangled XOR bias multiplies **exactly** under XOR composition:
`β*(G₁ ⊕ G₂) = β*(G₁) · β*(G₂)`. -/
theorem xorBias_xorProd {X₁ Y₁ X₂ Y₂ : Type*} [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    {G₁ : TwoProverGame X₁ Y₁ Bool Bool} {G₂ : TwoProverGame X₂ Y₂ Bool Bool}
    (h₁ : G₁.IsStrictXORGame) (h₂ : G₂.IsStrictXORGame) :
    (G₁.xorProd G₂).xorBias = G₁.xorBias * G₂.xorBias := by
  classical
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  rw [← bilinearOpt_xorWeightMatrix (isStrictXORGame_xorProd G₁ G₂).1,
    xorWeightMatrix_xorProd h₁ h₂, bilinearOpt_kronecker,
    bilinearOpt_xorWeightMatrix h₁.1, bilinearOpt_xorWeightMatrix h₂.1]

/-- Winning-probability form of `xorBias_xorProd`:
`ω*(G₁ ⊕ G₂) = (1 + (2 · ω*(G₁) - 1) · (2 · ω*(G₂) - 1)) / 2`. -/
theorem quantumValue_xorProd {X₁ Y₁ X₂ Y₂ : Type*} [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    {G₁ : TwoProverGame X₁ Y₁ Bool Bool} {G₂ : TwoProverGame X₂ Y₂ Bool Bool}
    (h₁ : G₁.IsStrictXORGame) (h₂ : G₂.IsStrictXORGame) :
    (G₁.xorProd G₂).quantumValue =
      (1 + (2 * G₁.quantumValue - 1) * (2 * G₂.quantumValue - 1)) / 2 := by
  rw [(isStrictXORGame_xorProd G₁ G₂).quantumValue_eq_half_add_half_bias,
    xorBias_xorProd h₁ h₂, h₁.xorBias_eq, h₂.xorBias_eq]

private theorem decide_xorPow_accepts_true_false {X Y : Type*} [Finite X] [Finite Y]
    (G : TwoProverGame X Y Bool Bool) [∀ x y a b, Decidable (G.accepts x y a b)]
    (k : ℕ) [∀ x y a b, Decidable ((G.xorPow k).accepts x y a b)]
    (xs : Fin k → X) (ys : Fin k → Y) :
    decide ((G.xorPow k).accepts xs ys true false) =
      Cslib.parity k fun i => decide (G.accepts (xs i) (ys i) true false) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, xorPow_accepts]
  simp

private theorem quantumValue_eq_one_of_forall_accepts {X Y A B : Type*}
    [Fintype A] [Fintype B] (G : TwoProverGame X Y A B) (ha : X → A) (hb : Y → B)
    (hacc : ∀ x y, G.accepts x y (ha x) (hb y)) : G.quantumValue = 1 := by
  classical
  refine le_antisymm G.quantumValue_le_one ?_
  have hw : G.winProb ha hb = 1 := by
    rw [TwoProverGame.winProb,
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun ⟨x, y⟩ _ => hacc x y, ENNReal.toReal_one]
  rw [← hw, ← G.quantumWinProb_ofDeterministic ha hb]
  exact G.quantumWinProb_le_quantumValue _

private theorem xorWeightMatrix_xorPow_succ {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (k : ℕ)
    [∀ x y a b, Decidable ((G.xorPow (k + 1)).accepts x y a b)]
    [∀ x y a b, Decidable ((G.xorPow k).accepts x y a b)] :
    (G.xorPow (k + 1)).xorWeightMatrix.submatrix
        (Fin.snocEquiv fun _ : Fin (k + 1) => X)
        (Fin.snocEquiv fun _ : Fin (k + 1) => Y) =
      G.xorWeightMatrix ⊗ₖ (G.xorPow k).xorWeightMatrix := by
  ext ⟨x, xs⟩ ⟨y, ys⟩
  simp only [Matrix.submatrix_apply, Fin.snocEquiv_apply, xorWeightMatrix_apply,
    Matrix.kroneckerMap_apply, (isStrictXORGame_xorPow G (k + 1)).xorCoeff_eq_signVal,
    (isStrictXORGame_xorPow G k).xorCoeff_eq_signVal, hG.xorCoeff_eq_signVal, xorPow_questions]
  rw [questions_pow_apply, Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, ← questions_pow_apply, ENNReal.toReal_mul]
  have hdec_snoc : (fun i : Fin (k + 1) =>
      decide (G.accepts (Fin.snoc (α := fun _ => X) xs x i)
        (Fin.snoc (α := fun _ => Y) ys y i) true false)) =
      Fin.snoc (fun i : Fin k => decide (G.accepts (xs i) (ys i) true false))
        (decide (G.accepts x y true false)) :=
    funext fun i => Fin.lastCases (by simp) (fun _ => by simp) i
  rw [decide_xorPow_accepts_true_false, hdec_snoc, Cslib.parity_snoc,
    ← decide_xorPow_accepts_true_false, signVal_xor]
  ring

/-- **CSUU Theorem 1 (`k`-fold XOR composition)**
([Cleve, Slofstra, Unger, Upadhyay, Theorem 1][CleveSlofstraUngerUpadhyay2008]):
`β*(G^{⊕k}) = β*(G)^k` for all `k : ℕ`. -/
theorem xorBias_xorPow {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) (k : ℕ) :
    (G.xorPow k).xorBias = G.xorBias ^ k := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  induction k with
  | zero =>
    have hq : (G.xorPow 0).quantumValue = 1 :=
      quantumValue_eq_one_of_forall_accepts (G.xorPow 0) (fun _ => false) (fun _ => false)
        fun x y => (xorPow_accepts G 0 x y false false).mpr (by simp [Cslib.parity, Cslib.parityOn])
    rw [pow_zero, (isStrictXORGame_xorPow G 0).xorBias_eq, hq]
    norm_num
  | succ k ih =>
    rw [pow_succ', ← ih, ← bilinearOpt_xorWeightMatrix (isStrictXORGame_xorPow G (k + 1)).1,
      ← bilinearOpt_submatrix (G.xorPow (k + 1)).xorWeightMatrix
        (Fin.snocEquiv fun _ : Fin (k + 1) => X) (Fin.snocEquiv fun _ : Fin (k + 1) => Y),
      xorWeightMatrix_xorPow_succ hG k, bilinearOpt_kronecker,
      bilinearOpt_xorWeightMatrix hG.1,
      bilinearOpt_xorWeightMatrix (isStrictXORGame_xorPow G k).1]

/-- Winning-probability form of CSUU Theorem 1:
`ω*(G^{⊕k}) = (1 + (2 · ω*(G) - 1)^k) / 2`. -/
theorem quantumValue_xorPow {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) (k : ℕ) :
    (G.xorPow k).quantumValue = (1 + (2 * G.quantumValue - 1) ^ k) / 2 := by
  rw [(isStrictXORGame_xorPow G k).quantumValue_eq_half_add_half_bias, xorBias_xorPow hG k,
    hG.xorBias_eq]

end ParallelRepetition

end TwoProverGame

/-! ### Operational tensor-XOR strategies and multi-bit parity equivalence -/

namespace QuantumStrategy

section MapAnswers

variable {X Y A B A' B' ι κ : Type*}
  [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [DecidableEq A'] [DecidableEq B']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (S : QuantumStrategy X Y A B ι κ) (fA : A → A') (fB : B → B')

/-- Pushforward of a quantum strategy along answer-relabelling maps `fA : A → A'`, `fB : B → B'`,
delegating to `Cslib.Quantum.POVM.map`. -/
noncomputable def mapAnswers : QuantumStrategy X Y A' B' ι κ where
  state := S.state
  norm_state := S.norm_state
  alice x := (S.alice x).map fA
  bob y := (S.bob y).map fB

@[simp] theorem mapAnswers_state : (S.mapAnswers fA fB).state = S.state := by
  rfl

theorem answers_mapAnswers (x : X) (y : Y) :
    (S.mapAnswers fA fB).answers x y = (S.answers x y).map (Prod.map fA fB) := by
  simp only [QuantumStrategy.answers, mapAnswers, Quantum.POVM.kronecker_map,
    Quantum.POVM.measure_map]

theorem prob_mapAnswers (x : X) (y : Y) (a' : A') (b' : B') :
    (S.mapAnswers fA fB).prob x y a' b' =
      ∑ a ∈ Finset.univ.filter (fun a => fA a = a'),
        ∑ b ∈ Finset.univ.filter (fun b => fB b = b'), S.prob x y a b := by
  simp only [QuantumStrategy.prob, POVM.prob, mapAnswers, Quantum.POVM.kronecker_map,
    Quantum.POVM.map_effect, Matrix.sum_mulVec, _root_.dotProduct_sum, Complex.re_sum,
    Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : fA a = a'
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : fB b = b' <;> simp [ha, hb, Quantum.POVM.kronecker]
  · simp [ha]

end MapAnswers

private theorem correlation_eq_sum_signVal {X Y ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y Bool Bool ι κ) (x : X) (y : Y) :
    S.correlation x y = ∑ a : Bool, ∑ b : Bool, signVal a * signVal b * S.prob x y a b := by
  rw [S.correlation_eq x y]
  simp [signVal]
  ring

section XorTensor

variable {X₁ Y₁ X₂ Y₂ ι₁ κ₁ ι₂ κ₂ : Type*}
  [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
  [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
  (S₁ : QuantumStrategy X₁ Y₁ Bool Bool ι₁ κ₁) (S₂ : QuantumStrategy X₂ Y₂ Bool Bool ι₂ κ₂)

/-- Pushforward of two independent quantum strategies `S₁ ⊗ S₂` along answer parity `a₁ ^^ a₂`,
providing an operational strategy for `G₁.xorProd G₂` winning with bias
`2(ω_q(S₁) - 1/2) · 2(ω_q(S₂) - 1/2)`. -/
noncomputable def xorTensor :
    QuantumStrategy (X₁ × X₂) (Y₁ × Y₂) Bool Bool (ι₁ × ι₂) (κ₁ × κ₂) :=
  (S₁.tensor S₂).mapAnswers (fun p => p.1 ^^ p.2) (fun p => p.1 ^^ p.2)

theorem answers_xorTensor (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (S₁.xorTensor S₂).answers x y =
      (S₁.answers x.1 y.1).bind fun ab₁ =>
        (S₂.answers x.2 y.2).map fun ab₂ => (ab₁.1 ^^ ab₂.1, ab₁.2 ^^ ab₂.2) := by
  rw [xorTensor, answers_mapAnswers, answers_tensor, PMF.map_comp, PMF.map_bind]
  congr 1
  funext ab₁
  exact PMF.map_comp _ _ _

theorem correlation_xorTensor (x : X₁ × X₂) (y : Y₁ × Y₂) :
    (S₁.xorTensor S₂).correlation x y = S₁.correlation x.1 y.1 * S₂.correlation x.2 y.2 := by
  rw [correlation_eq_sum_signVal, correlation_eq_sum_signVal, correlation_eq_sum_signVal]
  simp [xorTensor, prob_mapAnswers, prob_tensor, Finset.sum_filter,
    Fintype.sum_prod_type, signVal]
  ring

end XorTensor

theorem correlation_mapAnswers {X Y A B ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (S : QuantumStrategy X Y A B ι κ) (fA : A → Bool) (fB : B → Bool) (x : X) (y : Y) :
    (S.mapAnswers fA fB).correlation x y =
      ∑ a : A, ∑ b : B, signVal (fA a) * signVal (fB b) * S.prob x y a b := by
  have hite (p : Prop) [Decidable p] (g : B → ℝ) :
      (if p then ∑ b : B, g b else 0) = ∑ b : B, if p then g b else 0 := by
    split_ifs <;> simp
  rw [correlation_eq_sum_signVal]
  simp only [prob_mapAnswers, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero, hite,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  cases fA a <;> cases fB b <;> simp [signVal]

end QuantumStrategy

namespace TwoProverGame

theorem quantumWinProb_xorProd_xorTensor {X₁ Y₁ X₂ Y₂ ι₁ κ₁ ι₂ κ₂ : Type*}
    [Finite X₁] [Finite Y₁] [Finite X₂] [Finite Y₂]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype κ₁] [DecidableEq κ₁]
    [Fintype ι₂] [DecidableEq ι₂] [Fintype κ₂] [DecidableEq κ₂]
    {G₁ : TwoProverGame X₁ Y₁ Bool Bool} {G₂ : TwoProverGame X₂ Y₂ Bool Bool}
    (h₁ : G₁.IsStrictXORGame) (h₂ : G₂.IsStrictXORGame)
    (S₁ : QuantumStrategy X₁ Y₁ Bool Bool ι₁ κ₁) (S₂ : QuantumStrategy X₂ Y₂ Bool Bool ι₂ κ₂) :
    (G₁.xorProd G₂).quantumWinProb (S₁.xorTensor S₂) - 1 / 2 =
      2 * (G₁.quantumWinProb S₁ - 1 / 2) * (G₂.quantumWinProb S₂ - 1 / 2) := by
  classical
  let _ := Fintype.ofFinite X₁
  let _ := Fintype.ofFinite Y₁
  let _ := Fintype.ofFinite X₂
  let _ := Fintype.ofFinite Y₂
  have h1 := h₁.trivialWinProb_eq_half ▸ quantumWinProb_sub_trivialWinProb h₁.1 S₁
  have h2 := h₂.trivialWinProb_eq_half ▸ quantumWinProb_sub_trivialWinProb h₂.1 S₂
  have h12 := (isStrictXORGame_xorProd G₁ G₂).trivialWinProb_eq_half ▸
    quantumWinProb_sub_trivialWinProb (isStrictXORGame_xorProd G₁ G₂).1 (S₁.xorTensor S₂)
  rw [h12, h1, h2]
  sum_ring [← xorWeightMatrix_apply, xorWeightMatrix_xorProd h₁ h₂,
    QuantumStrategy.correlation_xorTensor, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]

theorem quantumWinProb_mapAnswers {X Y A B A' B' ι κ : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    [DecidableEq A'] [DecidableEq B'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (G' : TwoProverGame X Y A' B') (P : X → Y → A → B → Prop)
    (fA : A → A') (fB : B → B')
    (hiff : ∀ x y a b, P x y a b ↔ G'.accepts x y (fA a) (fB b))
    (S : QuantumStrategy X Y A B ι κ) :
    ({ questions := G'.questions, accepts := P } : TwoProverGame X Y A B).quantumWinProb S =
      G'.quantumWinProb (S.mapAnswers fA fB) := by
  let G : TwoProverGame X Y A B := { questions := G'.questions, accepts := P }
  have hmap : (G'.questions.bind fun q =>
      ((S.mapAnswers fA fB).answers q.1 q.2).map fun ab => (q, ab)) =
      (G'.questions.bind fun q => (S.answers q.1 q.2).map fun ab => (q, ab)).map
        (Prod.map id (Prod.map fA fB)) := by
    simp only [PMF.map_bind, QuantumStrategy.answers_mapAnswers, PMF.map_comp]
    rfl
  have hpre : Prod.map id (Prod.map fA fB) ⁻¹' {z | G'.AcceptsRound z} = {z | G.AcceptsRound z} :=
    Set.ext fun ⟨⟨x, y⟩, a, b⟩ => (hiff x y a b).symm
  rw [TwoProverGame.quantumWinProb, TwoProverGame.quantumWinProb,
    G.answersWinProb_eq, G'.answersWinProb_eq]
  dsimp only [G]
  rw [hmap, PMF.toOuterMeasure_map_apply, hpre]

private theorem quantumValue_le_of_mapAnswers {X Y A B A' B' : Type*}
    [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    (G : TwoProverGame X Y A B) (G' : TwoProverGame X Y A' B')
    (hq : G.questions = G'.questions) (fA : A → A') (fB : B → B')
    (hiff : ∀ x y a b, G.accepts x y a b ↔ G'.accepts x y (fA a) (fB b)) :
    G.quantumValue ≤ G'.quantumValue := by
  classical
  refine G.quantumValue_le G'.quantumValue_nonneg fun {ι κ _ _ _ _} S => ?_
  have hG : ({ questions := G'.questions, accepts := G.accepts } : TwoProverGame X Y A B) = G := by
    cases G
    congr
    exact hq.symm
  have hwin := quantumWinProb_mapAnswers G' G.accepts fA fB hiff S
  rw [hG] at hwin
  exact hwin ▸ G'.quantumWinProb_le_quantumValue (S.mapAnswers fA fB)

/-- The multi-bit answer parity game `xorParityPow G k` (`Fin k → Bool` answers) has the **exact
same entangled value** as the single-bit XOR power game `xorPow G k`. -/
theorem quantumValue_xorParityPow {X Y : Type*} [Finite X] [Finite Y]
    (G : TwoProverGame X Y Bool Bool) (k : ℕ) :
    (G.xorParityPow k).quantumValue = (G.xorPow k).quantumValue := by
  classical
  refine le_antisymm
    (quantumValue_le_of_mapAnswers (G.xorParityPow k) (G.xorPow k)
      (by simp) (Cslib.parity k) (Cslib.parity k)
      fun x y a b => by rw [xorParityPow_accepts, xorPow_accepts]) ?_
  cases k with
  | zero =>
    have hq0 : (G.xorParityPow 0).quantumValue = 1 :=
      quantumValue_eq_one_of_forall_accepts (G.xorParityPow 0)
        (fun _ _ => false) (fun _ _ => false)
        fun x y => (xorParityPow_accepts G 0 x y _ _).mpr (by simp [Cslib.parity, Cslib.parityOn])
    exact hq0 ▸ (G.xorPow 0).quantumValue_le_one
  | succ n =>
    let emb : Bool → (Fin (n + 1) → Bool) := fun b i => if i = 0 then b else false
    have hemb (b : Bool) : Cslib.parity (n + 1) (emb b) = b := by
      simp only [Cslib.parity, Cslib.parityOn_eq_sum, Fin.sum_univ_succ, emb, ↓reduceIte,
        Fin.succ_ne_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      exact (congrArg (b + ·) (nsmul_zero n)).trans (add_zero b)
    exact quantumValue_le_of_mapAnswers (G.xorPow (n + 1)) (G.xorParityPow (n + 1))
      (by simp) emb emb fun x y a b => by rw [xorPow_accepts, xorParityPow_accepts, hemb, hemb]

/-- Explicit entangled value of the `k`-fold `(Fin k → Bool)`-answer XOR composition:
`ω*(xorParityPow G k) = (1 + (2 · ω*(G) - 1)^k) / 2`. -/
theorem quantumValue_xorParityPow_eq {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) (k : ℕ) :
    (G.xorParityPow k).quantumValue = (1 + (2 * G.quantumValue - 1) ^ k) / 2 := by
  rw [quantumValue_xorParityPow G k, quantumValue_xorPow hG k]

/-! ### CSUU Theorem 2: conjunctive perfect parallel repetition for entangled XOR games -/

private theorem indicator_eq_half_one_add_sign {X Y : Type*}
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (x : X) (y : Y) (a b : Bool) :
    (if G.accepts x y a b then (1 : ℝ) else 0) =
      (1 + signVal (decide (G.accepts x y true false)) * signVal a * signVal b) / 2 := by
  have hiff : G.accepts x y a b ↔ (a ^^ b) = decide (G.accepts x y true false) := by
    rw [hG.1 x y a b]
    cases a ^^ b <;> simp [hG.2 x y]
  rw [if_congr hiff rfl rfl]
  cases decide (G.accepts x y true false) <;> cases a <;> cases b <;> simp [signVal]

private theorem indicator_pow_eq_sum_subsets {X Y : Type*}
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) (a b : Fin k → Bool) :
    (if ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0) =
      (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k),
        (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
          signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) := by
  have hprod : (if ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0) =
      ∏ i : Fin k, if G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0 := by
    simpa only [Finset.mem_univ, forall_const] using
      (Finset.prod_boole (s := (Finset.univ : Finset (Fin k)))
        (p := fun i => G.accepts (x i) (y i) (a i) (b i))).symm
  rw [hprod]
  simp_rw [indicator_eq_half_one_add_sign hG, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [div_eq_mul_inv, mul_comm, ← inv_pow, ← one_div]
  congr 1
  simp_rw [add_comm (1 : ℝ)]
  rw [Finset.prod_add, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun M _ => by
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib,
      Cslib.BitString.signVal_parityOn]

private def subsetSplit {k : ℕ} (M : Finset (Fin k)) (eM : Fin M.card ≃ {i : Fin k // i ∈ M})
    (α : Type*) : ((Fin M.card → α) × ({i : Fin k // i ∉ M} → α)) ≃ (Fin k → α) where
  toFun p i := if h : i ∈ M then p.1 (eM.symm ⟨i, h⟩) else p.2 ⟨i, h⟩
  invFun f := (fun j => f (eM j).val, fun c => f c.val)
  left_inv := fun ⟨_, _⟩ => Prod.ext
    (funext fun j => by
      simp only [(eM j).property, ↓reduceDIte, Subtype.coe_eta, Equiv.symm_apply_apply])
    (funext fun c => by simp only [c.property, ↓reduceDIte, Subtype.coe_eta])
  right_inv f := funext fun i => by
    by_cases h : i ∈ M <;> simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]

private theorem questions_pow_subsetSplit {X Y : Type*} [Finite X] [Finite Y]
    (G : TwoProverGame X Y Bool Bool) {k : ℕ} (M : Finset (Fin k))
    (eM : Fin M.card ≃ {i : Fin k // i ∈ M})
    (xM : Fin M.card → X) (xC : {i : Fin k // i ∉ M} → X)
    (yM : Fin M.card → Y) (yC : {i : Fin k // i ∉ M} → Y) :
    ((G.pow k).questions (subsetSplit M eM X (xM, xC), subsetSplit M eM Y (yM, yC))).toReal =
      (∏ c : {i : Fin k // i ∉ M}, (G.questions (xC c, yC c)).toReal) *
        ((G.pow M.card).questions (xM, yM)).toReal := by
  classical
  rw [questions_pow_apply, questions_pow_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.prod_mul_prod_compl M, mul_comm]
  congr 1
  · rw [← Finset.prod_coe_sort Mᶜ]
    refine Fintype.prod_equiv (Equiv.subtypeEquivRight fun i => Finset.mem_compl) _ _ fun c => ?_
    have hc : c.val ∉ M := Finset.mem_compl.mp c.property
    simp only [subsetSplit, Equiv.coe_fn_mk, hc, ↓reduceDIte]
    rfl
  · rw [← Finset.prod_coe_sort M]
    refine (Fintype.prod_equiv eM _ _ fun j => ?_).symm
    simp only [subsetSplit, Equiv.coe_fn_mk, (eM j).property, ↓reduceDIte, Subtype.coe_eta,
      Equiv.symm_apply_apply]

private theorem subset_term_le_xorBias_pow {X Y ι κ : Type*} [Fintype X] [Fintype Y]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {G : TwoProverGame X Y Bool Bool} [∀ x y a b, Decidable (G.accepts x y a b)]
    (hG : G.IsStrictXORGame) (k : ℕ) (M : Finset (Fin k))
    (S : QuantumStrategy (Fin k → X) (Fin k → Y) (Fin k → Bool) (Fin k → Bool) ι κ) :
    (∑ x : Fin k → X, ∑ y : Fin k → Y,
      ((G.pow k).questions (x, y)).toReal *
        ((∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
          ∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
            signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) * S.prob x y a b)) ≤
      G.xorBias ^ M.card := by
  classical
  let m := M.card
  let C := {i : Fin k // i ∉ M}
  let eM : Fin m ≃ {i : Fin k // i ∈ M} := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let splitX := subsetSplit M eM X
  let splitY := subsetSplit M eM Y
  let wC (xC : C → X) (yC : C → Y) : ℝ := ∏ c : C, (G.questions (xC c, yC c)).toReal
  let Ssub (xC : C → X) (yC : C → Y) :
      QuantumStrategy (Fin m → X) (Fin m → Y) (Fin k → Bool) (Fin k → Bool) ι κ :=
    { state := S.state
      norm_state := S.norm_state
      alice := fun xM => S.alice (splitX (xM, xC))
      bob := fun yM => S.bob (splitY (yM, yC)) }
  let T (xC : C → X) (yC : C → Y) : QuantumStrategy (Fin m → X) (Fin m → Y) Bool Bool ι κ :=
    (Ssub xC yC).mapAnswers (Cslib.parityOn M) (Cslib.parityOn M)
  have hsgn (xM : Fin m → X) (xC : C → X) (yM : Fin m → Y) (yC : C → Y) :
      (∏ i ∈ M,
        signVal (decide (G.accepts (splitX (xM, xC) i) (splitY (yM, yC) i) true false))) =
        (G.xorPow m).xorCoeff xM yM := by
    rw [(isStrictXORGame_xorPow G m).xorCoeff_eq_signVal xM yM,
      decide_xorPow_accepts_true_false G m xM yM, Cslib.parity,
      Cslib.BitString.signVal_parityOn, ← Finset.prod_coe_sort M]
    refine (Fintype.prod_equiv eM _ _ fun j => ?_).symm
    simp only [splitX, splitY, subsetSplit, Equiv.coe_fn_mk, (eM j).property, ↓reduceDIte,
      Subtype.coe_eta, Equiv.symm_apply_apply]
  have hinner (xC : C → X) (yC : C → Y) :
      (∑ xM : Fin m → X, ∑ yM : Fin m → Y,
        ((G.pow m).questions (xM, yM)).toReal * (G.xorPow m).xorCoeff xM yM *
          (T xC yC).correlation xM yM) ≤ G.xorBias ^ m := by
    have hsub := quantumWinProb_sub_trivialWinProb (isStrictXORGame_xorPow G m).1 (T xC yC)
    rw [xorPow_questions] at hsub
    linarith [(G.xorPow m).quantumWinProb_le_quantumValue (T xC yC),
      (xorBias_eq (G.xorPow m)).symm.trans (xorBias_xorPow hG m)]
  have hwC_sum : (∑ xC : C → X, ∑ yC : C → Y, wC xC yC) = 1 := by
    rw [← Fintype.sum_prod_type (f := fun p : (C → X) × (C → Y) => wC p.1 p.2),
      ← Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow C (fun _ => X) (fun _ => Y))
        (fun q : C → X × Y => ∏ c : C, (G.questions (q c)).toReal) _ (fun _ => rfl),
      ← Fintype.prod_sum (fun (_ : C) (q : X × Y) => (G.questions q).toReal)]
    simp [Cslib.Probability.PMF.sum_toReal]
  calc
    _ = ∑ xC : C → X, ∑ yC : C → Y, wC xC yC *
          ∑ xM : Fin m → X, ∑ yM : Fin m → Y,
            ((G.pow m).questions (xM, yM)).toReal * (G.xorPow m).xorCoeff xM yM *
              (T xC yC).correlation xM yM := by
      rw [← Fintype.sum_equiv splitX _ _ (fun _ => rfl)]
      simp_rw [← Fintype.sum_equiv splitY _ _ (fun _ => rfl), Fintype.sum_prod_type]
      have hcorr (xM xC yM yC) :
          (∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
            signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) *
              S.prob (splitX (xM, xC)) (splitY (yM, yC)) a b) =
            (T xC yC).correlation xM yM :=
        ((Ssub xC yC).correlation_mapAnswers (Cslib.parityOn M) (Cslib.parityOn M) xM yM).symm
      simp_rw [hsgn, hcorr]
      sum_ring [splitX, splitY, questions_pow_subsetSplit G M eM, wC, m, C]
    _ ≤ ∑ xC : C → X, ∑ yC : C → Y, wC xC yC * G.xorBias ^ m :=
        Finset.sum_le_sum fun xC _ => Finset.sum_le_sum fun yC _ =>
          mul_le_mul_of_nonneg_left (hinner xC yC)
            (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
    _ = (∑ xC : C → X, ∑ yC : C → Y, wC xC yC) * G.xorBias ^ m := by
        simp_rw [← Finset.sum_mul]
    _ = G.xorBias ^ m := by rw [hwC_sum, one_mul]

/-- **CSUU Theorem 2 (perfect parallel repetition for entangled XOR games)**
([Cleve, Slofstra, Unger, Upadhyay, Theorem 2][CleveSlofstraUngerUpadhyay2008]):
for every finite strict XOR game `G` and `k : ℕ`, the entangled value of the canonical conjunctive
`k`-fold parallel repetition `G.pow k` satisfies `(G.pow k).quantumValue = G.quantumValue ^ k`. -/
theorem quantumValue_pow_of_isStrictXORGame {X Y : Type*} [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) (k : ℕ) :
    (G.pow k).quantumValue = G.quantumValue ^ k := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  refine le_antisymm ?_ (G.pow_quantumValue_le_quantumValue_pow k)
  refine (G.pow k).quantumValue_le (pow_nonneg G.quantumValue_nonneg k) fun {ι κ _ _ _ _} S => ?_
  let fS (M : Finset (Fin k)) (x : Fin k → X) (y : Fin k → Y) : ℝ :=
    (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
      ∑ a : Fin k → Bool, ∑ b : Fin k → Bool,
        signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) * S.prob x y a b
  have hsum_bias : (∑ M : Finset (Fin k), G.xorBias ^ M.card) = (1 + G.xorBias) ^ k := by
    simpa [Finset.powerset_univ, add_comm] using
      (Finset.prod_add (fun _ : Fin k => G.xorBias) (fun _ : Fin k => (1 : ℝ)) Finset.univ).symm
  calc (G.pow k).quantumWinProb S
      = (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k),
          ∑ x : Fin k → X, ∑ y : Fin k → Y, ((G.pow k).questions (x, y)).toReal * fS M x y := by
        rw [quantumWinProb_eq_sum]
        have hterm (x : Fin k → X) (y : Fin k → Y) (a b : Fin k → Bool) :
            (if (G.pow k).accepts x y a b then
              (star S.state.ofLp ⬝ᵥ
                (((S.alice x).effect a ⊗ₖ (S.bob y).effect b) *ᵥ S.state.ofLp)).re
            else 0) =
            (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k),
              (∏ i ∈ M, signVal (decide (G.accepts (x i) (y i) true false))) *
                (signVal (Cslib.parityOn M a) * signVal (Cslib.parityOn M b) * S.prob x y a b) := by
          rw [← QuantumStrategy.prob_eq]
          have hmul : (if (G.pow k).accepts x y a b then S.prob x y a b else 0) =
              (if ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i) then (1 : ℝ) else 0) *
                S.prob x y a b := by
            by_cases h : ∀ i : Fin k, G.accepts (x i) (y i) (a i) (b i) <;>
              simp [TwoProverGame.pow, h]
          rw [hmul, indicator_pow_eq_sum_subsets hG k x y a b, mul_assoc, Finset.sum_mul]
          congr 1
          exact Finset.sum_congr rfl fun M _ => by ring
        simp_rw [hterm]
        sum_ring [fS]
    _ ≤ (1 / 2 : ℝ) ^ k * ∑ M : Finset (Fin k), G.xorBias ^ M.card :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun M _ => subset_term_le_xorBias_pow hG k M S) (by positivity)
    _ = ((1 + G.xorBias) / 2) ^ k := by
        rw [hsum_bias, ← mul_pow]
        congr 1
        ring
    _ = G.quantumValue ^ k := by rw [← hG.quantumValue_eq_half_add_half_bias]

end TwoProverGame

end Cslib.PCP
