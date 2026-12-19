/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.TwoProverGame.XORGameGrothendieck
public import CslibFrontier.Foundations.Data.BitString.Sign.Parity

/-!
# Strict XOR games, entangled XOR bias, and XOR compositions

Defines strict XOR games (`IsStrictXORGame`), the entangled XOR bias (`xorBias`), binary and
`k`-fold XOR compositions (`xorProd`, `xorPow`, `xorParityPow`), and basic bias and Kronecker
weight-matrix identities
([Cleve, Slofstra, Unger, Upadhyay, §1–§2][CleveSlofstraUngerUpadhyay2008]).

## Main definitions

* `Cslib.PCP.TwoProverGame.IsStrictXORGame`: XOR game with a unique winning parity per question.
* `Cslib.PCP.TwoProverGame.xorBias`: entangled XOR bias `β*(G) = 2 · (ω*(G) - τ(G))`.
* `Cslib.PCP.TwoProverGame.xorProd`, `Cslib.PCP.TwoProverGame.xorPow`,
  `Cslib.PCP.TwoProverGame.xorParityPow`: binary and `k`-fold XOR compositions.

## Main results

* `Cslib.PCP.TwoProverGame.IsStrictXORGame.trivialWinProb_eq_half`: strict XOR games have `τ = 1/2`.
* `Cslib.PCP.TwoProverGame.questions_pow_apply`: pointwise product law for `(G.pow k).questions`.
* `Cslib.PCP.TwoProverGame.xorWeightMatrix_xorProd`: Kronecker weight-matrix multiplicativity.

## References

* [R. Cleve, W. Slofstra, F. Unger, S. Upadhyay, *Perfect parallel repetition theorem for quantum
  XOR proof systems*][CleveSlofstraUngerUpadhyay2008]
-/

public section

namespace Cslib.PCP.TwoProverGame

open Matrix Finset Real
open Cslib.BitString (signVal signVal_xor)
open scoped Kronecker

section StrictAndDefs

variable {X Y X₁ Y₁ X₂ Y₂ : Type*}

/-- A binary game is a **strict XOR game** when it is an XOR game with a unique winning parity on
every question pair `(x, y)`
([Cleve, Slofstra, Unger, Upadhyay, §2][CleveSlofstraUngerUpadhyay2008]). -/
@[expose] def IsStrictXORGame (G : TwoProverGame X Y Bool Bool) : Prop :=
  G.IsXORGame ∧ ∀ x y, G.accepts x y false false ↔ ¬ G.accepts x y true false

theorem isStrictXORGame_xorGame (μ : PMF (X × Y)) (f : X → Y → Bool) :
    (xorGame μ f).IsStrictXORGame :=
  ⟨isXORGame_xorGame μ f, fun x y => by cases h : f x y <;> simp [xorGame, h]⟩

theorem isStrictXORGame_chsh : chsh.IsStrictXORGame :=
  chsh_eq_xorGame ▸ isStrictXORGame_xorGame _ _

theorem isStrictXORGame_oddCycleGame (n : ℕ) [NeZero n] : (oddCycleGame n).IsStrictXORGame :=
  isStrictXORGame_xorGame _ _

theorem IsStrictXORGame.trivialWinProb_eq_half [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) :
    G.trivialWinProb = 1 / 2 := by
  classical
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [trivialWinProb_eq_sum hG.1]
  have h1 (x : X) (y : Y) :
      ((if G.accepts x y false false then (1 : ℝ) else 0) +
        (if G.accepts x y true false then 1 else 0)) = 1 := by
    by_cases ht : G.accepts x y true false <;> simp [hG.2 x y, ht]
  simp_rw [h1, mul_one, ← Fintype.sum_prod_type (f := fun p => (G.questions p).toReal)]
  rw [Cslib.Probability.PMF.sum_toReal, mul_one]

theorem IsStrictXORGame.xorCoeff_eq_signVal {G : TwoProverGame X Y Bool Bool}
    [∀ x y a b, Decidable (G.accepts x y a b)] (hG : G.IsStrictXORGame) (x : X) (y : Y) :
    G.xorCoeff x y = signVal (decide (G.accepts x y true false)) := by
  unfold xorCoeff
  by_cases ht : G.accepts x y true false <;> simp [hG.2 x y, ht, signVal]

/-- The **entangled XOR bias** `β*(G) := 2 · (ω*(G) - τ(G))`
([Cleve, Slofstra, Unger, Upadhyay, §2][CleveSlofstraUngerUpadhyay2008]). For a strict XOR game,
`β*(G) = 2 · ω*(G) - 1`. -/
noncomputable def xorBias (G : TwoProverGame X Y Bool Bool) : ℝ :=
  2 * (G.quantumValue - G.trivialWinProb)

theorem xorBias_eq (G : TwoProverGame X Y Bool Bool) :
    G.xorBias = 2 * (G.quantumValue - G.trivialWinProb) := by
  rw [xorBias]

theorem IsStrictXORGame.xorBias_eq [Finite X] [Finite Y] {G : TwoProverGame X Y Bool Bool}
    (hG : G.IsStrictXORGame) : G.xorBias = 2 * G.quantumValue - 1 := by
  rw [xorBias, hG.trivialWinProb_eq_half]
  ring

theorem IsStrictXORGame.quantumValue_eq_half_add_half_bias [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsStrictXORGame) :
    G.quantumValue = (1 + G.xorBias) / 2 := by
  rw [hG.xorBias_eq]
  ring

theorem xorBias_nonneg [Finite X] [Finite Y]
    {G : TwoProverGame X Y Bool Bool} (hG : G.IsXORGame) :
    0 ≤ G.xorBias := by
  unfold xorBias
  linarith [trivialWinProb_le_value hG, G.value_le_quantumValue]

theorem xorBias_chsh : chsh.xorBias = √2 / 2 := by
  rw [xorBias, quantumValue_sub_trivialWinProb_chsh, value_chsh, trivialWinProb_chsh]
  ring

section XorProd

variable (G₁ : TwoProverGame X₁ Y₁ Bool Bool) (G₂ : TwoProverGame X₂ Y₂ Bool Bool)

/-- The **XOR product** `G₁ ⊕ G₂` of two binary games: independent questions `(x₁, y₁) ~ π₁` and
`(x₂, y₂) ~ π₂`, accepted when `a ^^ b` equals the XOR of the two target bits
([Cleve, Slofstra, Unger, Upadhyay, §1][CleveSlofstraUngerUpadhyay2008]). -/
noncomputable def xorProd : TwoProverGame (X₁ × X₂) (Y₁ × Y₂) Bool Bool where
  questions := G₁.questions.bind fun p₁ =>
    G₂.questions.map fun p₂ => ((p₁.1, p₂.1), (p₁.2, p₂.2))
  accepts x y a b := open scoped Classical in
    (a ^^ b) = (decide (G₁.accepts x.1 y.1 true false) ^^ decide (G₂.accepts x.2 y.2 true false))

@[simp] theorem xorProd_questions :
    (G₁.xorProd G₂).questions =
      G₁.questions.bind fun p₁ => G₂.questions.map fun p₂ => ((p₁.1, p₂.1), (p₁.2, p₂.2)) := by
  rw [xorProd]

theorem xorProd_accepts
    [∀ x y a b, Decidable (G₁.accepts x y a b)] [∀ x y a b, Decidable (G₂.accepts x y a b)]
    (x : X₁ × X₂) (y : Y₁ × Y₂) (a b : Bool) :
    (G₁.xorProd G₂).accepts x y a b ↔
      (a ^^ b) =
        (decide (G₁.accepts x.1 y.1 true false) ^^ decide (G₂.accepts x.2 y.2 true false)) := by
  rw [xorProd]
  convert Iff.rfl

theorem isStrictXORGame_xorProd : (G₁.xorProd G₂).IsStrictXORGame := by
  classical
  refine ⟨fun x y a b => by simp [xorProd], fun x y => ?_⟩
  cases decide (G₁.accepts x.1 y.1 true false) ^^ decide (G₂.accepts x.2 y.2 true false) <;>
    simp [xorProd]

theorem xorProd_questions_toReal (x : X₁ × X₂) (y : Y₁ × Y₂) :
    ((G₁.xorProd G₂).questions (x, y)).toReal =
      (G₁.questions (x.1, y.1)).toReal * (G₂.questions (x.2, y.2)).toReal := by
  have hq : (G₁.xorProd G₂).questions =
      (G₁.questions.bind fun p₁ => G₂.questions.map (p₁, ·)).map
        (Equiv.prodProdProdComm X₁ Y₁ X₂ Y₂) := by
    simp only [xorProd, PMF.map_bind, PMF.map_comp]
    rfl
  rw [hq, Cslib.Probability.PMF.map_equiv_apply, Cslib.Probability.PMF.bind_map_prodMk_apply,
    ENNReal.toReal_mul]
  rfl

end XorProd

theorem xorWeightMatrix_xorProd
    {G₁ : TwoProverGame X₁ Y₁ Bool Bool} {G₂ : TwoProverGame X₂ Y₂ Bool Bool}
    [∀ x y a b, Decidable (G₁.accepts x y a b)] [∀ x y a b, Decidable (G₂.accepts x y a b)]
    [∀ x y a b, Decidable ((G₁.xorProd G₂).accepts x y a b)]
    (h₁ : G₁.IsStrictXORGame) (h₂ : G₂.IsStrictXORGame) :
    (G₁.xorProd G₂).xorWeightMatrix = G₁.xorWeightMatrix ⊗ₖ G₂.xorWeightMatrix := by
  ext x y
  simp only [xorWeightMatrix_apply, Matrix.kroneckerMap_apply, xorProd_questions_toReal,
    (isStrictXORGame_xorProd G₁ G₂).xorCoeff_eq_signVal, h₁.xorCoeff_eq_signVal,
    h₂.xorCoeff_eq_signVal]
  have hdec : decide ((G₁.xorProd G₂).accepts x y true false) =
      (decide (G₁.accepts x.1 y.1 true false) ^^ decide (G₂.accepts x.2 y.2 true false)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, xorProd_accepts]
    simp
  rw [hdec, signVal_xor]
  ring

section XorPow

/-- Pointwise question probability of the `k`-fold parallel repetition `G.pow k`: the product of
the coordinate question probabilities. -/
theorem questions_pow_apply {A B : Type*} [Finite X] [Finite Y]
    (G : TwoProverGame X Y A B) (k : ℕ) (u : Fin k → X) (v : Fin k → Y) :
    (G.pow k).questions (u, v) = ∏ i : Fin k, G.questions (u i, v i) := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [TwoProverGame.pow]
  exact (Cslib.Probability.PMF.map_equiv_apply _
    (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => X) (fun _ => Y)) (u, v)).trans
    (Cslib.Probability.PMF.pi_apply _ _)

variable [Finite X] [Finite Y] (G : TwoProverGame X Y Bool Bool)

/-- The **`k`-fold XOR composition** `G^{⊕k}` as a single-bit XOR game: the verifier draws `k`
independent question pairs via `(G.pow k).questions` and accepts iff `a ^^ b` equals the parity of
the `k` coordinate target bits
([Cleve, Slofstra, Unger, Upadhyay, §1][CleveSlofstraUngerUpadhyay2008]). -/
noncomputable def xorPow (k : ℕ) : TwoProverGame (Fin k → X) (Fin k → Y) Bool Bool where
  questions := (G.pow k).questions
  accepts x y a b := open scoped Classical in
    (a ^^ b) = Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false)

@[simp] theorem xorPow_questions (k : ℕ) : (G.xorPow k).questions = (G.pow k).questions := by
  rw [xorPow]

theorem xorPow_accepts [∀ x y a b, Decidable (G.accepts x y a b)] (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) (a b : Bool) :
    (G.xorPow k).accepts x y a b ↔
      (a ^^ b) = Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false) := by
  rw [xorPow]
  convert Iff.rfl

/-- The **`k`-fold XOR composition** with `k`-bit answers `(Fin k → Bool)`: Alice and Bob each
output `k` bits, and the verifier accepts iff the overall parity of all `2k` answer bits equals the
parity of the `k` coordinate target bits. -/
noncomputable def xorParityPow (k : ℕ) :
    TwoProverGame (Fin k → X) (Fin k → Y) (Fin k → Bool) (Fin k → Bool) where
  questions := (G.pow k).questions
  accepts x y a b := open scoped Classical in
    (Cslib.parity k a ^^ Cslib.parity k b) =
      Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false)

@[simp] theorem xorParityPow_questions (k : ℕ) :
    (G.xorParityPow k).questions = (G.pow k).questions := by
  rw [xorParityPow]

theorem xorParityPow_accepts [∀ x y a b, Decidable (G.accepts x y a b)] (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) (a b : Fin k → Bool) :
    (G.xorParityPow k).accepts x y a b ↔
      (Cslib.parity k a ^^ Cslib.parity k b) =
        Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false) := by
  rw [xorParityPow]
  convert Iff.rfl

theorem isStrictXORGame_xorPow (k : ℕ) : (G.xorPow k).IsStrictXORGame := by
  classical
  refine ⟨fun x y a b => by simp [xorPow], fun x y => ?_⟩
  cases Cslib.parity k fun i => decide (G.accepts (x i) (y i) true false) <;> simp [xorPow]

end XorPow

end StrictAndDefs

end Cslib.PCP.TwoProverGame
