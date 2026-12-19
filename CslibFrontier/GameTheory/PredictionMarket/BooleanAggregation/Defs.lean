/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.MixedStrategy

/-!
# Boolean prediction market definitions and carry-chain inputs

Core definitions and basic monotonicity properties for the synchronous Shapley–Shubik Boolean
prediction market model, weighted threshold functions, and the nested carry-chain function `Cₙ`
with witness inputs from [PennockSami2007, §26.5, pp. 665–669].

## Model and conventions

* **Positive-mass initial support (`priorSupport P`):** Initializing `S⁰ = priorSupport P` keeps
  every agent's conditioning event `agentKnowledge Sʳ i y` positive-mass for `y ∈ Sʳ`, avoiding
  `0 / 0 = 0` artifacts on null states (and matching `Finset.univ` on full-support priors).
* **Round indexing (`commonKnowledge f P x r`):** Following [PennockSami2007, §26.5.4, p. 668],
  `Sʳ` is the common-knowledge set *after `r` rounds* (`S⁰ = priorSupport P`), so
  `roundPrice f P S⁰ x` is the first-round price `p¹`.
* **Equilibrium in `n` rounds:** Strict refinements `Sʳ⁺¹ ⊂ Sʳ` strictly decrease affine dimension
  in `ℝⁿ`, so `Sⁿ⁺¹ = Sⁿ` for every `f` and positive-mass `x`, justifying
  `eqSet f P x := commonKnowledge f P x n` and `eqPrice f P x := roundPrice f P (eqSet f P x) x`.

## Main definitions

* `Cslib.GameTheory.PredictionMarket.priorSupport`,
  `Cslib.GameTheory.PredictionMarket.agentKnowledge`,
  `Cslib.GameTheory.PredictionMarket.condExpect`, `Cslib.GameTheory.PredictionMarket.agentBid`,
  `Cslib.GameTheory.PredictionMarket.roundPrice`,
  `Cslib.GameTheory.PredictionMarket.commonKnowledge`,
  `Cslib.GameTheory.PredictionMarket.eqSet`, `Cslib.GameTheory.PredictionMarket.eqPrice`:
  Shapley–Shubik Boolean prediction market primitives [PennockSami2007, §26.5.2–26.5.4].
* `Cslib.GameTheory.PredictionMarket.IsWeightedThreshold`: weighted threshold functions
  [PennockSami2007, Definition 26.11, p. 669].
* `Cslib.GameTheory.PredictionMarket.carryChain`,
  `Cslib.GameTheory.PredictionMarket.carryInputFalse`,
  `Cslib.GameTheory.PredictionMarket.carryInputTrue`: nested carry-chain threshold function `Cₙ`
  and worst-case inputs [PennockSami2007, Theorem 26.15, p. 669].

## References

* [D. M. Pennock, R. Sami, *Computational Aspects of Prediction Markets*, Chapter 26 of
  *Algorithmic Game Theory*, §26.5, pp. 665–669][PennockSami2007]
-/

public section

open Finset

namespace Cslib.GameTheory.PredictionMarket

variable {n : ℕ}

/-- The set of positive-probability states `{y | 0 < P y}` under prior `P`. -/
noncomputable def priorSupport (P : (Fin n → Bool) → ℝ) : Finset (Fin n → Bool) :=
  letI := Classical.decPred fun y : Fin n → Bool => 0 < P y
  Finset.univ.filter fun y => 0 < P y

@[simp]
theorem mem_priorSupport {P : (Fin n → Bool) → ℝ} {y : Fin n → Bool} :
    y ∈ priorSupport P ↔ 0 < P y := by
  classical
  simp [priorSupport]

/-- Agent `i`'s knowledge set `{z ∈ S | z i = y i}` at state `y` given common knowledge `S`
[PennockSami2007, §26.5.4, p. 668]. -/
@[expose] def agentKnowledge (S : Finset (Fin n → Bool)) (i : Fin n) (y : Fin n → Bool) :
    Finset (Fin n → Bool) :=
  S.filter fun z => z i = y i

@[simp]
theorem mem_agentKnowledge {S : Finset (Fin n → Bool)} {i : Fin n} {y z : Fin n → Bool} :
    z ∈ agentKnowledge S i y ↔ z ∈ S ∧ z i = y i := by
  simp [agentKnowledge]

/-- Conditional expectation `P(f(z) = 1 | z ∈ A)` of the Boolean security `f` over `A`. -/
noncomputable def condExpect (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
    (A : Finset (Fin n → Bool)) : ℝ :=
  (∑ z ∈ A, if f z then P z else 0) / ∑ z ∈ A, P z

@[simp]
theorem condExpect_apply (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
    (A : Finset (Fin n → Bool)) :
    condExpect f P A = (∑ z ∈ A, if f z then P z else 0) / ∑ z ∈ A, P z := by
  rfl

/-- Myopic truthful bid of agent `i` at state `y` given common knowledge `S`:
`b_i(y) = P(f(z) = 1 | z ∈ S_i(y))` [PennockSami2007, §26.5.3–26.5.4, pp. 667–668]. -/
noncomputable def agentBid (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n → Bool)) (i : Fin n) (y : Fin n → Bool) : ℝ :=
  condExpect f P (agentKnowledge S i y)

@[simp]
theorem agentBid_apply (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n → Bool)) (i : Fin n) (y : Fin n → Bool) :
    agentBid f P S i y = condExpect f P (agentKnowledge S i y) := by
  rfl

/-- Unit-quantity (`q_i = 1`) Shapley–Shubik market clearing price
`p(y) = (∑ i, agentBid f P S i y) / n` [PennockSami2007, §26.5.2, p. 666]. -/
noncomputable def roundPrice (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n → Bool)) (y : Fin n → Bool) : ℝ :=
  (∑ i : Fin n, agentBid f P S i y) / n

@[simp]
theorem roundPrice_apply (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
    (S : Finset (Fin n → Bool)) (y : Fin n → Bool) :
    roundPrice f P S y = (∑ i : Fin n, agentBid f P S i y) / n := by
  rfl

/-- Common-knowledge possibility set `Sʳ` after `r` rounds of trading when the true state is `x`,
initialized at `S⁰ = priorSupport P` [PennockSami2007, §26.5.4, p. 668]. -/
noncomputable def commonKnowledge (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℕ → Finset (Fin n → Bool)
  | 0 => priorSupport P
  | r + 1 =>
    letI := Classical.decPred fun y : Fin n → Bool =>
      roundPrice f P (commonKnowledge f P x r) y = roundPrice f P (commonKnowledge f P x r) x
    (commonKnowledge f P x r).filter fun y =>
      roundPrice f P (commonKnowledge f P x r) y = roundPrice f P (commonKnowledge f P x r) x

@[simp]
theorem commonKnowledge_zero (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : commonKnowledge f P x 0 = priorSupport P := by
  rfl

theorem mem_commonKnowledge_succ {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {x y : Fin n → Bool} {r : ℕ} :
    y ∈ commonKnowledge f P x (r + 1) ↔
      y ∈ commonKnowledge f P x r ∧
        roundPrice f P (commonKnowledge f P x r) y =
          roundPrice f P (commonKnowledge f P x r) x := by
  classical
  simp only [commonKnowledge, mem_filter]

theorem commonKnowledge_succ_subset (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) (r : ℕ) :
    commonKnowledge f P x (r + 1) ⊆ commonKnowledge f P x r :=
  fun _ hy => (mem_commonKnowledge_succ.mp hy).1

theorem commonKnowledge_antitone (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : Antitone (commonKnowledge f P x) :=
  antitone_nat_of_succ_le (commonKnowledge_succ_subset f P x)

theorem commonKnowledge_subset_priorSupport (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) (r : ℕ) :
    commonKnowledge f P x r ⊆ priorSupport P :=
  commonKnowledge_antitone f P x (Nat.zero_le r)

theorem mem_commonKnowledge_self {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {x : Fin n → Bool} (hx : 0 < P x) : ∀ r, x ∈ commonKnowledge f P x r
  | 0 => mem_priorSupport.mpr hx
  | r + 1 => mem_commonKnowledge_succ.mpr ⟨mem_commonKnowledge_self hx r, rfl⟩

/-- Once `Sʳ⁺¹ = Sʳ`, common knowledge remains constant for all later rounds `k ≥ r`. -/
theorem commonKnowledge_eq_of_eq_succ {f : (Fin n → Bool) → Bool} {P : (Fin n → Bool) → ℝ}
    {x : Fin n → Bool} {r : ℕ}
    (hstab : commonKnowledge f P x (r + 1) = commonKnowledge f P x r) :
    ∀ k, r ≤ k → commonKnowledge f P x k = commonKnowledge f P x r := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => rfl
  | succ d ih =>
    have hprev := ih (Nat.le_add_right r d)
    have hstep : commonKnowledge f P x (r + d + 1) = commonKnowledge f P x (r + 1) := by
      ext y
      simp only [mem_commonKnowledge_succ, hprev]
    rw [show r + (d + 1) = r + d + 1 by omega, hstep, hstab]

/-- The equilibrium common-knowledge set `S^∞ = commonKnowledge f P x n`. -/
@[expose] noncomputable def eqSet (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : Finset (Fin n → Bool) :=
  commonKnowledge f P x n

/-- The equilibrium clearing price `p^∞ = roundPrice f P (eqSet f P x) x`
[PennockSami2007, §26.5.4, p. 668]. -/
@[expose] noncomputable def eqPrice (f : (Fin n → Bool) → Bool) (P : (Fin n → Bool) → ℝ)
    (x : Fin n → Bool) : ℝ :=
  roundPrice f P (eqSet f P x) x

/-- A Boolean function `f : (Fin n → Bool) → Bool` is a **weighted threshold function** iff there
exist real constants `w₀, w₁, …, wₙ` such that `f x = true ↔ 1 ≤ w₀ + ∑ i, w i * x_i`
[PennockSami2007, Definition 26.11, p. 669]. -/
def IsWeightedThreshold (f : (Fin n → Bool) → Bool) : Prop :=
  ∃ (w₀ : ℝ) (w : Fin n → ℝ), ∀ x : Fin n → Bool,
    f x = true ↔ 1 ≤ w₀ + ∑ i : Fin n, w i * (if x i then 1 else 0)

theorem isWeightedThreshold_iff {f : (Fin n → Bool) → Bool} :
    IsWeightedThreshold f ↔
      ∃ (w₀ : ℝ) (w : Fin n → ℝ), ∀ x : Fin n → Bool,
        f x = true ↔ 1 ≤ w₀ + ∑ i : Fin n, w i * (if x i then 1 else 0) := by
  rfl

/-- The nested carry-chain Boolean function `Cₙ : (Fin (2 * n) → Bool) → Bool`
[PennockSami2007, Theorem 26.15, p. 669]:
`C₀ = false`, `C_{n+1}(a, b, y) = (a ∧ b) ∨ ((a ∨ b) ∧ Cₙ(y))`. -/
@[expose] def carryChain : ∀ (n : ℕ), (Fin (2 * n) → Bool) → Bool
  | 0, _ => false
  | n + 1, x =>
    let a := x ⟨0, by omega⟩
    let b := x ⟨1, by omega⟩
    (a && b) || ((a || b) && carryChain n fun i => x ⟨i.val + 2, by omega⟩)

/-- Alternating `2n`-bit input `(true, false, …, true, false)` on which `carryChain n = false`. -/
@[expose] def carryInputFalse (n : ℕ) : Fin (2 * n) → Bool :=
  fun i => decide (i.val % 2 = 0)

/-- Worst-case `2n`-bit input `(true, false, …, true, true)` on which `carryChain n = true`. -/
@[expose] def carryInputTrue (n : ℕ) : Fin (2 * n) → Bool :=
  fun i => decide (i.val % 2 = 0 ∨ i.val + 1 = 2 * n)

end Cslib.GameTheory.PredictionMarket
