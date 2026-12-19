/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Languages.Probabilistic.Notation
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PRHL
import Mathlib.Data.FinEnum -- shake: keep
import Mathlib.Data.LawfulXor.Equiv
import Mathlib.Tactic.Abel

/-!
# Tests and cryptographic proof demonstrations for pRHL and `rhl_*` tactics

Exercises `Cslib.Crypto.Game.PRHL` and `Cslib.Tactic.PRHL` across:

* One-Time Pad perfect secrecy (`BitVec n` XOR blinding and finite `AddCommGroup` blinding);
* ElGamal additive prime-order group blinding (including `ProbComp` `do`-notation with `$ᵗ`);
* Up-to-bad hybrid game hops discharging `Game.advantage G₁ G₂ ≤ ε` and `Pr[bad]` bounds;
* Direct unit and negative diagnostic tests for `rhl_pure`, `rhl_bind`, `rhl_rnd`, `rhl_cond`,
  `rhl_conseq`, `rhl_prob_le`, and `rhl_step`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Tactic.PRHL

open Cslib Cslib.Crypto Cslib.Crypto.Game.PRHL Cslib.Probability
open scoped ENNReal NNReal

/-! ### Cryptographic demonstration 1: One-Time Pad perfect secrecy -/

/-- One-Time Pad perfect secrecy over `BitVec n`: XOR-masking `m₁` or `m₂` with a uniform `n`-bit
key yields zero distinguishing advantage for any distinguisher `A`. -/
example (n : ℕ) (m₁ m₂ : BitVec n) (A : BitVec n → Game) :
    Game.advantage
      ((PMF.uniformOfFintype (BitVec n)).bind fun k => A (k ^^^ m₁))
      ((PMF.uniformOfFintype (BitVec n)).bind fun k => A (k ^^^ m₂)) = 0 := by
  rhl_prob_le
  rhl_rnd using (Equiv.xor (m₁ ^^^ m₂))
  rw [show (m₁ ^^^ m₂) ^^^ k ^^^ m₂ = k ^^^ m₁ by
    rw [BitVec.xor_comm (m₁ ^^^ m₂), BitVec.xor_assoc, BitVec.xor_assoc,
      BitVec.xor_self, BitVec.xor_zero, BitVec.xor_comm]]
  rhl_step

/-- One-Time Pad perfect secrecy over an arbitrary finite additive group (e.g. `ZMod 2` or
`Fin n → ZMod 2`) using `ProbComp` `do`-notation and `$ᵗ G`. -/
example {G : Type} [AddCommGroup G] [Fintype G] [Nonempty G]
    (m₁ m₂ : G) (A : G → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval (do let k ← $ᵗ G; A (k + m₁)))
      (ProbComp.eval (do let k ← $ᵗ G; A (k + m₂))) = 0 := by
  rhl_prob_le
  rhl_rnd using (Equiv.addRight (m₁ - m₂))
  rw [show k + (m₁ - m₂) + m₂ = k + m₁ by abel]
  rhl_step

/-! ### Cryptographic demonstration 2: ElGamal / additive group blinding -/

/-- Idealized ElGamal ciphertext blinding in a finite additive group `G` (for instance `ZMod q`):
given an independent ephemeral exponent `r` and uniform pad `s`, `(r, m₁ + s)` and `(r, m₂ + s)`
have zero distinguishing advantage. -/
example {G : Type} [AddCommGroup G] [Fintype G] [Nonempty G]
    (m₁ m₂ : G) (A : G × G → ProbComp Bool) :
    Game.advantage
      (ProbComp.eval (do let r ← $ᵗ G; let s ← $ᵗ G; A (r, m₁ + s)))
      (ProbComp.eval (do let r ← $ᵗ G; let s ← $ᵗ G; A (r, m₂ + s))) = 0 := by
  rhl_prob_le
  rhl_step
  rhl_rnd using (Equiv.addLeft (m₁ - m₂))
  rw [show m₂ + (m₁ - m₂ + s) = m₁ + s by abel]
  rhl_step

/-- Prime-order `ZMod q` additive blinding with an extra public-key sampling stage. -/
example (q : ℕ) [NeZero q] (m₁ m₂ : ZMod q) (A : ZMod q → ZMod q → ZMod q → Game) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod q)).bind fun sk =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (ZMod q)).bind fun pad => A sk r (m₁ + pad))
      ((PMF.uniformOfFintype (ZMod q)).bind fun sk =>
        (PMF.uniformOfFintype (ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (ZMod q)).bind fun pad => A sk r (m₂ + pad)) = 0 := by
  rhl_prob_le
  rhl_step
  rhl_step
  rhl_rnd using (Equiv.addLeft (m₁ - m₂))
  rw [show m₂ + (m₁ - m₂ + pad) = m₁ + pad by ring]
  rhl_step

/-! ### Cryptographic demonstration 3: Hybrid / up-to-bad game hops -/

/-- Up-to-bad hop over a finite uniform space: if `g₁` and `g₂` agree outside `bad : Finset α`,
the distinguishing advantage is at most `bad.card / Fintype.card α`. -/
example {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (bad : Finset α) (g₁ g₂ : α → Game) (hagree : ∀ x ∉ bad, g₁ x = g₂ x) :
    Game.advantage
      ((PMF.uniformOfFintype α).bind g₁)
      ((PMF.uniformOfFintype α).bind g₂) ≤ (bad.card : ℝ≥0) / Fintype.card α := by
  rhl_prob_le
  refine approx_mono (approxCoupled_bind_up_to_bad (· ∈ bad) (rhl_rnd_eq _) ?_) ?_
  · rintro x _ rfl hx
    rw [hagree x hx]
    rhl_step
  · rw [Probability.PMF.toOuterMeasure_uniformOfFintype,
      ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    simp [div_eq_mul_inv]

/-- Two-stage up-to-bad hop combining a shared leading draw, a bad-event branch, and a blinding
bijection in the good branch. -/
example (q : ℕ) [NeZero q] (badVal : ZMod q) (m₁ m₂ : ZMod q)
    (gBad₁ gBad₂ : ZMod q → Game) (gGood : ZMod q → Game) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
        if x = badVal then gBad₁ x
        else (PMF.uniformOfFintype (ZMod q)).bind fun k => gGood (k + m₁))
      ((PMF.uniformOfFintype (ZMod q)).bind fun x =>
        if x = badVal then gBad₂ x
        else (PMF.uniformOfFintype (ZMod q)).bind fun k => gGood (k + m₂)) ≤
      (1 : ℝ≥0) / q := by
  rhl_prob_le
  refine approx_mono (approxCoupled_bind_up_to_bad (· = badVal) (rhl_rnd_eq _) ?_) ?_
  · rintro x _ rfl hx
    rhl_cond
    · exact absurd hp hx
    · rhl_rnd using (Equiv.addRight (m₁ - m₂))
      rw [show k + (m₁ - m₂) + m₂ = k + m₁ by ring]
      rhl_step
  · rw [Probability.PMF.toOuterMeasure_uniformOfFintype,
      ENNReal.coe_div (Nat.cast_ne_zero.mpr (NeZero.ne q))]
    simp [ZMod.card, Finset.filter_eq', div_eq_mul_inv]

/-- Up-to-bad blinding hop via `coe_advantage_le_of_up_to_bad_coupled`: two distinct two-draw
experiments coupled by an additive shift whose Boolean outputs agree outside `x = badVal` have
real-valued distinguishing advantage at most `Pr[μ₁, x = badVal]`. -/
example (q : ℕ) [NeZero q] (badVal m₁ m₂ : ZMod q) (out₁ out₂ : ZMod q × ZMod q → Bool)
    (hgood : ∀ x y, x ≠ badVal → out₁ (x, y) = out₂ (x, y)) :
    let μ₁ : PMF (ZMod q × ZMod q) :=
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).map fun k => (x, k + m₁)
    let μ₂ : PMF (ZMod q × ZMod q) :=
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (ZMod q)).map fun k => (x, k + m₂)
    (Game.advantage (μ₁.map out₁) (μ₂.map out₂) : ℝ) ≤ Pr[μ₁, {p | p.1 = badVal}] := by
  intro μ₁ μ₂
  refine coe_advantage_le_of_up_to_bad_coupled out₁ out₂ (fun p => p.1 = badVal) ?_
  rhl_step
  rhl_rnd using (Equiv.addRight (m₁ - m₂))
  rhl_pure
  rw [show k + (m₁ - m₂) + m₂ = k + m₁ by ring]
  exact hgood x (k + m₁)

/-! ### Tactic coverage: `rhl_pure`, `rhl_bind`, `rhl_rnd`, `rhl_cond`, `rhl_conseq`,
`rhl_prob_le`, `rhl_step` -/

/-- `rhl_pure` closes reflexive goals and reduces non-trivial pure postconditions. -/
example (a b : ℕ) (h : a ≤ b) : Coupled (PMF.pure a) (PMF.pure b) (· ≤ ·) := by
  rhl_pure
  exact h

example (a : ℕ) : Coupled (ProbComp.eval (pure a)) (PMF.pure a) Eq := by
  rhl_pure

/-- `rhl_bind` with shared source, explicit relation `using R`, and one-sided `left` / `right`. -/
example (μ : PMF ℕ) (f g : ℕ → PMF ℕ) (h : ∀ n ∈ μ.support, Coupled (f n) (g n) (· ≤ ·)) :
    Coupled (μ.bind f) (μ.bind g) (· ≤ ·) := by
  rhl_bind with n
  exact h n n_mem

example (μ₁ μ₂ : PMF ℕ) (f₁ f₂ : ℕ → PMF ℕ) (R : ℕ → ℕ → Prop)
    (hμ : Coupled μ₁ μ₂ R)
    (hf : ∀ a b, R a b → Coupled (f₁ a) (f₂ b) (· ≤ ·)) :
    Coupled (μ₁.bind f₁) (μ₂.bind f₂) (· ≤ ·) := by
  rhl_bind using R with a b h
  · exact hμ
  · exact hf a b h

example (μ : PMF ℕ) (a : ℕ) :
    Coupled (μ.bind fun _ => PMF.pure a) (PMF.pure a) Eq := by
  rhl_bind left with _
  rhl_pure

example (μ : PMF ℕ) (a : ℕ) :
    Coupled (PMF.pure a) (μ.bind fun _ => PMF.pure a) Eq := by
  rhl_bind right with _
  rhl_pure

/-- `rhl_rnd` on bare uniform draws, on `bind` with a plain bijection function, on `ApproxCoupled`,
and on identical arbitrary distributions. -/
example (q : ℕ) [NeZero q] (c : ZMod q) :
    Coupled (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q))
      (fun a b => b = a + c) := by
  rhl_rnd using (Equiv.addRight c)

example (q : ℕ) [NeZero q] (c : ZMod q) :
    Coupled (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q))
      (fun a b => b - c = a) := by
  rhl_rnd using (fun a : ZMod q => a + c)
  · ring
  · exact (Equiv.addRight c).bijective

example (q : ℕ) [NeZero q] (c : ZMod q) (A : ZMod q → Game) :
    Game.advantage
      ((PMF.uniformOfFintype (ZMod q)).bind fun k => A (k + c))
      ((PMF.uniformOfFintype (ZMod q)).bind fun k => A k) = 0 := by
  rhl_prob_le
  rhl_rnd using (fun k : ZMod q => k + c)
  · rhl_step
  · exact (Equiv.addRight c).bijective

example (q : ℕ) [NeZero q] (c : ZMod q) (ε : ℝ≥0∞) :
    ApproxCoupled (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q))
      (fun a b => b = a + c) ε := by
  rhl_rnd using (Equiv.addRight c)

example (q : ℕ) [NeZero q] (c : ZMod q) (A : ZMod q → Game) (ε : ℝ≥0) :
    (Game.advantage
      ((PMF.uniformOfFintype (ZMod q)).bind fun k => A (k + c))
      ((PMF.uniformOfFintype (ZMod q)).bind fun k => A k) : ℝ) ≤ (ε : ℝ≥0) := by
  rhl_prob_le
  rhl_rnd using (Equiv.addRight c)
  rhl_step

example (G : Game) : (Game.advantage G G : ℝ) = 0 := by
  rhl_prob_le
  rhl_step

example (G : Game) : (Game.advantage G G : ℝ) ≤ 0 := by
  rhl_prob_le
  rhl_step

example (μ₁ μ₂ μ₃ : PMF ℕ) (ε₁ ε₂ : ℝ≥0∞)
    (h₁ : ApproxCoupled μ₁ μ₂ (· ≤ ·) ε₁) (h₂ : ApproxCoupled μ₂ μ₃ (· ≤ ·) ε₂) :
    ApproxCoupled μ₁ μ₃ (· ≤ ·) (ε₁ + ε₂) := by
  rhl_conseq using approx_trans h₁ h₂
  rintro a c ⟨b, hab, hbc⟩
  exact hab.trans hbc

example (μ : PMF ℕ) : Coupled μ μ Eq := by
  rhl_rnd

/-- `rhl_cond` with identical guards, distinct `Decidable` instances on the same proposition,
and relationally equivalent guards (including under `ProbComp.eval`). -/
example (p₁ p₂ : Prop) [Decidable p₁] [Decidable p₂] (hiff : p₁ ↔ p₂) (a b : ℕ) :
    Coupled (if p₁ then PMF.pure a else PMF.pure b)
      (if p₂ then PMF.pure (a + 1) else PMF.pure (b + 1)) (fun x y => y = x + 1) := by
  rhl_cond
  · exact hiff
  · rhl_pure
  · rhl_pure

example (p : Prop) (d₁ d₂ : Decidable p) (a b : ℕ) :
    Coupled (@ite _ p d₁ (PMF.pure a) (PMF.pure b))
      (@ite _ p d₂ (PMF.pure a) (PMF.pure b)) Eq := by
  rhl_cond
  · rhl_pure
  · rhl_pure

example (p : Prop) (d₁ d₂ : Decidable p) (a b : ℕ) :
    Coupled (ProbComp.eval (@ite _ p d₁ (pure a) (pure b)))
      (ProbComp.eval (@ite _ p d₂ (pure a) (pure b))) Eq := by
  rhl_cond
  · rhl_pure
  · rhl_pure

example (b : Bool) (x : ℕ) :
    Coupled (ProbComp.eval (if b then pure x else pure (x + 1)))
      (ProbComp.eval (if b then pure x else pure (x + 1))) Eq := by
  rhl_cond
  · rhl_pure
  · rhl_pure

/-- `rhl_conseq` with an explicit stronger relation and `rhl_conseq using h`. -/
example (μ : PMF ℕ) : Coupled μ μ (fun x y => x ≤ y) := by
  rhl_conseq Eq
  · rhl_rnd
  · rintro a _ rfl
    exact le_rfl

example (μ₁ μ₂ : PMF ℕ) (h : Coupled μ₁ μ₂ Eq) :
    ApproxCoupled μ₁ μ₂ (fun x y => x ≤ y) 1 := by
  rhl_conseq using h
  rintro a _ rfl
  exact le_rfl

/-- `rhl_prob_le` across event measures (`ℝ≥0∞` and `Pr[·]`), `Game.succProbability`, `Pr[G]`,
`CloseTo`, and `PMF` equality. -/
example (μ : PMF ℕ) :
    μ.toOuterMeasure {n | n = 0} ≤ μ.toOuterMeasure {n | n ≤ 1} := by
  rhl_prob_le
  rhl_step
  intro h
  omega

example (μ : PMF ℕ) :
    Pr[μ, {n | n = 0}] ≤ Pr[μ, {n | n ≤ 1}] := by
  rhl_prob_le
  rhl_step
  intro h
  omega

example (q : ℕ) [NeZero q] (c : ZMod q) :
    Pr[PMF.uniformOfFintype (ZMod q), {x | x + c = 0}] =
      Pr[PMF.uniformOfFintype (ZMod q), {y | y = 0}] := by
  rhl_prob_le
  rhl_rnd using (Equiv.addRight c)

example (μ : PMF ℕ) (S : Set ℕ) :
    Pr[μ, S] = Pr[μ, S] := by
  rhl_prob_le
  rhl_step

example (G₁ G₂ : Game) (h : Coupled G₁ G₂ (fun a b => a = true → b = true)) :
    Pr[G₁] ≤ Pr[G₂] := by
  rhl_prob_le using h
  exact fun _ _ hr => hr

example (q : ℕ) [NeZero q] (c : ZMod q) (A : ZMod q → Game) :
    Pr[(PMF.uniformOfFintype (ZMod q)).bind fun k => A (k + c)] =
      Pr[(PMF.uniformOfFintype (ZMod q)).bind fun k => A k] := by
  rhl_prob_le
  rhl_rnd using (Equiv.addRight c)
  rhl_step

example (G : Game) : Game.succProbability G ≤ Game.succProbability G := by
  rhl_prob_le
  rhl_step
  exact id

example (μ₁ μ₂ : PMF ℕ) (ε : ℝ≥0∞)
    (h : ApproxCoupled μ₁ μ₂ (fun a b => a ≤ b) ε) :
    μ₁.toOuterMeasure {n | 5 ≤ n} ≤ μ₂.toOuterMeasure {n | 3 ≤ n} + ε := by
  rhl_prob_le using (fun a b => a ≤ b)
  · exact h
  · intro a b hab h5
    omega

example (μ₁ μ₂ : PMF ℕ) (μB : PMF Bool)
    (h : ApproxCoupled μ₁ μ₂ (fun a b => a ≤ b) (μB.toOuterMeasure {true})) :
    Pr[μ₁, {n | 5 ≤ n}] ≤ Pr[μ₂, {n | 3 ≤ n}] + Pr[μB, {true}] := by
  rhl_prob_le using h
  intro a b hab h5
  omega

example (μ : PMF ℕ) (ε : ℝ≥0∞) : CloseTo μ μ ε := by
  rhl_prob_le
  rhl_step

example (q : ℕ) [NeZero q] (c : ZMod q) :
    (PMF.uniformOfFintype (ZMod q)).map (· + c) = PMF.uniformOfFintype (ZMod q) := by
  rhl_prob_le
  rhl_rnd using (Equiv.addRight c)
  rhl_pure

/-- Approximate sequential composition (`rhl_bind` on `ApproxCoupled` with both additive and
non-sum tolerances). -/
example (μ₁ μ₂ : PMF ℕ) (f₁ f₂ : ℕ → PMF ℕ) (ε₁ ε₂ : ℝ≥0∞)
    (h₁ : ApproxCoupled μ₁ μ₂ Eq ε₁)
    (h₂ : ∀ a, ApproxCoupled (f₁ a) (f₂ a) Eq ε₂) :
    CloseTo (μ₁.bind f₁) (μ₂.bind f₂) (ε₁ + ε₂) := by
  rhl_prob_le
  rhl_bind using Eq
  · exact h₁
  · subst hR
    exact h₂ a₁

example (μ₁ μ₂ : PMF ℕ) (f₁ f₂ : ℕ → PMF ℕ) (ε ε₁ ε₂ : ℝ≥0∞)
    (hsum : ε₁ + ε₂ ≤ ε)
    (h₁ : ApproxCoupled μ₁ μ₂ Eq ε₁)
    (h₂ : ∀ a, ApproxCoupled (f₁ a) (f₂ a) Eq ε₂) :
    ApproxCoupled (μ₁.bind f₁) (μ₂.bind f₂) Eq ε := by
  rhl_bind using Eq
  · exact h₁
  · subst hR
    exact h₂ a₁
  · exact hsum

/- Universe-polymorphic coupling across distinct type universes. -/
section UniversePoly
universe u v w

example {α : Type u} {β : Type v} (μ : PMF α) (f : α → β) :
    Coupled μ (μ.map f) (fun a b => b = f a) := by
  rhl_step
  rhl_pure

example {β₁ : Type u} {α₂ : Type v} {β₂ : Type w} (b₁ : β₁) (μ₂ : PMF α₂) (f₂ : α₂ → β₂)
    (R : β₁ → β₂ → Prop) (h : ∀ a₂ ∈ μ₂.support, R b₁ (f₂ a₂)) :
    Coupled (PMF.pure b₁) (μ₂.bind fun a₂ => PMF.pure (f₂ a₂)) R := by
  rhl_bind right with a₂
  rhl_pure
  exact h a₂ a₂_mem

example {β₁ : Type u} {α₂ : Type v} {β₂ : Type w} (b₁ : β₁) (μ₂ : PMF α₂) (f₂ : α₂ → β₂)
    (R : β₁ → β₂ → Prop) (h : ∀ a₂ ∈ μ₂.support, R b₁ (f₂ a₂)) :
    Coupled (PMF.pure b₁) (μ₂.bind fun a₂ => PMF.pure (f₂ a₂)) R := by
  rhl_step
  rhl_pure
  exact h a₂ a₂_mem

example {β₁ : Type u} {α₂ : Type v} {β₂ : Type w} (b₁ : β₁) (μ₂ : PMF α₂) (f₂ : α₂ → β₂)
    (R : β₁ → β₂ → Prop) (ε : ℝ≥0∞) (h : ∀ a₂ ∈ μ₂.support, R b₁ (f₂ a₂)) :
    ApproxCoupled (PMF.pure b₁) (μ₂.bind fun a₂ => PMF.pure (f₂ a₂)) R ε := by
  rhl_bind right with a₂
  rhl_pure
  exact h a₂ a₂_mem

example {α₁ : Type u} {β₁ : Type v} {β₂ : Type w} (μ₁ : PMF α₁) (f₁ : α₁ → β₁) (b₂ : β₂)
    (R : β₁ → β₂ → Prop) (h : ∀ a₁ ∈ μ₁.support, R (f₁ a₁) b₂) :
    Coupled (μ₁.bind fun a₁ => PMF.pure (f₁ a₁)) (PMF.pure b₂) R := by
  rhl_bind left with a₁
  rhl_pure
  exact h a₁ a₁_mem

end UniversePoly

/-! ### Negative diagnostic tests -/

/--
error: rhl_pure: expected both sides to be `PMF.pure`
Left:
  μ
Right:
  PMF.pure 0
-/
#guard_msgs in
example (μ : PMF ℕ) : Coupled μ (PMF.pure 0) Eq := by
  rhl_pure

/--
error: rhl_cond: expected `if ... then ... else ...` on both sides
Left:
  PMF.pure 0
Right:
  PMF.pure 0
-/
#guard_msgs in
example : Coupled (PMF.pure 0) (PMF.pure 0) Eq := by
  rhl_cond

/--
error: rhl_prob_le: unsupported goal shape; expected a `PMF.toOuterMeasure`, `Game.succProbability`, `Pr[·]`, `Game.advantage`, `CloseTo`, or `PMF` equality goal
  1 ≤ 2
-/
#guard_msgs in
example : (1 : ℕ) ≤ 2 := by
  rhl_prob_le

/--
error: rhl_conseq using: coupling hypothesis
  Coupled μ₁ μ₂ Eq
does not match target distributions
Left:
  μ₃
Right:
  μ₂
-/
#guard_msgs in
example (μ₁ μ₂ μ₃ : PMF ℕ) (h : Coupled μ₁ μ₂ Eq) : Coupled μ₃ μ₂ (· ≤ ·) := by
  rhl_conseq using h

/--
error: rhl_prob_le using: coupling hypothesis
  Coupled μ₁ μ₂ Eq
does not match target distributions
Left:
  μ₃
Right:
  μ₂
-/
#guard_msgs in
example (μ₁ μ₂ μ₃ : PMF ℕ) (h : Coupled μ₁ μ₂ Eq) :
    μ₃.toOuterMeasure {n | n = 0} ≤ μ₂.toOuterMeasure {n | n ≤ 1} := by
  rhl_prob_le using h

/--
error: rhl_rnd: equivalence has type
  Bool ≃ Bool
expected
  ZMod q ≃ ZMod q
-/
#guard_msgs in
example (q : ℕ) [NeZero q] :
    Coupled (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q)) Eq := by
  rhl_rnd using (Equiv.refl Bool)

/--
error: rhl_rnd: function has type
  Bool → Bool
expected
  ZMod q → ZMod q
-/
#guard_msgs in
example (q : ℕ) [NeZero q] :
    Coupled (PMF.uniformOfFintype (ZMod q)) (PMF.uniformOfFintype (ZMod q)) Eq := by
  rhl_rnd using (fun b : Bool => !b)

/--
error: rhl_prob_le: `using` is not supported on `CloseTo` goals; omit `using` or follow `rhl_prob_le` with `rhl_conseq using ...`
-/
#guard_msgs in
example (μ : PMF ℕ) (ε : ℝ≥0∞) : CloseTo μ μ ε := by
  rhl_prob_le using Eq

/--
error: rhl_prob_le: `using` is not supported on `Game.advantage` goals; omit `using` or follow `rhl_prob_le` with `rhl_conseq using ...`
-/
#guard_msgs in
example (G : Game) : Game.advantage G G = 0 := by
  rhl_prob_le using Eq

/--
error: rhl_prob_le: `using` is not supported on `PMF` equality goals; omit `using` or follow `rhl_prob_le` with `rhl_conseq using ...`
-/
#guard_msgs in
example (μ : PMF ℕ) : μ = μ := by
  rhl_prob_le using Eq

/--
error: rhl_prob_le: `using` is not supported on `Game.advantage` goals; omit `using` or follow `rhl_prob_le` with `rhl_conseq using ...`
-/
#guard_msgs in
example (G : Game) (ε : ℝ≥0) : Game.advantage G G ≤ ε := by
  rhl_prob_le using Eq

/--
error: rhl_prob_le: `using` is not supported on `Game.advantage` goals; omit `using` or follow `rhl_prob_le` with `rhl_conseq using ...`
-/
#guard_msgs in
example (G : Game) (ε : ℝ≥0) : (Game.advantage G G : ℝ) ≤ (ε : ℝ≥0) := by
  rhl_prob_le using Eq

/--
error: rhl_bind: `using` cannot be combined with `left` or `right`
-/
#guard_msgs in
example (μ : PMF ℕ) (a : ℕ) : Coupled (μ.bind fun _ => PMF.pure a) (PMF.pure a) Eq := by
  rhl_bind left using Eq

end CslibFrontierTests.Tactic.PRHL
