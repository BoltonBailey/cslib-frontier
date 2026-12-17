/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Poly
public import CslibFrontier.Computability.Circuit.Boolean.PPoly
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldArithmetic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Basic

import CslibFrontier.Computability.Circuit.Boolean.Formula.Restriction
import CslibFrontier.Computability.Circuit.Boolean.Khrapchenko
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Boolean.Synthesis
import CslibFrontier.Computability.Circuit.Complexity
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Computability.Languages.Slice
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.BinaryField
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Analysis.SpecificLimits.PolyLtPow
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryField
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldTable
import CslibFrontier.Foundations.FieldTheory.Finite.BinaryPolynomial
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Thresholds for Explicit Obstructions

Inspired by Ketan Mulmuley's notion of explicit obstructions in Geometric Complexity Theory,
Chen, Jin, and Williams [ChenJinWilliams2020] define an *explicit obstruction* against a class of
size-bounded formulas or circuits as a deterministic polynomial-time algorithm `A` that, on input
`1 ^ n` (`Turing.MultiTapeTM.encUnary`), outputs a list of input–output pairs
`[(x₁, b₁), …, (xₘ, bₘ)]` with pairwise distinct `xᵢ ∈ {0, 1} ^ n` such that every formula or
circuit within the size bound disagrees with the table on at least one entry.

This module formalizes the sharp-threshold equivalences of [ChenJinWilliams2020] for both De Morgan
formulas and general Boolean circuits (in both infinitely-often and almost-everywhere forms),
together with unconditional polynomial-time explicit obstructions below the thresholds:

1. **De Morgan formula sharp threshold at `n ^ (2 + ε)`**
   (`exists_explicitFormulaObstructionIO_superquad_iff_forall_poly`,
   `forall_poly_explicitFormulaObstructionIO_iff_E_hard`, and their almost-everywhere counterparts
   `exists_explicitFormulaObstructionAE_superquad_iff_forall_poly`,
   `forall_poly_explicitFormulaObstructionAE_iff_E_hard`):
   there exists `ε > 0` and an explicit obstruction against De Morgan formulas of leaf size
   `⌊n ^ (2 + ε)⌋₊` if and only if there is an explicit obstruction against `n ^ k`-size De Morgan
   formulas for every `k : ℕ`, if and only if `E ⊄ Formula[2 ^ o(n)]` (respectively
   `E ⊄ i.o.-Formula[2 ^ o(n)]`).
2. **Boolean circuit sharp threshold at `n ^ (1 + ε)`**
   (`exists_explicitCircuitObstructionIO_superlin_iff_forall_poly`,
   `forall_poly_explicitCircuitObstructionIO_iff_E_hard`, and their almost-everywhere counterparts
   `exists_explicitCircuitObstructionAE_superlin_iff_forall_poly`,
   `forall_poly_explicitCircuitObstructionAE_iff_E_hard`):
   the analogous three-way equivalences for De Morgan circuits (`Cslib.Circuits.Boolean.SIZE`) with
   threshold `n ^ (1 + ε)` and `E ⊄ SIZE[2 ^ o(n)]` (respectively `E ⊄ i.o.-SIZE[2 ^ o(n)]`).
3. **Algebraic `𝔽₂`-linear hashing over `Cslib.BinaryField`** (`polyHashMod`,
   `exists_injective_polyHashMod`): polynomial evaluation `x ↦ ∑ j, x_j α ^ j` in
   `𝔽₂[X] / (leastIrreducible k)` separates any set `S ⊆ {0, 1} ^ n` once `n * |S| ^ 2 < 2 ^ k`,
   while each output bit is an `𝔽₂`-linear parity computable by a De Morgan formula of leaf size
   `≤ 4 * n ^ 2` and all `k` output bits jointly by a Boolean circuit of size `≤ k * (4 * n + 1)`.
4. **Unconditional sub-threshold explicit obstructions:**
   * For every constant `c : ℕ`, `hammingLayerObstruction c` gives a polynomial-time explicit
     obstruction against `c * n`-leaf De Morgan formulas via Khrapchenko's bound
     (`isFormulaObstruction_hammingLayerObstruction`,
     `exists_explicitFormulaObstructionAE_linear`) [Khrapchenko1971b].
   * `orSensitivityObstruction` gives a polynomial-time explicit obstruction against `(n - 2)`-gate
     Boolean circuits via essential-input counting
     (`exists_explicitCircuitObstructionAE_sublinear`).

The tighter unconditional `n ^ (2 - ε)` De Morgan formula explicit obstruction of
[ChenJinWilliams2020], which relies on derandomized subquadratic formula shrinkage, is outside
the scope of this module.

## Main definitions

* `Cslib.Complexity.encObstruction`: canonical encoding of obstruction tables.
* `Cslib.Complexity.IsValidObstructionTable`, `Cslib.Complexity.AgreesWithTable`: partial-function
  validity and agreement predicates.
* `Cslib.Complexity.IsFormulaObstruction`, `Cslib.Complexity.IsCircuitObstruction`: refutation of
  all formulas / circuits within a size bound.
* `Cslib.Complexity.HasExplicitFormulaObstructionIO`,
  `Cslib.Complexity.HasExplicitFormulaObstructionAE`,
  `Cslib.Complexity.HasExplicitCircuitObstructionIO`,
  `Cslib.Complexity.HasExplicitCircuitObstructionAE`: polynomial-time explicit obstructions.
* `Cslib.Complexity.polyHashMod`: executable `𝔽₂`-linear polynomial hash over `𝔽₂[X] / (g)`.
* `Cslib.Complexity.hammingLayerObstruction` (`mem_hammingLayerObstruction`),
  `Cslib.Complexity.orSensitivityObstruction`: unconditional polynomial-time explicit obstruction
  generators.

## References

* [L. Chen, C. Jin, R. R. Williams, *Sharp Threshold Results for Computational
  Complexity*][ChenJinWilliams2020]
* [V. M. Khrapchenko, *A method of determining lower bounds for the complexity of
  Π-schemes*][Khrapchenko1971b]
-/

public section

namespace Cslib.Complexity

open BitString Circuits Circuits.Boolean Filter Polynomial Turing Turing.MultiTapeTM

/-! ### Core definitions -/

/-- Canonical bit encoding of an obstruction table `List (List Bool × Bool)`: a concatenation of
framed (`delimit`) entries, each encoded as a framed raw input bitstring (`encBits`) followed by
its 1-bit output (`encBool`). -/
abbrev encObstruction : List (List Bool × Bool) ↪ List Bool :=
  encList (encProd encBits encBool)

/-- A table `T : List (List Bool × Bool)` is a valid partial-function table on `n`-bit inputs when
every entry has input width `n` and all listed inputs are pairwise distinct. -/
@[expose] def IsValidObstructionTable (n : ℕ) (T : List (List Bool × Bool)) : Prop :=
  (∀ p ∈ T, p.1.length = n) ∧ (T.map Prod.fst).Nodup

/-- Every valid obstruction table is consistent as a partial function. -/
theorem IsValidObstructionTable.consistent {n : ℕ} {T : List (List Bool × Bool)}
    (hT : IsValidObstructionTable n T) {x : List Bool} {b₁ b₂ : Bool}
    (h₁ : (x, b₁) ∈ T) (h₂ : (x, b₂) ∈ T) : b₁ = b₂ := by
  induction T with
  | nil => cases h₁
  | cons hd tl ih =>
    have hnodup := hT.2
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    simp only [List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁ <;> rcases h₂ with h₂ | h₂
    · exact congrArg Prod.snd h₂.symm
    · exact absurd ⟨(x, b₂), h₂, rfl⟩ hnodup.1
    · rcases h₂ with rfl
      exact absurd ⟨(x, b₁), h₁, rfl⟩ hnodup.1
    · exact ih ⟨fun p hp => hT.1 p (List.mem_cons_of_mem _ hp), hnodup.2⟩ h₁ h₂

/-- A Boolean function `f : BooleanFunction n` agrees with a table `T` if `f x = b` for every entry
`(List.ofFn x, b) ∈ T`. -/
@[expose] def AgreesWithTable {n : ℕ} (f : BooleanFunction n)
    (T : List (List Bool × Bool)) : Prop :=
  ∀ (x : BitString n) (b : Bool), (List.ofFn x, b) ∈ T → f x = b

/-- `T` is a De Morgan formula obstruction at input width `n` and leaf-size bound `S` when `T` is
a valid partial-function table and no `n`-bit Boolean function of formula leaf size `≤ S` agrees
with `T`. -/
@[expose] def IsFormulaObstruction (n S : ℕ) (T : List (List Bool × Bool)) : Prop :=
  IsValidObstructionTable n T ∧ ∀ f : BooleanFunction n, formulaSize f ≤ S → ¬ AgreesWithTable f T

/-- `T` is a Boolean circuit obstruction at input width `n` and gate-count bound `S` when `T` is a
valid partial-function table and no `n`-bit Boolean function of circuit complexity `≤ S` agrees
with `T`. -/
@[expose] def IsCircuitObstruction (n S : ℕ) (T : List (List Bool × Bool)) : Prop :=
  IsValidObstructionTable n T ∧
    ∀ f : BooleanFunction n, complexity interpretation (single f) ≤ S → ¬ AgreesWithTable f T

/-- Monotonicity of `IsFormulaObstruction` in the size bound. -/
theorem IsFormulaObstruction.mono {n S₁ S₂ : ℕ} {T : List (List Bool × Bool)}
    (h : IsFormulaObstruction n S₂ T) (hS : S₁ ≤ S₂) : IsFormulaObstruction n S₁ T :=
  ⟨h.1, fun f hf => h.2 f (hf.trans hS)⟩

/-- Monotonicity of `IsCircuitObstruction` in the size bound. -/
theorem IsCircuitObstruction.mono {n S₁ S₂ : ℕ} {T : List (List Bool × Bool)}
    (h : IsCircuitObstruction n S₂ T) (hS : S₁ ≤ S₂) : IsCircuitObstruction n S₁ T :=
  ⟨h.1, fun f hf => h.2 f (hf.trans hS)⟩

/-- An infinitely-often polynomial-time explicit obstruction against De Morgan formulas of leaf size
`S n` [ChenJinWilliams2020]. -/
@[expose] def HasExplicitFormulaObstructionIO (S : ℕ → ℕ) : Prop :=
  ∃ A : ℕ → List (List Bool × Bool),
    ComputableInPolyTime A encUnary encObstruction ∧
    ∃ᶠ n in atTop, IsFormulaObstruction n (S n) (A n)

/-- An almost-everywhere polynomial-time explicit obstruction against De Morgan formulas of leaf
size `S n` [ChenJinWilliams2020]. -/
@[expose] def HasExplicitFormulaObstructionAE (S : ℕ → ℕ) : Prop :=
  ∃ A : ℕ → List (List Bool × Bool),
    ComputableInPolyTime A encUnary encObstruction ∧
    ∀ᶠ n in atTop, IsFormulaObstruction n (S n) (A n)

/-- An infinitely-often polynomial-time explicit obstruction against Boolean circuits of gate count
`S n` [ChenJinWilliams2020]. -/
@[expose] def HasExplicitCircuitObstructionIO (S : ℕ → ℕ) : Prop :=
  ∃ A : ℕ → List (List Bool × Bool),
    ComputableInPolyTime A encUnary encObstruction ∧
    ∃ᶠ n in atTop, IsCircuitObstruction n (S n) (A n)

/-- An almost-everywhere polynomial-time explicit obstruction against Boolean circuits of gate count
`S n` [ChenJinWilliams2020]. -/
@[expose] def HasExplicitCircuitObstructionAE (S : ℕ → ℕ) : Prop :=
  ∃ A : ℕ → List (List Bool × Bool),
    ComputableInPolyTime A encUnary encObstruction ∧
    ∀ᶠ n in atTop, IsCircuitObstruction n (S n) (A n)

/-! ### Executable `𝔽₂`-linear polynomial hashing over `BinaryField` -/

/-- One step of `polyHashMod`: accumulate `pow` when bit `b` is `true`, then advance `pow` by
multiplying by `α` modulo `g`. -/
private def polyHashStep (g α : List Bool) (state : List Bool × List Bool) (b : Bool) :
    List Bool × List Bool :=
  let acc' := if b then state.2.zipWith xor state.1 else state.2
  (BinaryField.fieldMulMod g state.1 α, acc')

/-- Coordinate representation of `1` in width `w`: `[true, false, …, false]` for `w ≥ 1`, and `[]`
for `w = 0`. -/
private def oneBits (w : ℕ) : List Bool :=
  if w = 0 then [] else true :: List.replicate (w - 1) false

private theorem length_oneBits (w : ℕ) : (oneBits w).length = w := by
  unfold oneBits
  split_ifs with h
  · simp [h]
  · simp; omega

private theorem fieldOfBits_oneBits {w : ℕ} (hw : w ≠ 0) :
    BinaryField.fieldOfBits (BinaryField.basis hw) (oneBits w) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw
  have h1 := BinaryField.fieldOfBits_one (Nat.succ_ne_zero m)
  rw [← h1]
  apply (BinaryField.basis (Nat.succ_ne_zero m)).repr.injective
  ext u
  rw [BinaryField.repr_fieldOfBits, BinaryField.repr_fieldOfBits]
  unfold oneBits
  rw [ite_eq_right (Nat.succ_ne_zero m)]
  rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨j, rfl⟩
  · simp
  · simp only [Fin.val_succ, List.getD_cons_succ, List.getD_nil]
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split_ifs <;> rfl

/-- Executable `𝔽₂`-linear polynomial hash: evaluates `∑ j, x_j α ^ j` in `𝔽₂[X] / (g)` where `g`
has width `w + 1` (representing a degree-`w` monic polynomial) and `α` holds `w` coordinates. -/
@[expose] def polyHashMod (g α x : List Bool) : List Bool :=
  let w := g.length - 1
  let init := (if w = 0 then [] else true :: List.replicate (w - 1) false, List.replicate w false)
  (x.foldl (fun state b =>
    let acc' := if b then state.2.zipWith xor state.1 else state.2
    (BinaryField.fieldMulMod g state.1 α, acc')) init).2

private theorem polyHashMod_eq (g α x : List Bool) :
    polyHashMod g α x =
      let w := g.length - 1
      (x.foldl (polyHashStep g α) (oneBits w, List.replicate w false)).2 := rfl

private theorem length_polyHashStep (g α : List Bool) (state : List Bool × List Bool) (b : Bool)
    (h1 : state.1.length = g.length - 1) (h2 : state.2.length = g.length - 1) :
    (polyHashStep g α state b).1.length = g.length - 1 ∧
      (polyHashStep g α state b).2.length = g.length - 1 := by
  refine ⟨BinaryField.length_fieldMulMod g state.1 α, ?_⟩
  dsimp only [polyHashStep]
  cases b
  · simpa using h2
  · simp [h1, h2]

/-- Output length of `polyHashMod g α x`. -/
theorem length_polyHashMod (g α x : List Bool) :
    (polyHashMod g α x).length = g.length - 1 := by
  have h (l : List Bool) (st : List Bool × List Bool)
      (h1 : st.1.length = g.length - 1) (h2 : st.2.length = g.length - 1) :
      (l.foldl (polyHashStep g α) st).2.length = g.length - 1 := by
    induction l generalizing st with
    | nil => exact h2
    | cons b l ih =>
      have hs := length_polyHashStep g α st b h1 h2
      exact ih _ hs.1 hs.2
  exact h x _ (length_oneBits _) (List.length_replicate)

private theorem fieldOfBits_zipWith_xor {w : ℕ} (hw : w ≠ 0) {a b : List Bool}
    (ha : a.length = w) (hb : b.length = w) :
    BinaryField.fieldOfBits (BinaryField.basis hw) (a.zipWith xor b) =
      BinaryField.fieldOfBits (BinaryField.basis hw) a +
        BinaryField.fieldOfBits (BinaryField.basis hw) b := by
  apply (BinaryField.basis hw).repr.injective
  ext u
  rw [map_add, add_apply, BinaryField.repr_fieldOfBits, BinaryField.repr_fieldOfBits,
    BinaryField.repr_fieldOfBits]
  have hu : u.val < w := u.isLt
  have hlen : (a.zipWith xor b).length = w := by simp [ha, hb]
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by omega), List.getElem_zipWith]
  cases a[u.val] <;> cases b[u.val] <;> decide

private theorem fieldOfBits_replicate_false {w : ℕ} (hw : w ≠ 0) :
    BinaryField.fieldOfBits (BinaryField.basis hw) (List.replicate w false) = 0 := by
  apply (BinaryField.basis hw).repr.injective
  ext u
  rw [map_zero, zero_apply, BinaryField.repr_fieldOfBits]
  rw [List.getD_eq_getElem _ _ (by simp [u.isLt]), List.getElem_replicate]
  rfl

private theorem fieldOfBits_polyHashStep_foldl {w : ℕ} (hw : w ≠ 0) (α : List Bool) :
    ∀ (x : List Bool) (pow acc : List Bool),
      pow.length = w → acc.length = w →
      BinaryField.fieldOfBits (BinaryField.basis hw)
          (x.foldl (polyHashStep (BinaryField.modulusBits w) α) (pow, acc)).2 =
        BinaryField.fieldOfBits (BinaryField.basis hw) acc +
          BinaryField.fieldOfBits (BinaryField.basis hw) pow *
            aeval (BinaryField.fieldOfBits (BinaryField.basis hw) α) (polyOfBits x)
  | [], pow, acc, _, _ => by
      simp only [List.foldl_nil, polyOfBits_nil, map_zero, mul_zero, add_zero]
  | b :: x, pow, acc, hpow, hacc => by
      have hmlen : (BinaryField.modulusBits w).length - 1 = w := by
        rw [BinaryField.length_modulusBits hw]; omega
      have hs := length_polyHashStep (BinaryField.modulusBits w) α (pow, acc) b
        (hpow.trans hmlen.symm) (hacc.trans hmlen.symm)
      rw [List.foldl_cons,
        fieldOfBits_polyHashStep_foldl hw α x _ _ (hs.1.trans hmlen) (hs.2.trans hmlen)]
      dsimp only [polyHashStep]
      rw [BinaryField.fieldOfBits_fieldMulMod hw, polyOfBits_cons, map_add, map_mul, aeval_C,
        aeval_X]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, bitEquiv_symm_false, map_zero, zero_add]
        ring
      · simp only [↓reduceIte, bitEquiv_symm_true, map_one]
        rw [fieldOfBits_zipWith_xor hw hacc hpow]
        ring

/-- Algebraic specification of `polyHashMod`: with `g = modulusBits w`, `polyHashMod g α x`
represents `aeval (fieldOfBits α) (polyOfBits x)` in `BinaryField w`. -/
theorem fieldOfBits_polyHashMod {w : ℕ} (hw : w ≠ 0) (α x : List Bool) :
    BinaryField.fieldOfBits (BinaryField.basis hw)
        (polyHashMod (BinaryField.modulusBits w) α x) =
      aeval (BinaryField.fieldOfBits (BinaryField.basis hw) α) (polyOfBits x) := by
  have hmlen : (BinaryField.modulusBits w).length - 1 = w := by
    rw [BinaryField.length_modulusBits hw]; omega
  rw [polyHashMod_eq]
  dsimp only
  rw [hmlen, fieldOfBits_polyHashStep_foldl hw α x _ _ (length_oneBits w) List.length_replicate,
    fieldOfBits_replicate_false hw, fieldOfBits_oneBits hw, zero_add, one_mul]

private theorem polyOfBits_ofFn_inj {n : ℕ} {x y : BitString n}
    (h : polyOfBits (List.ofFn x) = polyOfBits (List.ofFn y)) : x = y := by
  have hzero : polyOfBits ((List.ofFn x).zipWith xor (List.ofFn y)) = 0 := by
    have hadd : polyOfBits ((List.ofFn x).zipWith xor (List.ofFn y)) =
        polyOfBits (List.ofFn x) + polyOfBits (List.ofFn y) := by
      have hlen : ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length →
          polyOfBits (l₁.zipWith xor l₂) = polyOfBits l₁ + polyOfBits l₂ := by
        intro l₁
        induction l₁ with
        | nil => intro l₂ h₂; cases l₂ <;> simp_all
        | cons a l₁ ih =>
          intro l₂ h₂
          cases l₂ with
          | nil => simp at h₂
          | cons b l₂ =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at h₂
            simp only [List.zipWith_cons_cons, polyOfBits_cons, ih l₂ h₂]
            have hxor : bitEquiv.symm (a ^^ b) = bitEquiv.symm a + bitEquiv.symm b := by
              cases a <;> cases b <;> decide
            rw [hxor, C_add]; ring
      exact hlen _ _ (by simp)
    rw [hadd, h, CharTwo.add_self_eq_zero]
  funext i
  have hall := polyOfBits_eq_zero_iff.mp hzero
  have hmem : (x i ^^ y i) ∈ (List.ofFn x).zipWith xor (List.ofFn y) := by
    rw [List.mem_iff_getElem]
    refine ⟨i.val, by simp [i.isLt], ?_⟩
    simp [List.getElem_zipWith]
  have hfalse := hall _ hmem
  cases hx : x i <;> cases hy : y i <;> simp_all

/-- **Existence of an injective `𝔽₂`-linear polynomial hash.** For any finite set `S` of `n`-bit
strings and any width `w : ℕ` with `n * S.card * S.card < 2 ^ w`, there exists a seed
`α : BitString w` such that `polyHashMod (modulusBits w) (List.ofFn α)` is injective on `S`. -/
theorem exists_injective_polyHashMod {n w : ℕ} (S : Finset (BitString n))
    (hcard : n * S.card * S.card < 2 ^ w) :
    ∃ α : BitString w,
      ∀ x ∈ S, ∀ y ∈ S,
        polyHashMod (BinaryField.modulusBits w) (List.ofFn α) (List.ofFn x) =
          polyHashMod (BinaryField.modulusBits w) (List.ofFn α) (List.ofFn y) →
        x = y := by
  classical
  rcases eq_or_ne w 0 with rfl | hw
  · refine ⟨Fin.elim0, fun x hx y _ _ => ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · exact Subsingleton.elim x y
    · have hcard0 : S.card = 0 := by
        have h1 : n * S.card * S.card < 1 := by simpa using hcard
        rcases Nat.mul_eq_zero.mp (Nat.lt_one_iff.mp h1) with hns | hS
        · exact (Nat.mul_eq_zero.mp hns).resolve_left hn
        · exact hS
      rw [Finset.card_eq_zero.mp hcard0] at hx
      cases hx
  let badPair : BitString n × BitString n → Finset (BinaryField w) := fun p =>
    if p.1 = p.2 then ∅
    else Finset.univ.filter fun a : BinaryField w =>
      aeval a (polyOfBits (List.ofFn p.1)) = aeval a (polyOfBits (List.ofFn p.2))
  let bad : Finset (BinaryField w) := (S ×ˢ S).biUnion badPair
  have hbad_pair : ∀ p ∈ S ×ˢ S, (badPair p).card ≤ n := by
    intro p _
    dsimp only [badPair]
    split_ifs with heq
    · simp
    · let P : (ZMod 2)[X] := polyOfBits (List.ofFn p.1) - polyOfBits (List.ofFn p.2)
      have hPne : P ≠ 0 := sub_ne_zero.mpr fun h => heq (polyOfBits_ofFn_inj h)
      let Q : (BinaryField w)[X] := P.map (algebraMap (ZMod 2) (BinaryField w))
      have hQne : Q ≠ 0 := by
        intro hQ
        apply hPne
        exact Polynomial.map_injective _ (RingHom.injective _)
          (hQ.trans (Polynomial.map_zero _).symm)
      have hsub : (Finset.univ.filter fun a : BinaryField w =>
          aeval a (polyOfBits (List.ofFn p.1)) = aeval a (polyOfBits (List.ofFn p.2))) ⊆
          Q.roots.toFinset := by
        intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def,
          Polynomial.eval_map, ← Polynomial.aeval_def, map_sub, ha, sub_self]
      have _ : (polyOfBits (List.ofFn p.1)).degree < n := by
        simpa using degree_polyOfBits_lt (List.ofFn p.1)
      have _ : (polyOfBits (List.ofFn p.2)).degree < n := by
        simpa using degree_polyOfBits_lt (List.ofFn p.2)
      calc
        (Finset.univ.filter fun a : BinaryField w =>
            aeval a (polyOfBits (List.ofFn p.1)) = aeval a (polyOfBits (List.ofFn p.2))).card
            ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Q.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q.natDegree := Polynomial.card_roots' Q
        _ ≤ n := by nat_degree
  have hbad_lt : bad.card < Fintype.card (BinaryField w) := by
    rw [BinaryField.card hw]
    calc
      bad.card ≤ ∑ p ∈ S ×ˢ S, (badPair p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S ×ˢ S, n := Finset.sum_le_sum hbad_pair
      _ = S.card * S.card * n := by simp [Finset.card_product]
      _ = n * S.card * S.card := by ring
      _ < 2 ^ w := hcard
  have hne : (Finset.univ \ bad).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : (Finset.univ : Finset (BinaryField w)) ⊆ bad :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨a, ha⟩ := hne
  have ha_not : a ∉ bad := (Finset.mem_sdiff.mp ha).2
  refine ⟨BinaryField.equivBits hw a, fun x hx y hy hhash => ?_⟩
  by_contra hxy
  apply ha_not
  refine Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩
  simp only [badPair, hxy, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := congrArg (BinaryField.fieldOfBits (BinaryField.basis hw)) hhash
  rw [fieldOfBits_polyHashMod hw, fieldOfBits_polyHashMod hw, BinaryField.fieldOfBits_ofFn hw,
    AddEquiv.symm_apply_apply] at h1
  exact h1

/-- `𝔽₂`-linear mask evaluation: XOR of the bits of `x` selected by `mask`, defined via
`Cslib.parityOn`. -/
@[expose] def xorMask {n : ℕ} (mask : Fin n → Bool) (x : BitString n) : Bool :=
  parityOn (Finset.univ.filter fun j => mask j = true) x

/-- `xorMask` expressed as a Boolean-ring sum over `Fin n`. -/
private theorem xorMask_eq_sum {n : ℕ} (mask : Fin n → Bool) (x : BitString n) :
    xorMask mask x = ∑ j : Fin n, if mask j then x j else false := by
  rw [xorMask, parityOn_eq_sum, Finset.sum_filter]
  rfl

/-- Every output bit of `polyHashMod (modulusBits w) α` is an `𝔽₂`-linear function `xorMask` of the
input string. -/
theorem polyHashMod_eq_xorMask {n w : ℕ} (α : List Bool) (i : Fin w) :
    ∃ mask : Fin n → Bool, ∀ x : BitString n,
      (polyHashMod (BinaryField.modulusBits w) α (List.ofFn x)).getD i.val false =
        xorMask mask x := by
  have hw : w ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  let a : BinaryField w := BinaryField.fieldOfBits (BinaryField.basis hw) α
  refine ⟨fun j => BinaryField.equivBits hw (a ^ j.val) i, fun x => ?_⟩
  rw [xorMask_eq_sum, ← BinaryField.equivBits_fieldOfBits hw, fieldOfBits_polyHashMod hw,
    aeval_polyOfBits, List.length_ofFn, Finset.sum_range, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
  cases x j
  · simp only [bitEquiv_symm_false, zero_smul, map_zero, Pi.zero_apply]
    change false = if BinaryField.equivBits hw (a ^ j.val) i = true then false else false
    cases BinaryField.equivBits hw (a ^ j.val) i <;> rfl
  · simp only [bitEquiv_symm_true, one_smul]
    change BinaryField.equivBits hw (a ^ j.val) i =
      if BinaryField.equivBits hw (a ^ j.val) i = true then true else false
    cases BinaryField.equivBits hw (a ^ j.val) i <;> rfl

/-! ### Polynomial-time computability of `polyHashMod` -/

/-- Input to binary-field multiplication modulo `modulus`: the modulus and the two operands. -/
private structure FieldMulIn where
  modulus : List Bool
  lhs : List Bool
  rhs : List Bool

private enc_structure encFieldMulIn : FieldMulIn where
  modulus : encBits,
  lhs : encBits,
  rhs : encBits

/-- Input to `polyHashMod`: the field modulus, evaluation point, and message bits. -/
private structure PolyHashIn where
  modulus : List Bool
  point : List Bool
  msg : List Bool

private enc_structure encPolyHashIn : PolyHashIn where
  modulus : encBits,
  point : encBits,
  msg : encBits

/-- Input to one `polyHashStep` fold step: modulus, point, current power, accumulator, and bit. -/
private structure PolyHashStepIn where
  modulus : List Bool
  point : List Bool
  pow : List Bool
  acc : List Bool
  bit : Bool

private enc_structure encPolyHashStepIn : PolyHashStepIn where
  modulus : encBits,
  point : encBits,
  pow : encBits,
  acc : encBits,
  bit : encBool

private theorem computableInPolyTime_xorAccum {γ : Type} {enc : γ ↪ List Bool}
    {pow acc : γ → List Bool} {b : γ → Bool}
    (hpow : ComputableInPolyTime pow enc encBits)
    (hacc : ComputableInPolyTime acc enc encBits)
    (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => if b x then (acc x).zipWith xor (pow x) else acc x)
      enc encBits :=
  ComputableInPolyTime.ite hb (ComputableInPolyTime.bitsZipWithInput xor hacc hpow) hacc

private theorem computableInPolyTime_fieldMulMod :
    ComputableInPolyTime
      (fun p : FieldMulIn => BinaryField.fieldMulMod p.modulus p.lhs p.rhs)
      encFieldMulIn encBits := by
  let word : List Bool → List Bool → List Bool := fun g x =>
    (x ++ List.replicate (g.length - 1) false).take (g.length - 1)
  have hword_eq : ∀ g x,
      (List.ofFn fun i : Fin (g.length - 1) => x.getD i false) = word g x := by
    intro g x
    apply List.ext_getElem
    · simp [word]
    · intro i hi hi'
      simp only [List.getElem_ofFn, List.getElem_take, word]
      by_cases hx : i < x.length
      · rw [List.getD_eq_getElem _ _ hx, List.getElem_append_left hx]
      · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none,
          List.getElem_append_right (by omega), List.getElem_replicate]
  have hword_poly : ComputableInPolyTime (fun p : List Bool × List Bool => word p.1 p.2)
      (encProd encBits encBits) encBits := by
    polytime [word]
  have hcomp : ComputableInPolyTime
      (fun p : FieldMulIn => modMulBits p.modulus (word p.modulus p.lhs) (word p.modulus p.rhs))
      encFieldMulIn encBits := by
    polytime
  exact hcomp.of_enc_eq fun p => by
    simp only [encBits_apply, BinaryField.fieldMulMod, hword_eq]

private theorem computableInPolyTime_polyHashMod_in :
    ComputableInPolyTime
      (fun p : PolyHashIn => polyHashMod p.modulus p.point p.msg)
      encPolyHashIn encBits := by
  let stepFn : (List Bool × List Bool) → (List Bool × List Bool) → Bool →
      List Bool × List Bool := fun pa st b => polyHashStep pa.1 pa.2 st b
  have hstepStruct : ComputableInPolyTime
      (fun p : PolyHashStepIn => polyHashStep p.modulus p.point (p.pow, p.acc) p.bit)
      encPolyHashStepIn (encProd encBits encBits) := by
    have hleft : ComputableInPolyTime
        (fun p : PolyHashStepIn => BinaryField.fieldMulMod p.modulus p.pow p.point)
        encPolyHashStepIn encBits :=
      computableInPolyTime_fieldMulMod.comp
        (encFieldMulIn_mk_polyTime (by fun_prop) (by fun_prop) (by fun_prop))
    have hright := computableInPolyTime_xorAccum
      (pow := fun p : PolyHashStepIn => p.pow) (acc := fun p => p.acc) (b := fun p => p.bit)
      (by fun_prop) (by fun_prop) (by fun_prop)
    exact (hleft.prod hright).of_enc_eq fun p => by
      cases p.bit <;> simp [polyHashStep]
  have hstep : ComputableInPolyTime
      (fun p : ((List Bool × List Bool) × (List Bool × List Bool)) × Bool =>
        stepFn p.1.1 p.1.2 p.2)
      (encProd (encProd (encProd encBits encBits) (encProd encBits encBits)) encBool)
      (encProd encBits encBits) :=
    hstepStruct.comp (encPolyHashStepIn_mk_polyTime
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  have hone : ComputableInPolyTime oneBits encUnary encBits := by
    have hzero : ComputableInPolyTime (fun w : ℕ => decide (w = 0)) encUnary encBool :=
      ComputableInPolyTime.unary_beq ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
    have hpos : ComputableInPolyTime (fun w : ℕ => true :: List.replicate (w - 1) false)
        encUnary encBits :=
      ComputableInPolyTime.bitsAppend (ComputableInPolyTime.const [true])
        ((ComputableInPolyTime.bitsReplicate false).comp
          (ComputableInPolyTime.unary_sub' ComputableInPolyTime.id'
            (ComputableInPolyTime.const 1)))
    exact (ComputableInPolyTime.ite hzero (ComputableInPolyTime.const []) hpos).of_enc_eq
      fun w => by
        unfold oneBits
        by_cases hw : w = 0 <;> simp [hw]
  have hpar : ComputableInPolyTime (fun p : PolyHashIn => (p.modulus, p.point))
      encPolyHashIn (encProd encBits encBits) := by fun_prop
  have hlist : ComputableInPolyTime (fun p : PolyHashIn => p.msg)
      encPolyHashIn encBits := by fun_prop
  have hw : ComputableInPolyTime (fun p : PolyHashIn => p.modulus.length - 1)
      encPolyHashIn encUnary :=
    ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.length_bits_comp (by fun_prop))
      (ComputableInPolyTime.const 1)
  have hinit : ComputableInPolyTime
      (fun p : PolyHashIn =>
        (oneBits (p.modulus.length - 1), List.replicate (p.modulus.length - 1) false))
      encPolyHashIn (encProd encBits encBits) :=
    (hone.comp hw).prod ((ComputableInPolyTime.bitsReplicate false).comp hw)
  have hfold : ComputableInPolyTime
      (fun p : PolyHashIn =>
        p.msg.foldl (stepFn (p.modulus, p.point))
          (oneBits (p.modulus.length - 1), List.replicate (p.modulus.length - 1) false))
      encPolyHashIn (encProd encBits encBits) := by
    refine ComputableInPolyTime.foldlWith_of_bounded_growth
      (encA := encBool) (encL := encBits) hpar hlist hinit hstep
      (growth := fun p => 2 * p.modulus.length + 4) (by growth_poly) fun p state b _ => ?_
    simp only [encProd_apply, encBits_apply, List.length_append, length_delimit, stepFn,
      polyHashStep, BinaryField.length_fieldMulMod]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_zipWith] <;> omega
  exact ((ComputableInPolyTime.snd encBits encBits).comp hfold).of_enc_eq fun _ => rfl

/-- `polyHashMod` is computable in polynomial time. -/
theorem computableInPolyTime_polyHashMod :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => polyHashMod p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encBits := by
  have hargs : ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool => PolyHashIn.mk p.1 p.2.1 p.2.2)
      (encProd encBits (encProd encBits encBits)) encPolyHashIn := by
    polytime
  exact computableInPolyTime_polyHashMod_in.comp hargs

/-! ### Formula and circuit composition with `𝔽₂`-linear maps -/

private theorem leafSize_bind_le_mul {k n B : ℕ} {H : Fin k → Formula signature n}
    (hH : ∀ i, (H i).leafSize ≤ B) (F : Formula signature k) :
    (F.bind H).leafSize ≤ F.leafSize * B := by
  induction F with
  | input i => simpa using hH i
  | gate op args ih =>
    simp only [Formula.gate_bind, Formula.leafSize_gate, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => ih j

/-- Composing a `k`-input Boolean function `g` with `k` functions of leaf size at most `B`
increases formula leaf size by at most a factor of `B`. -/
private theorem formulaSize_comp_le {k n B : ℕ} (g : BooleanFunction k)
    (h : Fin k → BooleanFunction n)
    (hh : ∀ i, formulaSize (h i) ≤ B) :
    formulaSize (fun x => g (fun i => h i x)) ≤ formulaSize g * B := by
  obtain ⟨G, hG, hGL⟩ := exists_computes_leafSize_eq g
  choose H hH hHL using fun i => exists_computes_leafSize_eq (h i)
  refine (formulaSize_le (F := G.bind H) fun x => ?_).trans ?_
  · rw [Formula.eval_bind, hG]
    congr 1
    funext i
    exact hH i x
  · rw [← hGL]
    exact leafSize_bind_le_mul (fun i => (hHL i).le.trans (hh i)) G

/-- Balanced XOR tree of a list of De Morgan formulas. -/
private def xorTree {n : ℕ} : List (Formula signature n) → Formula signature n
  | [] => Formula.const false
  | [F] => F
  | a :: b :: rest =>
    let l := a :: b :: rest
    let mid := l.length / 2
    (xorTree (l.take mid)).xor (xorTree (l.drop mid))
termination_by l => l.length
decreasing_by
  all_goals simp; omega

private theorem foldl_xor_shift (w : List Bool) :
    ∀ c : Bool, w.foldl xor c = (c ^^ w.foldl xor false) := by
  induction w with
  | nil => intro c; simp
  | cons d w ih =>
    intro c
    rw [List.foldl_cons, ih (xor c d), List.foldl_cons, Bool.false_xor, ih d]
    cases c <;> cases d <;> cases w.foldl xor false <;> rfl

private theorem eval_xorTree {n : ℕ} :
    ∀ (l : List (Formula signature n)) (x : BitString n),
      (xorTree l).eval interpretation x =
        (l.map fun F => F.eval interpretation x).foldl xor false
  | [], x => by simp [xorTree]
  | [F], x => by simp [xorTree]
  | a :: b :: rest, x => by
    let l := a :: b :: rest
    let mid := l.length / 2
    have hfold : ∀ (u v : List Bool),
        (u ++ v).foldl xor false = ((u.foldl xor false) ^^ (v.foldl xor false)) := by
      intro u v
      rw [List.foldl_append, foldl_xor_shift]
    rw [xorTree, Formula.eval_xor, eval_xorTree (l.take mid) x, eval_xorTree (l.drop mid) x,
      ← hfold, ← List.map_append, List.take_append_drop]
termination_by l => l.length
decreasing_by
  all_goals simp; omega

private theorem leafSize_xorTree_le {n : ℕ} :
    ∀ (d : ℕ) (l : List (Formula signature n)),
      l.length ≤ 2 ^ d → (∀ F ∈ l, F.leafSize ≤ 1) → (xorTree l).leafSize ≤ 4 ^ d
  | 0, [], _, _ => by simp [xorTree]
  | 0, [F], _, hF => by simpa [xorTree] using hF F (List.mem_cons_self ..)
  | 0, a :: b :: rest, hlen, _ => by simp at hlen
  | d + 1, [], _, _ => by simp [xorTree]
  | d + 1, [F], _, hF => by
      have h1 := hF F (List.mem_cons_self ..)
      have h4 : 1 ≤ 4 ^ (d + 1) := Nat.one_le_pow _ _ (by decide)
      simpa [xorTree] using h1.trans h4
  | d + 1, a :: b :: rest, hlen, hF => by
      let l := a :: b :: rest
      let mid := l.length / 2
      have hlen' : l.length ≤ 2 * 2 ^ d := by
        simpa only [l, pow_succ'] using hlen
      have h1 : (l.take mid).length ≤ 2 ^ d := by
        simp only [List.length_take, mid]; omega
      have h2 : (l.drop mid).length ≤ 2 ^ d := by
        simp only [List.length_drop, mid]; omega
      have ih1 := leafSize_xorTree_le d (l.take mid) h1 fun F hmem =>
        hF F (List.mem_of_mem_take hmem)
      have ih2 := leafSize_xorTree_le d (l.drop mid) h2 fun F hmem =>
        hF F (List.mem_of_mem_drop hmem)
      rw [xorTree, Formula.leafSize_xor, pow_succ']
      linarith

private theorem foldl_xor_eq_sum {n : ℕ} (f : Fin n → Bool) :
    (List.ofFn f).foldl xor false = ∑ i : Fin n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.foldl_cons, Bool.false_xor, foldl_xor_shift, ih, Fin.sum_univ_succ]
    rfl

/-- Every `𝔽₂`-linear Boolean function on `n` bits has De Morgan formula leaf size at most
`4 * n ^ 2`. -/
private theorem formulaSize_xorMask_le {n : ℕ} (mask : Fin n → Bool) :
    formulaSize (xorMask mask) ≤ 4 * n ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine (formulaSize_le (F := Formula.const false) fun x => ?_).trans (by simp)
    rw [xorMask_eq_sum]; rfl
  · let l : List (Formula signature n) :=
      List.ofFn fun i : Fin n => if mask i then Formula.input i else Formula.const false
    have hcomp : (xorTree l).Computes interpretation (xorMask mask) := by
      intro x
      rw [eval_xorTree]
      have hmap : (l.map fun F => F.eval interpretation x) =
          List.ofFn fun i : Fin n => if mask i then x i else false := by
        simp only [l, List.map_ofFn]
        congr 1
        funext i
        cases h : mask i <;> simp [h]
      rw [hmap, foldl_xor_eq_sum, xorMask_eq_sum]
    have hle : l.length ≤ 2 ^ Nat.clog 2 n := by
      rw [List.length_ofFn]
      exact Nat.le_pow_clog (by decide) n
    have hleaf : ∀ F ∈ l, F.leafSize ≤ 1 := by
      intro F hF
      rw [List.mem_ofFn] at hF
      obtain ⟨i, rfl⟩ := hF
      cases mask i <;> simp
    have htree := leafSize_xorTree_le (Nat.clog 2 n) l hle hleaf
    have hclog : 2 ^ Nat.clog 2 n ≤ 2 * n := by
      rcases Nat.eq_or_lt_of_le (Nat.pos_of_ne_zero hn) with rfl | hgt
      · simp
      · have hlt := Nat.pow_pred_clog_lt_self 2 hgt
        have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hgt
        have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
        have hmul : 2 * 2 ^ (Nat.clog 2 n - 1) ≤ 2 * n := Nat.mul_le_mul_left 2 hlt.le
        omega
    have h4 : 4 ^ Nat.clog 2 n ≤ 4 * n ^ 2 := by
      calc
        4 ^ Nat.clog 2 n = (2 ^ Nat.clog 2 n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left hclog 2
        _ = 4 * n ^ 2 := by ring
    exact (formulaSize_le hcomp).trans (htree.trans h4)

/-- Composing a `k`-input Boolean function `g` with `k` `𝔽₂`-linear functions on `n` bits has
Boolean circuit complexity at most `k * (4 * n + 1) + complexity g`. -/
private theorem complexity_comp_xorMasks_le {k n : ℕ} (g : BooleanFunction k)
    (masks : Fin k → Fin n → Bool) :
    complexity interpretation (single fun x => g (fun i => xorMask (masks i) x)) ≤
      k * (4 * n + 1) + complexity interpretation (single g) := by
  have hbit : ∀ i : Fin k, complexity interpretation (single (xorMask (masks i))) ≤ 4 * n + 1 := by
    intro i
    let idx : Finset (Fin n) := Finset.univ.filter (fun j => masks i j = true)
    have hs := Synthesis.sum idx (fun j (x : BitString n) => x j) (fun _ => 0)
      (fun j _ => Synthesis.of_mem (s := inputs n) ⟨j, rfl⟩)
    have hfun : (fun x : BitString n => ∑ j ∈ idx, x j) = xorMask (masks i) := by
      funext x
      rw [xorMask, parityOn_eq_sum]
    rw [hfun] at hs
    refine hs.complexity_le.trans ?_
    simp only [zero_add, Finset.sum_const, smul_eq_mul]
    have hcard : idx.card ≤ n := by
      simpa using Finset.card_le_univ idx
    omega
  have hpi : complexity interpretation (fun x i => xorMask (masks i) x) ≤ k * (4 * n + 1) := by
    refine (complexity_pi_le (I := interpretation) (fun i => xorMask (masks i))).trans ?_
    calc
      ∑ i : Fin k, complexity interpretation (single (xorMask (masks i)))
          ≤ ∑ _i : Fin k, (4 * n + 1) := Finset.sum_le_sum fun i _ => hbit i
      _ = k * (4 * n + 1) := by simp
  have hcomp := complexity_comp_le (I := interpretation)
    (fun x i => xorMask (masks i) x) (single g)
  have heq : single g ∘ (fun x i => xorMask (masks i) x) =
      single fun x => g (fun i => xorMask (masks i) x) := rfl
  rw [heq] at hcomp
  exact hcomp.trans (Nat.add_le_add_right hpi _)

/-! ### Unconditional sub-threshold explicit obstructions -/

/-- Strictly increasing `k`-tuples of indices `< n`. -/
@[expose] def incTuples : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | k + 1, n =>
    (incTuples k n).flatMap fun s =>
      ((List.range n).filter fun i => s.all fun j => decide (j < i)).map fun i => s ++ [i]

/-- Indicator bit list of length `n` for an index list `s`. -/
@[expose] def indicatorBits (n : ℕ) (s : List ℕ) : List Bool :=
  (List.range n).map fun i => s.any fun j => decide (j = i)

/-- Unconditional Hamming-layer obstruction generator: assigns `false` to every weight-`c` string
and `true` to every weight-`(c + 1)` string of length `n`. -/
@[expose] def hammingLayerObstruction (c n : ℕ) : List (List Bool × Bool) :=
  ((incTuples c n).map fun s => (indicatorBits n s, false)) ++
    ((incTuples (c + 1) n).map fun s => (indicatorBits n s, true))

private theorem incTuples_spec : ∀ k n s, s ∈ incTuples k n ↔
    s.length = k ∧ s.Pairwise (· < ·) ∧ ∀ i ∈ s, i < n
  | 0, n, s => by
      simp only [incTuples, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨h, _, _⟩; exact List.eq_nil_of_length_eq_zero h
  | k + 1, n, s => by
      simp only [incTuples, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_range,
        List.all_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, i, ⟨hi, hlt⟩, rfl⟩
        obtain ⟨hlen, hpw, hbd⟩ := (incTuples_spec k n t).mp ht
        refine ⟨by simp [hlen], ?_, ?_⟩
        · rw [List.pairwise_append]
          exact ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => by
            rw [List.mem_singleton.mp hb]; exact hlt a ha⟩
        · intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact hbd x hx
          · rw [List.mem_singleton.mp hx]; exact hi
      · rintro ⟨hlen, hpw, hbd⟩
        rcases List.eq_nil_or_concat s with rfl | ⟨t, i, rfl⟩
        · simp at hlen
        · simp only [List.concat_eq_append, List.length_append, List.length_singleton,
            Nat.add_right_cancel_iff] at hlen
          rw [List.concat_eq_append, List.pairwise_append] at hpw
          rw [List.concat_eq_append] at hbd
          refine ⟨t, (incTuples_spec k n t).mpr
            ⟨hlen, hpw.1, fun x hx => hbd x (List.mem_append_left _ hx)⟩, i,
            ⟨hbd i (List.mem_append_right _ (List.mem_singleton_self _)),
              fun x hx => hpw.2.2 x hx i (List.mem_singleton_self _)⟩, List.concat_eq_append.symm⟩

private theorem nodup_incTuples : ∀ k n, (incTuples k n).Nodup
  | 0, _ => by simp [incTuples]
  | k + 1, n => by
      rw [incTuples, List.nodup_flatMap]
      refine ⟨fun s _ => ?_, ?_⟩
      · refine ((List.nodup_range.filter _).map ?_)
        intro a b hab
        simpa using hab
      · refine (nodup_incTuples k n).imp fun hne x hx₁ hx₂ => ?_
        simp only [List.mem_map] at hx₁ hx₂
        obtain ⟨i₁, _, rfl⟩ := hx₁
        obtain ⟨i₂, _, heq⟩ := hx₂
        have hpref := congrArg List.dropLast heq
        simp only [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
          List.dropLast_singleton, List.append_nil] at hpref
        exact hne hpref.symm

private theorem indicatorBits_length (n : ℕ) (s : List ℕ) : (indicatorBits n s).length = n := by
  simp [indicatorBits]

private theorem indicatorBits_getElem {n i : ℕ} (hi : i < n) (s : List ℕ) :
    (indicatorBits n s)[i]'(by rw [indicatorBits_length]; exact hi) = decide (i ∈ s) := by
  simp only [indicatorBits, List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨j, hj, hji⟩ => hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

private theorem indicatorBits_count_true {n : ℕ} {s : List ℕ}
    (hpw : s.Pairwise (· < ·)) (hbd : ∀ i ∈ s, i < n) :
    (indicatorBits n s).count true = s.length := by
  have hnodup : s.Nodup := hpw.imp fun h => h.ne
  rw [indicatorBits, List.count_eq_countP, List.countP_map]
  have hcp : ((List.range n).countP
        ((fun b => b == true) ∘ fun i => s.any fun j => decide (j = i))) =
      ((List.range n).filter fun i => decide (i ∈ s)).length := by
    rw [List.countP_eq_length_filter]
    congr 1
    refine List.filter_congr fun i _ => ?_
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, beq_true, List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨j, hj, hji⟩ => hji ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
  rw [hcp]
  have hperm : ((List.range n).filter fun i => decide (i ∈ s)).toFinset = s.toFinset := by
    ext i
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
      and_iff_right_iff_imp]
    exact hbd i
  have hnd1 : ((List.range n).filter fun i => decide (i ∈ s)).Nodup := List.nodup_range.filter _
  calc
    ((List.range n).filter fun i => decide (i ∈ s)).length
        = ((List.range n).filter fun i => decide (i ∈ s)).toFinset.card :=
          (List.toFinset_card_of_nodup hnd1).symm
    _ = s.toFinset.card := by rw [hperm]
    _ = s.length := List.toFinset_card_of_nodup hnodup

private theorem eq_of_pairwise_lt_of_mem_iff :
    ∀ {s₁ s₂ : List ℕ}, s₁.Pairwise (· < ·) → s₂.Pairwise (· < ·) →
      (∀ i, i ∈ s₁ ↔ i ∈ s₂) → s₁ = s₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr (List.mem_cons_self ..)) (by simp)
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp (List.mem_cons_self ..)) (by simp)
  | a :: t₁, b :: t₂, hp₁, hp₂, hmem => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hab : a = b := by
      have ha : a ∈ b :: t₂ := (hmem a).mp (List.mem_cons_self ..)
      have hb : b ∈ a :: t₁ := (hmem b).mpr (List.mem_cons_self ..)
      rcases List.mem_cons.mp ha with rfl | ha'
      · rfl
      · rcases List.mem_cons.mp hb with rfl | hb'
        · rfl
        · have h1 := hp₂.1 a ha'
          have h2 := hp₁.1 b hb'
          omega
    subst hab
    congr 1
    refine eq_of_pairwise_lt_of_mem_iff hp₁.2 hp₂.2 fun i => ?_
    have hi := hmem i
    simp only [List.mem_cons] at hi
    constructor
    · intro h1
      have hne : i ≠ a := (hp₁.1 i h1).ne'
      rcases hi.mp (Or.inr h1) with rfl | h2
      · exact absurd rfl hne
      · exact h2
    · intro h2
      have hne : i ≠ a := (hp₂.1 i h2).ne'
      rcases hi.mpr (Or.inr h2) with rfl | h1
      · exact absurd rfl hne
      · exact h1

private theorem eq_of_indicatorBits_eq {n : ℕ} {s₁ s₂ : List ℕ}
    (hp₁ : s₁.Pairwise (· < ·)) (hp₂ : s₂.Pairwise (· < ·))
    (hb₁ : ∀ i ∈ s₁, i < n) (hb₂ : ∀ i ∈ s₂, i < n)
    (heq : indicatorBits n s₁ = indicatorBits n s₂) : s₁ = s₂ := by
  refine eq_of_pairwise_lt_of_mem_iff hp₁ hp₂ fun i => ?_
  by_cases hi : i < n
  · have h := congrArg (fun l => l.getD i false) heq
    rw [List.getD_eq_getElem _ _ (by rw [indicatorBits_length]; exact hi),
      List.getD_eq_getElem _ _ (by rw [indicatorBits_length]; exact hi),
      indicatorBits_getElem hi, indicatorBits_getElem hi] at h
    simpa using h
  · exact ⟨fun h => absurd (hb₁ i h) hi, fun h => absurd (hb₂ i h) hi⟩

/-- `hammingLayerObstruction c n` is a valid partial-function table on `n`-bit inputs. -/
theorem isValid_hammingLayerObstruction (c n : ℕ) :
    IsValidObstructionTable n (hammingLayerObstruction c n) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [hammingLayerObstruction, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩ <;> exact indicatorBits_length n s
  · simp only [hammingLayerObstruction, List.map_append, List.map_map, Function.comp_def,
      List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · refine (nodup_incTuples c n).map_on fun s₁ hs₁ s₂ hs₂ heq => ?_
      obtain ⟨_, hp₁, hb₁⟩ := (incTuples_spec c n s₁).mp hs₁
      obtain ⟨_, hp₂, hb₂⟩ := (incTuples_spec c n s₂).mp hs₂
      exact eq_of_indicatorBits_eq hp₁ hp₂ hb₁ hb₂ heq
    · refine (nodup_incTuples (c + 1) n).map_on fun s₁ hs₁ s₂ hs₂ heq => ?_
      obtain ⟨_, hp₁, hb₁⟩ := (incTuples_spec (c + 1) n s₁).mp hs₁
      obtain ⟨_, hp₂, hb₂⟩ := (incTuples_spec (c + 1) n s₂).mp hs₂
      exact eq_of_indicatorBits_eq hp₁ hp₂ hb₁ hb₂ heq
    · intro x hx₁ y hx₂ heq
      subst heq
      rw [List.mem_map] at hx₁ hx₂
      obtain ⟨s₁, hs₁, heq₁⟩ := hx₁
      obtain ⟨s₂, hs₂, heq₂⟩ := hx₂
      obtain ⟨hl₁, hp₁, hb₁⟩ := (incTuples_spec c n s₁).mp hs₁
      obtain ⟨hl₂, hp₂, hb₂⟩ := (incTuples_spec (c + 1) n s₂).mp hs₂
      have hc1 := indicatorBits_count_true hp₁ hb₁
      have hc2 := indicatorBits_count_true hp₂ hb₂
      have heq' : indicatorBits n s₁ = indicatorBits n s₂ := heq₁.trans heq₂.symm
      rw [heq'] at hc1
      omega

private theorem mem_incTuples_of_weight {n k : ℕ} (x : BitString n)
    (hw : (Finset.univ.filter fun i : Fin n => x i = true).card = k) :
    ∃ s ∈ incTuples k n, indicatorBits n s = List.ofFn x := by
  let s : List ℕ := (List.range n).filter fun i =>
    if h : i < n then x ⟨i, h⟩ else false
  have hpw : s.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hbd : ∀ i ∈ s, i < n := fun i hi => List.mem_range.mp (List.mem_filter.mp hi).1
  have hmem : ∀ i : Fin n, i.val ∈ s ↔ x i = true := fun i => by
    simp [s, i.isLt]
  have hind : indicatorBits n s = List.ofFn x := by
    apply List.ext_getElem (by simp [indicatorBits_length])
    intro i hi hi'
    have hin : i < n := by simpa [indicatorBits_length] using hi
    rw [indicatorBits_getElem hin, List.getElem_ofFn]
    exact Bool.eq_iff_iff.mpr (by simpa using hmem ⟨i, hin⟩)
  have hlen : s.length = k := by
    have hnd : s.Nodup := hpw.imp fun h => h.ne
    have hcard : s.toFinset.card = (Finset.univ.filter fun i : Fin n => x i = true).card := by
      refine Finset.card_bij (fun i hi => ⟨i, hbd i (List.mem_toFinset.mp hi)⟩) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem _).mp (List.mem_toFinset.mp hi)⟩
      · intro i₁ _ i₂ _ h; exact congrArg Fin.val h
      · intro i hi
        exact ⟨i.val, List.mem_toFinset.mpr ((hmem i).mpr (Finset.mem_filter.mp hi).2), rfl⟩
    rw [← List.toFinset_card_of_nodup hnd, hcard, hw]
  exact ⟨s, (incTuples_spec k n s).mpr ⟨hlen, hpw, hbd⟩, hind⟩

/-- Membership characterization of `hammingLayerObstruction`: `(x, b)` appears iff `x` has length
`n` and Hamming weight `c` (when `b = false`) or `c + 1` (when `b = true`). -/
theorem mem_hammingLayerObstruction {c n : ℕ} {x : List Bool} {b : Bool} :
    (x, b) ∈ hammingLayerObstruction c n ↔
      x.length = n ∧ x.count true = if b then c + 1 else c := by
  constructor
  · intro hmem
    simp only [hammingLayerObstruction, List.mem_append, List.mem_map, Prod.mk.injEq] at hmem
    rcases hmem with ⟨s, hs, rfl, rfl⟩ | ⟨s, hs, rfl, rfl⟩
    · obtain ⟨hlen, hpw, hbd⟩ := (incTuples_spec c n s).mp hs
      exact ⟨indicatorBits_length n s, by rw [indicatorBits_count_true hpw hbd, hlen]; rfl⟩
    · obtain ⟨hlen, hpw, hbd⟩ := (incTuples_spec (c + 1) n s).mp hs
      exact ⟨indicatorBits_length n s, by rw [indicatorBits_count_true hpw hbd, hlen]; rfl⟩
  · rintro ⟨hxlen, hcnt⟩
    let y : BitString n := fun i => x[i.val]'(hxlen ▸ i.isLt)
    have hof : List.ofFn y = x := List.ext_getElem (by simp [hxlen]) fun i hi _ => by
      simp [y]
    have hw : (Finset.univ.filter fun i : Fin n => y i = true).card = x.count true := by
      rw [← hof, List.count_eq_countP, List.countP_eq_length_filter]
      have hof_map : List.ofFn y = (List.finRange n).map y := List.ofFn_eq_map
      rw [hof_map, List.filter_map, List.length_map]
      have hnd : ((List.finRange n).filter ((· == true) ∘ y)).Nodup :=
        (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1
      ext i
      simp
    cases b
    · obtain ⟨s, hs, hind⟩ := mem_incTuples_of_weight y (by simpa using hw.trans hcnt)
      simp only [hammingLayerObstruction, List.mem_append, List.mem_map]
      exact Or.inl ⟨s, hs, by rw [hind, hof]⟩
    · obtain ⟨s, hs, hind⟩ := mem_incTuples_of_weight y (by simpa using hw.trans hcnt)
      simp only [hammingLayerObstruction, List.mem_append, List.mem_map]
      exact Or.inr ⟨s, hs, by rw [hind, hof]⟩

/-- **Khrapchenko lower bound on `hammingLayerObstruction c n`**: every De Morgan formula
consistent with `hammingLayerObstruction c n` has leaf size at least `(c + 1) * (n - c)`, so
`hammingLayerObstruction c n` is a formula obstruction against leaf size `S < (c + 1) * (n - c)`
[Khrapchenko1971b]. -/
theorem isFormulaObstruction_hammingLayerObstruction {c n S : ℕ}
    (hS : S < (c + 1) * (n - c)) :
    IsFormulaObstruction n S (hammingLayerObstruction c n) := by
  have hcn : c + 1 ≤ n := by
    rcases Nat.lt_or_ge n (c + 1) with hlt | hge
    · simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ hlt)] at hS
    · exact hge
  refine ⟨isValid_hammingLayerObstruction c n, fun f hf hag => ?_⟩
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq f
  have hA : ∀ a ∈ BitString.weightLayer n (c + 1), F.eval interpretation a = true := fun a ha => by
    rw [hF]
    obtain ⟨s, hs, hind⟩ := mem_incTuples_of_weight a (BitString.mem_weightLayer.mp ha)
    exact hag a true (by
      simp only [hammingLayerObstruction, List.mem_append, List.mem_map]
      exact Or.inr ⟨s, hs, by rw [hind]⟩)
  have hB : ∀ b ∈ BitString.weightLayer n c, F.eval interpretation b = false := fun b hb => by
    rw [hF]
    obtain ⟨s, hs, hind⟩ := mem_incTuples_of_weight b (BitString.mem_weightLayer.mp hb)
    exact hag b false (by
      simp only [hammingLayerObstruction, List.mem_append, List.mem_map]
      exact Or.inl ⟨s, hs, by rw [hind]⟩)
  have hlb : (n - c) * (c + 1) ≤ F.leafSize :=
    F.mul_le_leafSize (A := BitString.weightLayer n (c + 1)) (B := BitString.weightLayer n c)
      hA hB (BitString.weightLayer_nonempty hcn)
      (fun _ => le_card_neighbors_weight_pred) (fun _ => le_card_neighbors_weight_succ)
  rw [mul_comm] at hlb
  omega

/-- Enumerating strictly increasing `k`-tuples `< n` is computable in polynomial time. -/
theorem computableInPolyTime_incTuples : ∀ k : ℕ,
    ComputableInPolyTime (incTuples k) encUnary (encList (encList encUnary))
  | 0 => ComputableInPolyTime.const [[]]
  | k + 1 => by
      have ih := computableInPolyTime_incTuples k
      have htest : ComputableInPolyTime
          (fun p : (ℕ × List ℕ) × ℕ => p.1.2.all fun j => decide (j < p.2))
          (encProd (encProd encUnary (encList encUnary)) encUnary) encBool := by
        polytime
      have hfilt : ComputableInPolyTime
          (fun p : ℕ × List ℕ =>
            (List.range p.1).filter fun i => p.2.all fun j => decide (j < i))
          (encProd encUnary (encList encUnary)) (encList encUnary) :=
        ComputableInPolyTime.filterWithInput (by polytime) htest
      have hinner : ComputableInPolyTime
          (fun p : ℕ × List ℕ =>
            ((List.range p.1).filter fun i => p.2.all fun j => decide (j < i)).map
              fun i => p.2 ++ [i])
          (encProd encUnary (encList encUnary)) (encList (encList encUnary)) :=
        ComputableInPolyTime.mapWithInput hfilt (by polytime)
      exact ComputableInPolyTime.flatMapWithInput ih hinner

/-- Constructing the `n`-bit indicator vector of an index list is computable in polynomial
time. -/
theorem computableInPolyTime_indicatorBits :
    ComputableInPolyTime (fun p : ℕ × List ℕ => indicatorBits p.1 p.2)
      (encProd encUnary (encList encUnary)) encBits := by
  polytime [indicatorBits]

/-- For each constant `c : ℕ`, `hammingLayerObstruction c` is computable in polynomial time. -/
theorem computableInPolyTime_hammingLayerObstruction (c : ℕ) :
    ComputableInPolyTime (hammingLayerObstruction c) encUnary encObstruction := by
  have hmap (k : ℕ) (b : Bool) : ComputableInPolyTime
      (fun n : ℕ => (incTuples k n).map fun s => (indicatorBits n s, b))
      encUnary encObstruction := by
    have hind := computableInPolyTime_indicatorBits
    exact ComputableInPolyTime.mapWithInput (computableInPolyTime_incTuples k) (by polytime)
  unfold hammingLayerObstruction
  have hc0 := hmap c false
  have hc1 := hmap (c + 1) true
  polytime

/-- **Unconditional linear explicit obstruction for De Morgan formulas**: for every constant
`c : ℕ`, `hammingLayerObstruction c` is a polynomial-time explicit obstruction against `c * n`-leaf
De Morgan formulas. -/
theorem exists_explicitFormulaObstructionAE_linear (c : ℕ) :
    HasExplicitFormulaObstructionAE (fun n => c * n) := by
  refine ⟨hammingLayerObstruction c, computableInPolyTime_hammingLayerObstruction c, ?_⟩
  · refine eventually_atTop.mpr ⟨(c + 1) * c + 1, fun n hn => ?_⟩
    refine isFormulaObstruction_hammingLayerObstruction ?_
    have hcn : c ≤ n := by nlinarith
    zify [hcn]
    nlinarith

/-- Unit vector bit list of length `n` with a single `true` at position `i`. -/
private def unitBitList (n i : ℕ) : List Bool :=
  (List.range n).map fun j => decide (j = i)

/-- Unconditional `OR`-sensitivity obstruction generator: lists `(0 ^ n, false)` together with
`(e_i, true)` for every `i < n`. -/
@[expose] def orSensitivityObstruction (n : ℕ) : List (List Bool × Bool) :=
  (List.replicate n false, false) ::
    (List.range n).map fun i => ((List.range n).map fun j => decide (j = i), true)

private theorem orSensitivityObstruction_eq (n : ℕ) :
    orSensitivityObstruction n =
      (List.replicate n false, false) :: (List.range n).map fun i => (unitBitList n i, true) := rfl

/-- **Unconditional essential-input circuit obstruction**: `orSensitivityObstruction n` is a valid
circuit obstruction against every gate-count bound `S` with `S + 1 < n`. -/
theorem isCircuitObstruction_orSensitivityObstruction {n S : ℕ} (hS : S + 1 < n) :
    IsCircuitObstruction n S (orSensitivityObstruction n) := by
  have hunit_len : ∀ i, (unitBitList n i).length = n := fun i => by simp [unitBitList]
  have hvalid : IsValidObstructionTable n (orSensitivityObstruction n) := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [orSensitivityObstruction_eq, List.mem_cons, List.mem_map] at hp
      rcases hp with rfl | ⟨i, _, rfl⟩
      · exact List.length_replicate
      · exact hunit_len i
    · simp only [orSensitivityObstruction_eq, List.map_cons, List.map_map, Function.comp_def,
        List.nodup_cons, List.mem_map]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, heq⟩
        have hin := List.mem_range.mp hi
        have h := congrArg (fun l => l.getD i false) heq
        rw [List.getD_eq_getElem _ _ (by rw [hunit_len]; exact hin),
          List.getD_eq_getElem _ _ (by simp [hin]), List.getElem_replicate] at h
        simp only [unitBitList, List.getElem_map, List.getElem_range, decide_true] at h
        exact Bool.noConfusion h
      · refine List.nodup_range.map_on fun i₁ hi₁ i₂ hi₂ heq => ?_
        have hin₁ := List.mem_range.mp hi₁
        have h := congrArg (fun l => l.getD i₁ false) heq
        have hlen₁ : i₁ < (unitBitList n i₁).length := by
          rw [hunit_len]
          exact hin₁
        have hlen₂ : i₁ < (unitBitList n i₂).length := by
          rw [hunit_len]
          exact hin₁
        rw [List.getD_eq_getElem _ _ hlen₁, List.getD_eq_getElem _ _ hlen₂] at h
        simp only [unitBitList, List.getElem_map, List.getElem_range, decide_true] at h
        exact decide_eq_true_eq.mp h.symm
  refine ⟨hvalid, fun f hf hag => ?_⟩
  obtain ⟨C, hC, hCsize⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single f)
  have hfan : C.FanInAtMost 2 := by
    change C.program.FanInAtMost 2
    have hall : ∀ {g : ℕ} (p : Program signature n g), p.FanInAtMost 2 := by
      intro g p
      induction p with
      | empty => trivial
      | gate p line ih => exact ⟨ih, arity_le_two line.op⟩
    exact hall C.program
  have hess : ∀ k : Fin n, EssentialAt (single f) k := by
    intro k
    refine ⟨fun _ => false, fun i => decide (i = k), fun j hj => ?_, ?_⟩
    · simp [hj]
    · intro heq
      have h0 := hag (fun _ => false) false (by
        simp only [orSensitivityObstruction_eq, List.mem_cons]
        exact Or.inl (by
          refine Prod.ext ?_ rfl
          apply List.ext_getElem (by simp)
          intro i hi _
          simp))
      have hk := hag (fun i : Fin n => decide (i = k)) true (by
        simp only [orSensitivityObstruction_eq, List.mem_cons, List.mem_map, List.mem_range]
        refine Or.inr ⟨k.val, k.isLt, Prod.ext ?_ rfl⟩
        apply List.ext_getElem (by simp [unitBitList])
        intro i hi _
        simp [unitBitList, Fin.ext_iff])
      have h0' := congrFun heq 0
      simp only [single_apply, h0, hk] at h0'
      exact Bool.false_ne_true h0'
  have hlb := C.essential_le_size (selected := Finset.univ) hC (fun k _ => hess k) hfan
  simp only [Finset.card_univ, Fintype.card_fin] at hlb
  omega

/-- **Unconditional sublinear explicit obstruction for Boolean circuits**:
`orSensitivityObstruction` is a polynomial-time explicit obstruction against `(n - 2)`-gate
Boolean circuits. -/
theorem exists_explicitCircuitObstructionAE_sublinear :
    HasExplicitCircuitObstructionAE (fun n => n - 2) := by
  refine ⟨orSensitivityObstruction, ?_, ?_⟩
  · have hunit : ComputableInPolyTime (fun p : ℕ × ℕ => unitBitList p.1 p.2)
        (encProd encUnary encUnary) encBits := by
      polytime [unitBitList]
    have htail : ComputableInPolyTime
        (fun n : ℕ => (List.range n).map fun i => (unitBitList n i, true))
        encUnary encObstruction :=
      ComputableInPolyTime.mapWithInput (by polytime) (by polytime)
    change ComputableInPolyTime
      (fun n : ℕ =>
        (List.replicate n false, false) :: (List.range n).map fun i => (unitBitList n i, true))
      encUnary encObstruction
    polytime
  · exact eventually_atTop.mpr ⟨2, fun n hn =>
      isCircuitObstruction_orSensitivityObstruction (S := n - 2) (by omega)⟩

/-! ### Sharp threshold equivalences (`E ⊄ Formula[2 ^ o(n)]` and `E ⊄ SIZE[2 ^ o(n)]`) -/

/-- The padded hash-lookup predicate on `(y, pad)`: parses `(nBits, qBits, αBits, zBits)` of
widths `(b, W * b, W * b, W * b)` where `b = y.length / (1 + 3 * W)`, evaluates `A n` (with
`n = boundedBinaryValue pad nBits`), and returns the label of the first table entry hashing to
`zBits` under `polyHashMod (qBits ++ [true]) αBits`. -/
private def hashLookupPred (A : ℕ → List (List Bool × Bool)) (W : ℕ)
    (p : List Bool × ℕ) : Bool :=
  let y := p.1
  let pad := p.2
  let b := y.length / (1 + 3 * W)
  let k := W * b
  let n := boundedBinaryValue pad (y.take b)
  let q := (y.drop b).take k ++ [true]
  let α := (y.drop (b + k)).take k
  let z := (y.drop (b + 2 * k)).take k
  (((A n).find? fun e => decide (polyHashMod q α e.1 = z)).getD ([], false)).2

/-- The language in `E` associated to an obstruction generator `A` and hash-width multiplier `W`. -/
private def hashLookupLang (A : ℕ → List (List Bool × Bool)) (W : ℕ) : Language Bool :=
  {y : List Bool | hashLookupPred A W (y, 2 ^ y.length) = true}

/-- Hash lookup query parameters for `hashLookupLang_mem_E`: modulus, point, and target hash. -/
private structure HashLookupPar where
  modulus : List Bool
  point : List Bool
  target : List Bool

private enc_structure encHashLookupPar : HashLookupPar where
  modulus : encBits,
  point : encBits,
  target : encBits

private theorem hashLookupLang_mem_E {A : ℕ → List (List Bool × Bool)}
    (hA : ComputableInPolyTime A encUnary encObstruction) (W : ℕ) :
    hashLookupLang A W ∈ E encBits := by
  refine setOf_mem_E_of_computableInPolyTime_pad (Ψ := hashLookupPred A W) ?_
  unfold hashLookupPred
  have htest : ComputableInPolyTime
      (fun r : HashLookupPar × (List Bool × Bool) =>
        decide (polyHashMod r.1.modulus r.1.point r.2.1 = r.1.target))
      (encProd encHashLookupPar (encProd encBits encBool)) encBool := by
    have hargs : ComputableInPolyTime
        (fun r : HashLookupPar × (List Bool × Bool) =>
          PolyHashIn.mk r.1.modulus r.1.point r.2.1)
        (encProd encHashLookupPar (encProd encBits encBool)) encPolyHashIn := by polytime
    exact ComputableInPolyTime.decide_eq' (computableInPolyTime_polyHashMod_in.comp hargs)
      (by polytime)
  have hpar : ComputableInPolyTime
      (fun p : List Bool × ℕ =>
        HashLookupPar.mk
          (((p.1.drop (p.1.length / (1 + 3 * W))).take (W * (p.1.length / (1 + 3 * W)))) ++ [true])
          ((p.1.drop (p.1.length / (1 + 3 * W) + W * (p.1.length / (1 + 3 * W)))).take
            (W * (p.1.length / (1 + 3 * W))))
          ((p.1.drop (p.1.length / (1 + 3 * W) + 2 * (W * (p.1.length / (1 + 3 * W))))).take
            (W * (p.1.length / (1 + 3 * W)))))
      (encProd encBits encUnary) encHashLookupPar := by
    polytime
  have hn : ComputableInPolyTime
      (fun p : List Bool × ℕ => boundedBinaryValue p.2 (p.1.take (p.1.length / (1 + 3 * W))))
      (encProd encBits encUnary) encUnary := by
    polytime
  have hfind := ComputableInPolyTime.findWith htest hpar (hA.comp hn)
  polytime

/-- Embedding a `k`-bit hash value into an `m`-bit input to `hashLookupLang A W` by fixing the
prefix `pref` of length `b + 2 * k` and trailing `false` padding. -/
private def embedHashInput {k m : ℕ} (pref : List Bool) (z : BitString k) : BitString m :=
  fun j =>
    if h1 : j.val < pref.length then pref[j.val]
    else if h2 : j.val < pref.length + k then z ⟨j.val - pref.length, by omega⟩
    else false

private theorem list_ofFn_embedHashInput {k m : ℕ} (pref : List Bool) (hpos : pref.length + k ≤ m)
    (z : BitString k) :
    List.ofFn (embedHashInput (m := m) pref z) =
      pref ++ List.ofFn z ++ List.replicate (m - (pref.length + k)) false := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hi'
    rw [List.getElem_ofFn]
    dsimp only [embedHashInput]
    split_ifs with h1 h2
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left h1]
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega),
        List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]

private theorem hashLookupPred_embedHashInput_eq {A : ℕ → List (List Bool × Bool)} {W n b m : ℕ}
    (hb : b = m / (1 + 3 * W)) (hn : n < 2 ^ b)
    {qBits : List Bool} (hq_eq : BinaryField.modulusBits (W * b) = qBits ++ [true])
    (hq_len : qBits.length = W * b) (α : BitString (W * b))
    (hpos : (binaryWord b n ++ qBits ++ List.ofFn α).length + W * b ≤ m)
    (z : BitString (W * b)) :
    hashLookupPred A W
        (List.ofFn (embedHashInput (m := m) (binaryWord b n ++ qBits ++ List.ofFn α) z),
          2 ^ (List.ofFn (embedHashInput (m := m)
            (binaryWord b n ++ qBits ++ List.ofFn α) z)).length) =
      (((A n).find? fun e =>
        decide (polyHashMod (BinaryField.modulusBits (W * b)) (List.ofFn α) e.1 = List.ofFn z)).getD
        ([], false)).2 := by
  let k := W * b
  let pref := binaryWord b n ++ qBits ++ List.ofFn α
  have hpos' : pref.length + k ≤ m := hpos
  have hpref_len : pref.length = b + 2 * k := by
    simp only [pref, List.length_append, length_binaryWord hn, hq_len, List.length_ofFn]; omega
  have hhlen : (List.ofFn z).length = k := List.length_ofFn
  let word := pref ++ List.ofFn z ++ List.replicate (m - (pref.length + k)) false
  have hword_len : word.length = m := by
    simp only [word, List.length_append, hhlen, List.length_replicate]; omega
  have htake_b : word.take b = binaryWord b n := by
    simp only [word, pref, List.append_assoc]
    rw [List.take_append_of_le_length (by rw [length_binaryWord hn]),
      List.take_of_length_le (by rw [length_binaryWord hn])]
  have hdrop_q : (word.drop b).take k = qBits := by
    simp only [word, pref, List.append_assoc]
    rw [List.drop_append_of_le_length (by rw [length_binaryWord hn]),
      List.drop_of_length_le (by rw [length_binaryWord hn]), List.nil_append,
      List.take_append_of_le_length (by rw [hq_len]), List.take_of_length_le (by rw [hq_len])]
  have hdrop_α : (word.drop (b + k)).take k = List.ofFn α := by
    simp only [word, pref, List.append_assoc]
    have hlen1 : (binaryWord b n ++ qBits).length = b + k := by
      rw [List.length_append, length_binaryWord hn, hq_len]
    rw [← List.append_assoc (binaryWord b n) qBits,
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, List.take_append_of_le_length (by simp [k]),
      List.take_of_length_le (by simp [k])]
  have hdrop_z : (word.drop (b + 2 * k)).take k = List.ofFn z := by
    simp only [word, List.append_assoc]
    rw [List.drop_append_of_le_length (by rw [hpref_len]),
      List.drop_of_length_le (by rw [hpref_len]), List.nil_append,
      List.take_append_of_le_length (by rw [hhlen]), List.take_of_length_le (by rw [hhlen])]
  have hbn : boundedBinaryValue (2 ^ m) (binaryWord b n) = n := by
    have hbm : b ≤ m := by omega
    rw [boundedBinaryValue_eq, binaryValue_binaryWord, Nat.min_eq_right]
    exact hn.le.trans (Nat.pow_le_pow_right (by decide) hbm)
  rw [list_ofFn_embedHashInput _ hpos]
  change hashLookupPred A W (word, 2 ^ word.length) = _
  dsimp only [hashLookupPred]
  rw [hword_len, ← hb]
  change (((A (boundedBinaryValue (2 ^ m) (word.take b))).find? fun e =>
      decide (polyHashMod ((word.drop b).take k ++ [true])
        ((word.drop (b + k)).take k) e.1 = (word.drop (b + 2 * k)).take k)).getD ([], false)).2 = _
  rw [htake_b, hbn, hdrop_q, ← hq_eq, hdrop_α, hdrop_z]

private theorem complexity_bounds_embedHashInput {m k : ℕ} (L : Language Bool)
    (pref : List Bool) :
    let g : BooleanFunction k := fun z => L.slice m (embedHashInput (m := m) pref z)
    formulaSize g ≤ formulaSize (L.slice m) ∧
    complexity interpretation (single g) ≤ complexity interpretation (single (L.slice m)) + 2 := by
  intro g
  constructor
  · obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq (L.slice m)
    let H : Fin m → Formula signature k := fun j =>
      if h1 : j.val < pref.length then Formula.const pref[j.val]
      else if h2 : j.val < pref.length + k then Formula.input ⟨j.val - pref.length, by omega⟩
      else Formula.const false
    have hHleaf : ∀ j : Fin m, (H j).leafSize ≤ 1 := fun j => by
      dsimp only [H]
      split_ifs <;> simp
    refine (formulaSize_le (F := F.bind H) fun z => ?_).trans
      ((Formula.leafSize_bind_le hHleaf F).trans hFL.le)
    rw [Formula.eval_bind, hF]
    congr 1
    funext j
    dsimp only [H, embedHashInput]
    split_ifs <;> simp
  · let ρ : Fin m → Fin k ⊕ Bool := fun j =>
      if h1 : j.val < pref.length then .inr pref[j.val]
      else if h2 : j.val < pref.length + k then .inl ⟨j.val - pref.length, by omega⟩
      else .inr false
    have hsub : g = (L.slice m) ∘ substitute ρ := by
      funext z
      dsimp only [g, Function.comp_apply]
      congr 1
      funext j
      dsimp only [embedHashInput, substitute, ρ]
      split_ifs <;> rfl
    rw [hsub]
    exact complexity_substitute_le ρ (L.slice m)

/-- Hardwiring `pref` and trailing zeros into `hashLookupLang A W` recovers every entry of `A n`
whenever `polyHashMod` is injective on the keys of `A n`. -/
private theorem exists_agrees_compressed {A : ℕ → List (List Bool × Bool)} {W n b m : ℕ}
    (hW : 0 < W) (hb : b = m / (1 + 3 * W)) (hb0 : 0 < b) (hn : n < 2 ^ b)
    (hvalid : IsValidObstructionTable n (A n))
    (hcard : n * (A n).length * (A n).length < 2 ^ (W * b)) :
    ∃ (g : BooleanFunction (W * b)) (masks : Fin (W * b) → Fin n → Bool),
      AgreesWithTable (fun x => g (fun i => xorMask (masks i) x)) (A n) ∧
      formulaSize g ≤ formulaSize ((hashLookupLang A W).slice m) ∧
      complexity interpretation (single g) ≤
        complexity interpretation (single ((hashLookupLang A W).slice m)) + 2 := by
  classical
  set k := W * b
  have hk0 : k ≠ 0 := Nat.mul_ne_zero hW.ne' hb0.ne'
  let S : Finset (BitString n) :=
    ((A n).attach.map fun ⟨p, hp⟩ =>
      fun i : Fin n => p.1[i.val]'(by rw [hvalid.1 p hp]; exact i.isLt)).toFinset
  have hScard : S.card ≤ (A n).length := (List.toFinset_card_le _).trans (by simp)
  have hcardS : n * S.card * S.card < 2 ^ k :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left n hScard) hScard).trans_lt hcard
  obtain ⟨α, hα_inj⟩ := exists_injective_polyHashMod S hcardS
  obtain ⟨qBits, hq_eq, hq_len⟩ := BinaryField.exists_modulusBits_eq hk0
  let pref : List Bool := binaryWord b n ++ qBits ++ List.ofFn α
  have hpos : pref.length + k ≤ m := by
    have hpref_len : pref.length = b + 2 * k := by
      simp only [pref, List.length_append, length_binaryWord hn, hq_len, List.length_ofFn]; omega
    have hm_ge : (1 + 3 * W) * b ≤ m := by rw [hb]; exact Nat.mul_div_le m (1 + 3 * W)
    have : b + 2 * k + k = (1 + 3 * W) * b := by dsimp [k]; ring
    omega
  choose masks hmasks using fun i : Fin k => polyHashMod_eq_xorMask (n := n) (List.ofFn α) i
  obtain ⟨hfg, hcg⟩ := complexity_bounds_embedHashInput (m := m) (k := k) (hashLookupLang A W) pref
  refine ⟨fun z => (hashLookupLang A W).slice m (embedHashInput (m := m) pref z), masks,
    ?_, hfg, hcg⟩
  intro x v hxv
  let hvec : List Bool := polyHashMod (BinaryField.modulusBits k) (List.ofFn α) (List.ofFn x)
  have hhlen : hvec.length = k := by
    simpa [hvec, BinaryField.length_modulusBits hk0] using
      length_polyHashMod (BinaryField.modulusBits k) (List.ofFn α) (List.ofFn x)
  have hofFn : List.ofFn (fun i : Fin k => xorMask (masks i) x) = hvec := by
    apply List.ext_getElem (by simp [hhlen])
    intro i hi hi'
    rw [List.getElem_ofFn, ← hmasks ⟨i, by simpa using hi⟩ x, List.getD_eq_getElem _ _ hi']
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
  change hashLookupPred A W
      (List.ofFn (embedHashInput (m := m) pref fun i => xorMask (masks i) x),
        2 ^ (List.ofFn (embedHashInput (m := m) pref fun i => xorMask (masks i) x)).length) = true ↔
    v = true
  rw [hashLookupPred_embedHashInput_eq hb hn hq_eq hq_len α hpos, hofFn]
  have hex : ∃ e ∈ A n,
      decide (polyHashMod (BinaryField.modulusBits k) (List.ofFn α) e.1 = hvec) = true :=
    ⟨(List.ofFn x, v), hxv, by simp [hvec]⟩
  cases hfind : (A n).find? fun e =>
      decide (polyHashMod (BinaryField.modulusBits k) (List.ofFn α) e.1 = hvec) with
  | none =>
    rcases hex with ⟨e, he, hdec⟩
    exact absurd (List.find?_eq_none.mp hfind e he) (by simp [hdec])
  | some e =>
    have he_mem : e ∈ A n := List.mem_of_find?_eq_some hfind
    have he_eq : polyHashMod (BinaryField.modulusBits k) (List.ofFn α) e.1 = hvec :=
      of_decide_eq_true (List.find?_eq_some_iff_append.mp hfind).1
    have he_len : e.1.length = n := hvalid.1 e he_mem
    let x' : BitString n := fun i => e.1[i.val]'(by rw [he_len]; exact i.isLt)
    have hx'_ofFn : List.ofFn x' = e.1 :=
      List.ext_getElem (by simp [he_len]) fun _ _ _ => by simp [x']
    have hx_memS : x ∈ S := by
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨⟨(List.ofFn x, v), hxv⟩, List.mem_attach _ _, by funext i; simp⟩
    have hx'_memS : x' ∈ S := by
      rw [List.mem_toFinset, List.mem_map]; exact ⟨⟨e, he_mem⟩, List.mem_attach _ _, rfl⟩
    have hxx' : x' = x := hα_inj x' hx'_memS x hx_memS (by rw [hx'_ofFn, he_eq])
    have hv_eq : e.2 = v :=
      hvalid.consistent (by rw [← hxx', hx'_ofFn]; exact he_mem) hxv
    simp [hv_eq]

/-- Asymptotic helper: for any `C > 0` and `δ > 0`, `C ≤ (n : ℝ) ^ δ` for all large `n`. -/
private theorem eventually_le_rpow_of_pos (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C ≤ (n : ℝ) ^ δ := by
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  exact (tendsto_atTop.mp htend C)

/-- Helper: `log₂ n` is eventually bounded by `n ^ δ` for any `δ > 0`. -/
private theorem eventually_mul_log_le_rpow (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, C * ((Nat.log 2 n : ℝ) + 1) ≤ (n : ℝ) ^ δ := by
  have h := eventually_mul_add_one_pow_lt_pow (max C 1) 1 (r := (2 : ℝ) ^ δ)
    (Real.one_lt_rpow (by norm_num) hδ)
  rw [eventually_atTop] at h ⊢
  obtain ⟨M, hM⟩ := h
  refine ⟨2 ^ (M + 1), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by
    have : 1 ≤ 2 ^ (M + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have hlog_ge : M + 1 ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hn
  have h1 := hM (Nat.log 2 n) (by omega)
  simp only [pow_one] at h1
  have hpow : ((2 : ℝ) ^ δ) ^ Nat.log 2 n ≤ (n : ℝ) ^ δ := by
    real_log [show (2 : ℝ) ^ Nat.log 2 n ≤ n by exact_mod_cast Nat.pow_log_le_self 2 (by omega)]
  have hC : C * ((Nat.log 2 n : ℝ) + 1) ≤ max C 1 * ((Nat.log 2 n : ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
  exact hC.trans (h1.le.trans hpow)

/-- Surjectivity of `n ↦ Nat.log 2 (n ^ D)` on all sufficiently large `m`: for `D ≥ 1` and
`m ≥ Nat.log 2 ((2 * D) ^ D) + 1`, there exists `n > 2 * D` with `Nat.log 2 (n ^ D) = m` and
`m ≤ n` (for sufficiently large `m`). -/
private theorem exists_nat_log_pow_eq {D : ℕ} (hD : 1 ≤ D) {m : ℕ}
    (hm : Nat.log 2 ((2 * D) ^ D) + 1 ≤ m) :
    ∃ n : ℕ, 2 * D < n ∧ Nat.log 2 (n ^ D) = m := by
  classical
  have hDne : D ≠ 0 := by omega
  have hex : ∃ n : ℕ, 2 ^ m ≤ n ^ D := ⟨2 ^ m, Nat.le_self_pow hDne _⟩
  let n := Nat.find hex
  have hn_ge : 2 ^ m ≤ n ^ D := Nat.find_spec hex
  have h2D_lt : (2 * D) ^ D < 2 ^ m := by
    have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ((2 * D) ^ D)
    exact hlt.trans_le (Nat.pow_le_pow_right (by decide) hm)
  have hn_gt : 2 * D < n := by
    by_contra hle
    have hpow := Nat.pow_le_pow_left (not_lt.mp hle) D
    omega
  have hpred_lt : (n - 1) ^ D < 2 ^ m := Nat.lt_of_not_ge (Nat.find_min hex (by omega))
  have hstep : n ^ D < 2 * (n - 1) ^ D := by
    set a := n - 1
    have ha : 2 * D ≤ a := by omega
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
    have hrat : ((a + 1 : ℝ) / a) ^ D < 2 := by
      have h1 : (a + 1 : ℝ) / a = 1 + 1 / (a : ℝ) := by field_simp
      rw [h1]
      have h2 : (1 + 1 / (a : ℝ)) ^ D ≤ Real.exp ((D : ℝ) / a) :=
        (Real.one_add_pow_le_exp (by positivity) D).trans_eq (by rw [mul_one_div])
      exact h2.trans_lt (by
        real_log [show (2 * D : ℝ) ≤ a by exact_mod_cast ha,
          show Real.exp 1 < (4 : ℝ) by linarith [Real.exp_one_lt_d9]])
    have hmul : ((a + 1 : ℝ) ^ D) < 2 * (a : ℝ) ^ D := by
      rw [div_pow, div_lt_iff₀ (pow_pos ha_pos D)] at hrat
      exact hrat
    have hn_eq : n = a + 1 := by omega
    rw [hn_eq]
    exact_mod_cast hmul
  have hn_lt : n ^ D < 2 ^ (m + 1) := by
    rw [pow_succ']
    omega
  refine ⟨n, hn_gt, ?_⟩
  exact Nat.log_eq_of_pow_le_of_lt_pow hn_ge hn_lt

/-- Polynomial-time truth-table obstruction generator for `L ∈ E encBits`: on input `1 ^ n`,
enumerates all `2 ^ m` strings of length `m = min n (Nat.log 2 (n ^ D))` and pads each with zeros
to length `n`, pairing it with `indicator L z`. -/
private noncomputable def truthTableObstruction (L : Language Bool) (D n : ℕ) :
    List (List Bool × Bool) :=
  let m := min n (Nat.log 2 (n ^ D))
  (enumList m).map fun z => (z ++ List.replicate (n - m) false, indicator L (z.take m))

private theorem isValid_truthTableObstruction (L : Language Bool) (D n : ℕ) :
    IsValidObstructionTable n (truthTableObstruction L D n) := by
  set m := min n (Nat.log 2 (n ^ D))
  have hm : m ≤ n := Nat.min_le_left _ _
  refine ⟨?_, ?_⟩
  · intro p hp
    simp only [truthTableObstruction, List.mem_map] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    simp only [List.length_append, length_of_mem_enumList hz, List.length_replicate]
    omega
  · simp only [truthTableObstruction, List.map_map, Function.comp_def]
    have hnd : (enumList m).Nodup := by
      rw [enumList_eq_ofFn]
      exact (List.nodup_ofFn).mpr fun i j h => (equivFin m).symm.injective (List.ofFn_inj.mp h)
    exact hnd.map fun z₁ z₂ h => List.append_inj_left' h rfl

private theorem computableInPolyTime_truthTableObstruction {L : Language Bool}
    (hL : L ∈ E encBits) (D : ℕ) :
    ComputableInPolyTime (truthTableObstruction L D) encUnary encObstruction := by
  obtain ⟨c, hc⟩ := mem_E_iff.mp hL
  have hindO := computableInO_indicator_of_mem_DTIME hc
  have hm_poly : ComputableInPolyTime (fun n : ℕ => min n (Nat.log 2 (n ^ D)))
      encUnary encUnary :=
    ComputableInPolyTime.unary_min.comp
      (ComputableInPolyTime.id'.prod
        (ComputableInPolyTime.unary_log_two.comp (ComputableInPolyTime.unary_pow D)))
  have h2m_poly : PolyBounded (fun n : ℕ => (encUnary n).length)
      (fun n => 2 ^ min n (Nat.log 2 (n ^ D))) := by
    growth_poly
  have henum : ComputableInPolyTime
      (fun n : ℕ => enumList (min n (Nat.log 2 (n ^ D)))) encUnary (encList encBits) :=
    ComputableInPolyTime.bitsEnumList_of_polyBounded hm_poly h2m_poly
  have htake_poly : ComputableInPolyTime
      (fun p : ℕ × List Bool => p.2.take (min p.1 (Nat.log 2 (p.1 ^ D))))
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.snd encUnary encBits)
      (hm_poly.comp (ComputableInPolyTime.fst encUnary encBits))
  have heval_poly : ComputableInPolyTime
      (fun p : ℕ × List Bool => indicator L (p.2.take (min p.1 (Nat.log 2 (p.1 ^ D)))))
      (encProd encUnary encBits) encBool := by
    obtain ⟨T₁, S₁, hT₁, hS₁, htakeO⟩ := htake_poly.exists_computableInO
    have hcompO := ComputableInOWithOutput.comp' hindO htakeO
    refine hcompO.computableInPolyTime ?_ ?_
    · simp only [encBits_apply]
      growth_poly [List.length_take_le]
    · simp only [encBits_apply]
      growth_poly [List.length_take_le]
  have hpad_poly : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        p.2 ++ List.replicate (p.1 - min p.1 (Nat.log 2 (p.1 ^ D))) false)
      (encProd encUnary encBits) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd encUnary encBits)
      ((ComputableInPolyTime.bitsReplicate false).comp
        (ComputableInPolyTime.unary_sub'
          (ComputableInPolyTime.fst encUnary encBits)
          (hm_poly.comp (ComputableInPolyTime.fst encUnary encBits))))
  exact ComputableInPolyTime.mapWith (hpad_poly.prod heval_poly) ComputableInPolyTime.id' henum

private theorem slice_eq_of_agrees_truthTable {L : Language Bool} {D n : ℕ}
    {f : BooleanFunction n} (hag : AgreesWithTable f (truthTableObstruction L D n))
    (u : BitString (min n (Nat.log 2 (n ^ D)))) :
    L.slice (min n (Nat.log 2 (n ^ D))) u =
      f (fun i => if h : i.val < min n (Nat.log 2 (n ^ D)) then u ⟨i.val, h⟩ else false) := by
  let m := min n (Nat.log 2 (n ^ D))
  have hm : m ≤ n := Nat.min_le_left _ _
  let x : BitString n := fun i => if h : i.val < m then u ⟨i.val, h⟩ else false
  have hx_list : List.ofFn x = List.ofFn u ++ List.replicate (n - m) false := by
    apply List.ext_getElem (by simp; omega)
    intro i hi _
    rw [List.getElem_ofFn]; dsimp only [x]
    split_ifs with hlt
    · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
  have hmem : (List.ofFn x, indicator L (List.ofFn u)) ∈ truthTableObstruction L D n := by
    simp only [truthTableObstruction, List.mem_map]
    refine ⟨List.ofFn u, mem_enumList.mpr (by simp), Prod.ext hx_list.symm ?_⟩
    exact congrArg (indicator L) (List.take_of_length_le (by simp))
  change L.slice m u = f x
  rw [hag x (indicator L (List.ofFn u)) hmem, Bool.eq_iff_iff, Language.slice_eq_true_iff]
  exact indicator_eq_iff (A := (L : Set (List Bool))) |>.mp rfl (List.ofFn u)

private theorem formulaSize_slice_le_of_agrees_truthTable {L : Language Bool} {D n : ℕ}
    {f : BooleanFunction n} (hag : AgreesWithTable f (truthTableObstruction L D n)) :
    formulaSize (L.slice (min n (Nat.log 2 (n ^ D)))) ≤ formulaSize f := by
  set m := min n (Nat.log 2 (n ^ D))
  obtain ⟨F, hF, hFL⟩ := exists_computes_leafSize_eq f
  let H : Fin n → Formula signature m := fun i =>
    if h : i.val < m then Formula.input ⟨i.val, h⟩ else Formula.const false
  have hHleaf : ∀ i : Fin n, (H i).leafSize ≤ 1 := fun i => by
    dsimp only [H]; split_ifs <;> simp
  refine (formulaSize_le (F := F.bind H) fun u => ?_).trans
    ((Formula.leafSize_bind_le hHleaf F).trans hFL.le)
  rw [Formula.eval_bind, hF, slice_eq_of_agrees_truthTable hag]
  congr 1; funext i; dsimp only [H]; split_ifs <;> simp

private theorem complexity_slice_le_of_agrees_truthTable {L : Language Bool} {D n : ℕ}
    {f : BooleanFunction n} (hag : AgreesWithTable f (truthTableObstruction L D n)) :
    complexity interpretation (single (L.slice (min n (Nat.log 2 (n ^ D))))) ≤
      complexity interpretation (single f) + 2 := by
  set m := min n (Nat.log 2 (n ^ D))
  let ρ : Fin n → Fin m ⊕ Bool := fun i =>
    if h : i.val < m then .inl ⟨i.val, h⟩ else .inr false
  have hsub : L.slice m = f ∘ substitute ρ := by
    funext u; rw [Function.comp_apply, slice_eq_of_agrees_truthTable hag]
    congr 1; funext i; dsimp only [substitute, ρ]; split_ifs <;> rfl
  rw [hsub]
  exact complexity_substitute_le ρ f

/-- Helper: given a generator `A` and parameters `W, c, d` bounding `|A n| ≤ c * (n + 1) ^ d`,
for all sufficiently large `n`, `n * (A n).length * (A n).length < 2 ^ (W * (Nat.log 2 n + 1))`. -/
private theorem eventually_hash_budget_ok {A : ℕ → List (List Bool × Bool)}
    (hA : ComputableInPolyTime A encUnary encObstruction) :
    ∃ W > 0, ∀ᶠ n : ℕ in atTop,
      n * (A n).length * (A n).length < 2 ^ (W * (Nat.log 2 n + 1)) := by
  obtain ⟨c, d, hcd⟩ := hA.polyBounded_length.exists_le
  refine ⟨2 * d + 4, by omega, eventually_atTop.mpr ⟨max c 2, fun n hn => ?_⟩⟩
  set b := Nat.log 2 n + 1
  have hn1 : 1 ≤ n := by omega
  have hlt_n : n < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) n
  have hle_n1 : n + 1 ≤ 2 ^ b := hlt_n
  have hle_c : c ≤ 2 ^ b := (le_max_left c 2).trans (hn.trans hlt_n.le)
  have hAlen : (A n).length ≤ c * (n + 1) ^ d := by
    have h1 := SizedListEncoding.length_le (encA := encProd encBits encBool)
      (encL := encList (encProd encBits encBool)) (A n)
    have h2 := hcd n
    simp only [encUnary_apply, List.length_replicate] at h2
    exact h1.trans h2
  have hA_pow : (A n).length ≤ 2 ^ ((d + 1) * b) := by
    calc
      (A n).length ≤ c * (n + 1) ^ d := hAlen
      _ ≤ 2 ^ b * (2 ^ b) ^ d := Nat.mul_le_mul hle_c (Nat.pow_le_pow_left hle_n1 d)
      _ = 2 ^ (b + b * d) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ ((d + 1) * b) := by ring_nf
  have hpos : 0 < 2 ^ ((d + 1) * b) := Nat.pow_pos (by decide)
  have h1 : n * (A n).length < 2 ^ b * 2 ^ ((d + 1) * b) := by
    calc
      n * (A n).length ≤ n * 2 ^ ((d + 1) * b) := Nat.mul_le_mul_left n hA_pow
      _ < 2 ^ b * 2 ^ ((d + 1) * b) := Nat.mul_lt_mul_of_pos_right hlt_n hpos
  calc
    n * (A n).length * (A n).length
        ≤ n * (A n).length * 2 ^ ((d + 1) * b) := Nat.mul_le_mul_left _ hA_pow
    _ < (2 ^ b * 2 ^ ((d + 1) * b)) * 2 ^ ((d + 1) * b) := Nat.mul_lt_mul_of_pos_right h1 hpos
    _ = 2 ^ ((2 * d + 3) * b) := by rw [← pow_add, ← pow_add]; ring_nf
    _ ≤ 2 ^ ((2 * d + 4) * b) :=
        Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right b (by omega))

/-- Algebraic helper combining the linear hashing cost and the subexponential lookup cost into
`n ^ (1 + ε)` for circuits. -/
private theorem circuit_rpow_combine {n : ℕ} {ε c : ℝ} (hn2 : 2 ≤ n) (hε : 0 < ε) (hc : 1 ≤ c)
    {W b : ℕ} (hb : (b : ℝ) = (Nat.log 2 n : ℝ) + 1)
    (hlog : (10 * (W : ℝ)) * ((Nat.log 2 n : ℝ) + 1) ≤ (n : ℝ) ^ ε)
    (hpow : (4 : ℝ) * c ^ (ε / 2) ≤ (n : ℝ) ^ (ε / 2))
    {val : ℝ} (hval : val ≤ (c * (n : ℝ)) ^ (ε / 2)) :
    ((W * b) * (4 * n + 1) : ℝ) + val + 2 ≤ (n : ℝ) ^ (1 + ε) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have h4n1 : (4 * (n : ℝ) + 1) ≤ 5 * (n : ℝ) := by cast_linarith [hn2]
  have hlin : ((W * b) * (4 * n + 1) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 + ε) := by
    calc
      ((W * b) * (4 * n + 1) : ℝ) = (W : ℝ) * ((Nat.log 2 n : ℝ) + 1) * (4 * (n : ℝ) + 1) := by
        rw [hb]
      _ ≤ (W : ℝ) * ((Nat.log 2 n : ℝ) + 1) * (5 * (n : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) * ((10 * (W : ℝ)) * ((Nat.log 2 n : ℝ) + 1)) * (n : ℝ) := by ring
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ ε * (n : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ (1 + ε) := by real_log
  have hge1 : (1 : ℝ) ≤ (c * (n : ℝ)) ^ (ε / 2) :=
    Real.one_le_rpow (by cast_nlinarith [hn2, hc]) (by linarith)
  have h2le : (2 : ℝ) ≤ (c * (n : ℝ)) ^ (ε / 2) * (n : ℝ) := by cast_nlinarith [hn2, hge1]
  have h1 : (c * (n : ℝ)) ^ (ε / 2) ≤ (c * (n : ℝ)) ^ (ε / 2) * (n : ℝ) := by
    have hrnn : (0 : ℝ) ≤ (c * (n : ℝ)) ^ (ε / 2) := by positivity
    cast_nlinarith [hn2, hrnn]
  have hrest : val + 2 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 + ε) :=
    (by linarith : val + 2 ≤ 2 * ((c * (n : ℝ)) ^ (ε / 2) * (n : ℝ))).trans (by real_log [hpow])
  linarith

private theorem formula_rpow_combine {n fsize : ℕ} {ε c : ℝ} (hn2 : 2 ≤ n)
    (hc : 0 < c) (hdom : (4 : ℝ) * c ^ (ε / 2) ≤ (n : ℝ) ^ (ε / 2))
    (hf : (fsize : ℝ) ≤ (c * (n : ℝ)) ^ (ε / 2)) :
    (fsize : ℝ) * (4 * (n : ℝ) ^ 2) ≤ (n : ℝ) ^ (2 + ε) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  exact (mul_le_mul_of_nonneg_right hf (by positivity)).trans (by real_log [hdom])

private theorem circuit_superlin_step {n W b cval : ℕ} {ε c : ℝ} (hn2 : 2 ≤ n) (hε : 0 < ε)
    (hc : 1 ≤ c) (hb : b = Nat.log 2 n + 1)
    (hlog : (10 * (W : ℝ)) * ((Nat.log 2 n : ℝ) + 1) ≤ (n : ℝ) ^ ε)
    (hpow : (4 : ℝ) * c ^ (ε / 2) ≤ (n : ℝ) ^ (ε / 2))
    (hle : (cval : ℝ) ≤ (c * (n : ℝ)) ^ (ε / 2))
    {g : BooleanFunction (W * b)} (masks : Fin (W * b) → Fin n → Bool)
    (hcg : complexity interpretation (single g) ≤ cval + 2) :
    complexity interpretation (single fun x => g (fun i => xorMask (masks i) x)) ≤
      ⌊(n : ℝ) ^ (1 + ε)⌋₊ := by
  have hf_le : complexity interpretation (single fun x => g (fun i => xorMask (masks i) x)) ≤
      (W * b) * (4 * n + 1) + cval + 2 := by
    simpa only [add_assoc] using
      (complexity_comp_xorMasks_le g masks).trans (Nat.add_le_add_left hcg _)
  have hb_r : (b : ℝ) = (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hb
  exact Nat.le_floor ((by exact_mod_cast hf_le :
    (complexity interpretation (single _) : ℝ) ≤ _).trans
    (circuit_rpow_combine hn2 hε hc hb_r hlog hpow hle))

private theorem two_rpow_io_le {W n : ℕ} {ε : ℝ} (hε : 0 < ε) (hn2 : 2 ≤ n) :
    let stride : ℕ := 1 + 3 * W
    let δ : ℝ := ε / (2 * (stride : ℝ))
    let b : ℕ := Nat.log 2 n + 1
    (2 : ℝ) ^ (δ * ((stride * b : ℕ) : ℝ)) ≤ (2 * (n : ℝ)) ^ (ε / 2) := by
  intro stride δ b
  have hstride_pos : (0 : ℝ) < stride := by positivity
  have h2b_le : (2 : ℝ) ^ b ≤ 2 * (n : ℝ) := by
    have hnat : 2 ^ b ≤ 2 * n := by
      dsimp [b]; rw [pow_succ']
      exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
    exact_mod_cast hnat
  real_log [δ, h2b_le]

private theorem two_rpow_ae_le {W m : ℕ} {ε : ℝ} (hε : 0 < ε) (hb1 : 1 ≤ m / (1 + 3 * W)) :
    let stride : ℕ := 1 + 3 * W
    let δ : ℝ := ε / (2 * (stride : ℝ))
    let n : ℕ := 2 ^ (m / stride - 1)
    (2 : ℝ) ^ (δ * (m : ℝ)) ≤ (4 * (n : ℝ)) ^ (ε / 2) := by
  intro stride δ n
  set b := m / stride
  have hstride_pos : (0 : ℝ) < stride := by positivity
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hm_le : m ≤ stride * (b + 1) := by
    have hmul : stride * (b + 1) = stride * b + stride := by ring
    have hmod : m % stride < stride := Nat.mod_lt m (by omega)
    have hdm : m = stride * b + m % stride := (Nat.div_add_mod m stride).symm
    omega
  have h2b1_le : (2 : ℝ) ^ (b + 1) ≤ 4 * (n : ℝ) := by
    have hnat : 2 ^ (b + 1) = 4 * n := by
      dsimp only [n]
      rw [show b + 1 = (b - 1) + 2 by omega, pow_add]; ring
    exact_mod_cast hnat.le
  have hn_pos : (0 : ℝ) < n := by dsimp only [n]; positivity
  real_log [δ, show (m : ℝ) ≤ (stride : ℝ) * ((b + 1 : ℕ) : ℝ) by exact_mod_cast hm_le, h2b1_le]

private theorem E_hard_io_of_obstruction {ε : ℝ} (hε : 0 < ε)
    {size : ∀ {k}, BooleanFunction k → ℕ} {S : ℕ → ℕ}
    {A : ℕ → List (List Bool × Bool)} (hA : ComputableInPolyTime A encUnary encObstruction)
    (hio : ∃ᶠ n : ℕ in atTop,
      IsValidObstructionTable n (A n) ∧ ∀ f : BooleanFunction n, size f ≤ S n →
        ¬ AgreesWithTable f (A n))
    (hstep : ∀ {W : ℕ}, 0 < W →
      ∀ᶠ n : ℕ in atTop, ∀ (g : BooleanFunction (W * (Nat.log 2 n + 1)))
        (masks : Fin (W * (Nat.log 2 n + 1)) → Fin n → Bool),
        (size ((hashLookupLang A W).slice ((1 + 3 * W) * (Nat.log 2 n + 1))) : ℝ) ≤
          (2 * (n : ℝ)) ^ (ε / 2) →
        formulaSize g ≤ formulaSize ((hashLookupLang A W).slice ((1 + 3 * W) * (Nat.log 2 n + 1))) →
        complexity interpretation (single g) ≤
          complexity interpretation
            (single ((hashLookupLang A W).slice ((1 + 3 * W) * (Nat.log 2 n + 1)))) + 2 →
        size (fun x => g (fun i => xorMask (masks i) x)) ≤ S n) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m) := by
  obtain ⟨W, hW, hbud⟩ := eventually_hash_budget_ok hA
  refine ⟨hashLookupLang A W, hashLookupLang_mem_E hA W,
    ε / (2 * ((1 + 3 * W : ℕ) : ℝ)), div_pos hε (by positivity), ?_⟩
  rw [Filter.frequently_atTop] at hio ⊢
  intro M
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((eventually_ge_atTop 2).and (hbud.and (hstep hW)))
  obtain ⟨n, hn_ge, hvalid, hobs⟩ := hio (max N₀ (2 ^ M))
  obtain ⟨hn2, hcard, hst⟩ := hN₀ n (le_trans (le_max_left _ _) hn_ge)
  set b := Nat.log 2 n + 1
  set m := (1 + 3 * W) * b
  have hm_ge : M ≤ m := by
    have hMlog : M ≤ Nat.log 2 n :=
      (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (le_trans (le_max_right _ _) hn_ge)
    exact hMlog.trans ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left b (by omega)))
  refine ⟨m, hm_ge, ?_⟩
  by_contra hle; push Not at hle
  obtain ⟨g, masks, hag, hfg, hcg⟩ := exists_agrees_compressed (A := A) (W := W) hW
    (Nat.mul_div_cancel_left b (by omega)).symm (Nat.succ_pos _)
    (Nat.lt_pow_succ_log_self (by decide) n) hvalid hcard
  exact hobs _ (hst g masks (hle.trans (two_rpow_io_le hε hn2)) hfg hcg) hag

private theorem E_hard_ae_of_obstruction {ε : ℝ} (hε : 0 < ε)
    {size : ∀ {k}, BooleanFunction k → ℕ} {S : ℕ → ℕ}
    {A : ℕ → List (List Bool × Bool)} (hA : ComputableInPolyTime A encUnary encObstruction)
    (hae : ∀ᶠ n : ℕ in atTop,
      IsValidObstructionTable n (A n) ∧ ∀ f : BooleanFunction n, size f ≤ S n →
        ¬ AgreesWithTable f (A n))
    (hstep : ∀ {W : ℕ}, 0 < W →
      ∀ᶠ n : ℕ in atTop, ∀ (m b : ℕ), b = m / (1 + 3 * W) → b = Nat.log 2 n + 1 →
        ∀ (g : BooleanFunction (W * b)) (masks : Fin (W * b) → Fin n → Bool),
          (size ((hashLookupLang A W).slice m) : ℝ) ≤ (4 * (n : ℝ)) ^ (ε / 2) →
          formulaSize g ≤ formulaSize ((hashLookupLang A W).slice m) →
          complexity interpretation (single g) ≤
            complexity interpretation (single ((hashLookupLang A W).slice m)) + 2 →
          size (fun x => g (fun i => xorMask (masks i) x)) ≤ S n) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m) := by
  obtain ⟨W, hW, hbud⟩ := eventually_hash_budget_ok hA
  refine ⟨hashLookupLang A W, hashLookupLang_mem_E hA W,
    ε / (2 * ((1 + 3 * W : ℕ) : ℝ)), div_pos hε (by positivity), ?_⟩
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp ((eventually_ge_atTop 2).and (hae.and (hbud.and (hstep hW))))
  rw [Filter.eventually_atTop]
  refine ⟨(1 + 3 * W) * (N₀ + 2), fun m hm => ?_⟩
  set b := m / (1 + 3 * W)
  have hb_ge : N₀ + 2 ≤ b := (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hm)
  set n := 2 ^ (b - 1)
  have hn_ge : N₀ ≤ n := by have : b - 1 < 2 ^ (b - 1) := Nat.lt_two_pow_self; omega
  obtain ⟨_, ⟨hvalid, hobs⟩, hcard, hst⟩ := hN₀ n hn_ge
  have hb_log : b = Nat.log 2 n + 1 := by rw [Nat.log_pow (by decide) (b - 1)]; omega
  have hcard' : n * (A n).length * (A n).length < 2 ^ (W * b) := hb_log.symm ▸ hcard
  have hn_lt : n < 2 ^ b := Nat.pow_lt_pow_right (by decide) (by omega)
  have hb0 : 0 < b := by omega
  have hb1 : 1 ≤ m / (1 + 3 * W) := by omega
  by_contra hle; push Not at hle
  obtain ⟨g, masks, hag, hfg, hcg⟩ :=
    exists_agrees_compressed (A := A) (W := W) hW rfl hb0 hn_lt hvalid hcard'
  exact hobs _ (hst m b rfl hb_log g masks (hle.trans (two_rpow_ae_le hε hb1)) hfg hcg) hag

/-- **Formula sharp-threshold reduction (i.o.):** an infinitely-often polynomial-time explicit
obstruction against `n ^ (2 + ε)`-leaf De Morgan formulas implies `E ⊄ Formula[2 ^ o(n)]`
[ChenJinWilliams2020]. -/
private theorem E_formula_hard_io_of_superquad {ε : ℝ} (hε : 0 < ε)
    (h : HasExplicitFormulaObstructionIO fun n => ⌊(n : ℝ) ^ (2 + ε)⌋₊) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m) := by
  obtain ⟨A, hA, hio⟩ := h
  refine E_hard_io_of_obstruction hε hA hio fun {W} _ => ?_
  filter_upwards [eventually_ge_atTop 2,
    eventually_le_rpow_of_pos ((4 : ℝ) * (2 : ℝ) ^ (ε / 2)) (by linarith : (0 : ℝ) < ε / 2)] with
      n hn2 hdom g masks hle hfg _
  have hf_le := (formulaSize_comp_le g (fun i => xorMask (masks i))
    fun i => formulaSize_xorMask_le _).trans (Nat.mul_le_mul_right _ hfg)
  exact Nat.le_floor ((by exact_mod_cast hf_le : (formulaSize _ : ℝ) ≤ _).trans
    (formula_rpow_combine hn2 (by norm_num) hdom hle))

/-- **Formula sharp-threshold reduction (a.e.):** an almost-everywhere polynomial-time explicit
obstruction against `n ^ (2 + ε)`-leaf De Morgan formulas implies `E ⊄ i.o.-Formula[2 ^ o(n)]`
[ChenJinWilliams2020]. -/
private theorem E_formula_hard_ae_of_superquad {ε : ℝ} (hε : 0 < ε)
    (h : HasExplicitFormulaObstructionAE fun n => ⌊(n : ℝ) ^ (2 + ε)⌋₊) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m) := by
  obtain ⟨A, hA, hae⟩ := h
  refine E_hard_ae_of_obstruction hε hA hae fun {W} _ => ?_
  filter_upwards [eventually_ge_atTop 2,
    eventually_le_rpow_of_pos ((4 : ℝ) * (4 : ℝ) ^ (ε / 2)) (by linarith : (0 : ℝ) < ε / 2)] with
      n hn2 hdom m b _ _ g masks hle hfg _
  have hf_le := (formulaSize_comp_le g (fun i => xorMask (masks i))
    fun i => formulaSize_xorMask_le _).trans (Nat.mul_le_mul_right _ hfg)
  exact Nat.le_floor ((by exact_mod_cast hf_le : (formulaSize _ : ℝ) ≤ _).trans
    (formula_rpow_combine hn2 (by norm_num) hdom hle))

/-- **Circuit sharp-threshold reduction (i.o.):** an infinitely-often polynomial-time explicit
obstruction against `n ^ (1 + ε)`-gate Boolean circuits implies `E ⊄ SIZE[2 ^ o(n)]`
[ChenJinWilliams2020]. -/
private theorem E_circuit_hard_io_of_superlin {ε : ℝ} (hε : 0 < ε)
    (h : HasExplicitCircuitObstructionIO fun n => ⌊(n : ℝ) ^ (1 + ε)⌋₊) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ m : ℕ in atTop,
      (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m)) := by
  obtain ⟨A, hA, hio⟩ := h
  refine E_hard_io_of_obstruction (size := fun f => complexity interpretation (single f)) hε hA hio
    fun {W} _ => ?_
  filter_upwards [eventually_ge_atTop 2, eventually_mul_log_le_rpow (10 * (W : ℝ)) hε,
    eventually_le_rpow_of_pos ((4 : ℝ) * (2 : ℝ) ^ (ε / 2)) (by linarith : (0 : ℝ) < ε / 2)] with
      n hn2 hlog hpow g masks hle _ hcg
  exact circuit_superlin_step hn2 hε (c := 2) (by norm_num) rfl hlog hpow hle masks hcg

/-- **Circuit sharp-threshold reduction (a.e.):** an almost-everywhere polynomial-time explicit
obstruction against `n ^ (1 + ε)`-gate Boolean circuits implies `E ⊄ i.o.-SIZE[2 ^ o(n)]`
[ChenJinWilliams2020]. -/
private theorem E_circuit_hard_ae_of_superlin {ε : ℝ} (hε : 0 < ε)
    (h : HasExplicitCircuitObstructionAE fun n => ⌊(n : ℝ) ^ (1 + ε)⌋₊) :
    ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m)) := by
  obtain ⟨A, hA, hae⟩ := h
  refine E_hard_ae_of_obstruction (size := fun f => complexity interpretation (single f)) hε hA hae
    fun {W} _ => ?_
  filter_upwards [eventually_ge_atTop 2, eventually_mul_log_le_rpow (10 * (W : ℝ)) hε,
    eventually_le_rpow_of_pos ((4 : ℝ) * (4 : ℝ) ^ (ε / 2)) (by linarith : (0 : ℝ) < ε / 2)] with
      n hn2 hlog hpow m b _ hb g masks hle _ hcg
  exact circuit_superlin_step hn2 hε (c := 4) (by norm_num) hb hlog hpow hle masks hcg

/-- Helper: `Nat.log 2 (n ^ D) ≤ n` for all sufficiently large `n`. -/
private theorem eventually_log_pow_le_self (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, Nat.log 2 (n ^ D) ≤ n := by
  have h := eventually_mul_add_one_pow_lt_pow 1 D (r := (2 : ℝ)) (by norm_num)
  rw [eventually_atTop] at h ⊢
  obtain ⟨N₀, hN₀⟩ := h
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have h1 := hN₀ n (le_trans (le_max_left _ _) hn)
  simp only [one_mul] at h1
  have hnat : n ^ D < 2 ^ n := by
    have : ((n : ℝ) ^ D) < (2 : ℝ) ^ n := by
      calc
        (n : ℝ) ^ D ≤ ((n : ℝ) + 1) ^ D := by gcongr; linarith
        _ < (2 : ℝ) ^ n := h1
    exact_mod_cast this
  exact (Nat.log_lt_of_lt_pow (Nat.pow_pos (by omega)).ne' hnat).le

/-- Helper: for `D` with `(k + 1 : ℝ) ≤ δ * D`, `(n ^ k + 2 : ℝ) < 2 ^ (δ * log₂(n ^ D))`
for all sufficiently large `n`. -/
private theorem eventually_poly_add_two_lt_two_pow_log {δ : ℝ} (hδ : 0 < δ) {k D : ℕ}
    (hD : ((k + 1 : ℕ) : ℝ) ≤ δ * (D : ℝ)) :
    ∀ᶠ n : ℕ in atTop,
      ((n ^ k + 2 : ℕ) : ℝ) < (2 : ℝ) ^ (δ * (Nat.log 2 (n ^ D) : ℝ)) := by
  have hbig : ∀ᶠ n : ℕ in atTop, (3 : ℝ) * (2 : ℝ) ^ δ < (n : ℝ) := by
    rw [eventually_atTop]
    exact ⟨⌈(3 : ℝ) * (2 : ℝ) ^ δ⌉₊ + 1, fun n hn => by
      have h1 : (3 : ℝ) * (2 : ℝ) ^ δ ≤ ⌈(3 : ℝ) * (2 : ℝ) ^ δ⌉₊ := Nat.le_ceil _
      cast_linarith [h1, hn]⟩
  filter_upwards [eventually_ge_atTop 2, hbig] with n hn2 hgt
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpow_gt : (n : ℝ) ^ D < (2 : ℝ) ^ (Nat.log 2 (n ^ D) + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide) (n ^ D)
  have h4 : ((n ^ k + 2 : ℕ) : ℝ) ≤ 3 * (n : ℝ) ^ k := by
    push_cast
    have : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast (show 1 ≤ n by omega))
    linarith
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  exact h4.trans_lt (by real_log [hD, hgt, hpow_gt])

private theorem exists_truthTable_degree {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ((k + 1 : ℕ) : ℝ) ≤ δ * (D : ℝ) := by
  refine ⟨max 1 ⌈((k + 1 : ℕ) : ℝ) / δ⌉₊, le_max_left _ _, ?_⟩
  exact ((div_le_iff₀ hδ).mp ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _))).trans_eq
    (mul_comm _ _)

private theorem forall_poly_obstruction_io_of_E_hard {size : ∀ {k}, BooleanFunction k → ℕ}
    (hslice : ∀ {L : Language Bool} {D n : ℕ} {f : BooleanFunction n},
      AgreesWithTable f (truthTableObstruction L D n) →
      size (L.slice (min n (Nat.log 2 (n ^ D)))) ≤ size f + 2)
    (h : ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m)) (k : ℕ) :
    ∃ A : ℕ → List (List Bool × Bool), ComputableInPolyTime A encUnary encObstruction ∧
      ∃ᶠ n : ℕ in atTop, IsValidObstructionTable n (A n) ∧
        ∀ f : BooleanFunction n, size f ≤ n ^ k → ¬ AgreesWithTable f (A n) := by
  rcases h with ⟨L, hL, δ, hδ, hhard⟩
  obtain ⟨D, hD1, hDδ⟩ := exists_truthTable_degree hδ k
  refine ⟨truthTableObstruction L D, computableInPolyTime_truthTableObstruction hL D, ?_⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((eventually_log_pow_le_self D).and (eventually_poly_add_two_lt_two_pow_log hδ hDδ))
  rw [Filter.frequently_atTop] at hhard ⊢
  intro M
  let m₀ := max (Nat.log 2 ((2 * D) ^ D) + 1) (Nat.log 2 ((max M N₀) ^ D) + 1)
  obtain ⟨m, hm_ge, hm_hard⟩ := hhard m₀
  obtain ⟨n, _, hlog_eq⟩ := exists_nat_log_pow_eq hD1 (le_trans (le_max_left _ _) hm_ge)
  have hn_ge_max : max M N₀ ≤ n := by
    by_contra hlt
    have hlog_le := Nat.log_mono_right (b := 2) (Nat.pow_le_pow_left (le_of_not_ge hlt) D)
    have hge2 : Nat.log 2 ((max M N₀) ^ D) + 1 ≤ m := le_trans (le_max_right _ _) hm_ge
    omega
  obtain ⟨hlog_le_n, hpoly_lt⟩ := hN₀ n (le_trans (le_max_right _ _) hn_ge_max)
  refine ⟨n, le_trans (le_max_left _ _) hn_ge_max, isValid_truthTableObstruction L D n,
    fun f hf hag => ?_⟩
  have hsl := hslice hag
  rw [Nat.min_eq_right hlog_le_n, hlog_eq] at hsl
  rw [hlog_eq] at hpoly_lt
  have h1 : ((size f + 2 : ℕ) : ℝ) ≤ ((n ^ k + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hf 2
  have h2 : (size (L.slice m) : ℝ) ≤ ((size f + 2 : ℕ) : ℝ) := by exact_mod_cast hsl
  linarith

private theorem forall_poly_obstruction_ae_of_E_hard {size : ∀ {k}, BooleanFunction k → ℕ}
    (hslice : ∀ {L : Language Bool} {D n : ℕ} {f : BooleanFunction n},
      AgreesWithTable f (truthTableObstruction L D n) →
      size (L.slice (min n (Nat.log 2 (n ^ D)))) ≤ size f + 2)
    (h : ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < size (L.slice m)) (k : ℕ) :
    ∃ A : ℕ → List (List Bool × Bool), ComputableInPolyTime A encUnary encObstruction ∧
      ∀ᶠ n : ℕ in atTop, IsValidObstructionTable n (A n) ∧
        ∀ f : BooleanFunction n, size f ≤ n ^ k → ¬ AgreesWithTable f (A n) := by
  rcases h with ⟨L, hL, δ, hδ, hhard⟩
  obtain ⟨D, hD1, hDδ⟩ := exists_truthTable_degree hδ k
  refine ⟨truthTableObstruction L D, computableInPolyTime_truthTableObstruction hL D, ?_⟩
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hhard
  filter_upwards [eventually_ge_atTop (2 ^ M₀), eventually_log_pow_le_self D,
    eventually_poly_add_two_lt_two_pow_log hδ hDδ] with n hnM hlog_le_n hpoly_lt
  have hm_ge : M₀ ≤ Nat.log 2 (n ^ D) := by
    have hpos : 0 < n ^ D := Nat.pow_pos (lt_of_lt_of_le (Nat.pow_pos (by decide)) hnM)
    exact (Nat.le_log_iff_pow_le (by decide) hpos.ne').mpr
      (hnM.trans (Nat.le_self_pow (by omega) n))
  refine ⟨isValid_truthTableObstruction L D n, fun f hf hag => ?_⟩
  have hsl := hslice hag
  rw [Nat.min_eq_right hlog_le_n] at hsl
  have hhard_n := hM₀ (Nat.log 2 (n ^ D)) hm_ge
  have h1 : ((size f + 2 : ℕ) : ℝ) ≤ ((n ^ k + 2 : ℕ) : ℝ) := by
    exact_mod_cast Nat.add_le_add_right hf 2
  have h2 : (size (L.slice (Nat.log 2 (n ^ D))) : ℝ) ≤ ((size f + 2 : ℕ) : ℝ) := by
    exact_mod_cast hsl
  linarith

private theorem forall_poly_formula_io_of_E_hard
    (h : ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m)) :
    ∀ k : ℕ, HasExplicitFormulaObstructionIO fun n => n ^ k :=
  forall_poly_obstruction_io_of_E_hard
    (fun hag => (formulaSize_slice_le_of_agrees_truthTable hag).trans (by omega)) h

private theorem forall_poly_formula_ae_of_E_hard
    (h : ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m)) :
    ∀ k : ℕ, HasExplicitFormulaObstructionAE fun n => n ^ k :=
  forall_poly_obstruction_ae_of_E_hard
    (fun hag => (formulaSize_slice_le_of_agrees_truthTable hag).trans (by omega)) h

private theorem forall_poly_circuit_io_of_E_hard
    (h : ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ m : ℕ in atTop,
      (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m))) :
    ∀ k : ℕ, HasExplicitCircuitObstructionIO fun n => n ^ k :=
  forall_poly_obstruction_io_of_E_hard (size := fun f => complexity interpretation (single f))
    complexity_slice_le_of_agrees_truthTable h

private theorem forall_poly_circuit_ae_of_E_hard
    (h : ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
      (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m))) :
    ∀ k : ℕ, HasExplicitCircuitObstructionAE fun n => n ^ k :=
  forall_poly_obstruction_ae_of_E_hard (size := fun f => complexity interpretation (single f))
    complexity_slice_le_of_agrees_truthTable h

private theorem floor_rpow_two_add_one (n : ℕ) : ⌊(n : ℝ) ^ ((2 : ℝ) + 1)⌋₊ = n ^ 3 := by
  have h3 : (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) := by norm_num
  rw [h3, Real.rpow_natCast]
  exact_mod_cast Nat.floor_natCast (n ^ 3)

private theorem floor_rpow_one_add_one (n : ℕ) : ⌊(n : ℝ) ^ ((1 : ℝ) + 1)⌋₊ = n ^ 2 := by
  have h2 : (1 : ℝ) + 1 = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_natCast]
  exact_mod_cast Nat.floor_natCast (n ^ 2)

/-- **Formula sharp-threshold equivalence (i.o., part 1)** [ChenJinWilliams2020]:
an infinitely-often polynomial-time explicit obstruction against `n ^ (2 + ε)`-leaf De Morgan
formulas exists for some `ε > 0` if and only if one exists against `n ^ k`-leaf formulas for every
`k : ℕ`. -/
theorem exists_explicitFormulaObstructionIO_superquad_iff_forall_poly :
    (∃ ε : ℝ, 0 < ε ∧ HasExplicitFormulaObstructionIO fun n => ⌊(n : ℝ) ^ (2 + ε)⌋₊) ↔
      ∀ k : ℕ, HasExplicitFormulaObstructionIO fun n => n ^ k := by
  refine ⟨fun ⟨_, hε, hobs⟩ =>
    forall_poly_formula_io_of_E_hard (E_formula_hard_io_of_superquad hε hobs), fun hall => ?_⟩
  obtain ⟨A, hA, hio⟩ := hall 3
  exact ⟨1, by norm_num, A, hA, hio.mono fun n hobs => hobs.mono (floor_rpow_two_add_one n).le⟩

/-- **Formula sharp-threshold equivalence (i.o., part 2)** [ChenJinWilliams2020]:
polynomial-time infinitely-often explicit obstructions exist against `n ^ k`-leaf De Morgan
formulas for every `k : ℕ` if and only if `E ⊄ Formula[2 ^ o(n)]`. -/
theorem forall_poly_explicitFormulaObstructionIO_iff_E_hard :
    (∀ k : ℕ, HasExplicitFormulaObstructionIO fun n => n ^ k) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
        ∃ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m) := by
  refine ⟨fun hall => ?_, forall_poly_formula_io_of_E_hard⟩
  obtain ⟨A, hA, hio⟩ := hall 3
  exact E_formula_hard_io_of_superquad (by norm_num)
    ⟨A, hA, hio.mono fun n hobs => hobs.mono (floor_rpow_two_add_one n).le⟩

/-- **Formula sharp-threshold equivalence (a.e., part 1)** [ChenJinWilliams2020]:
an almost-everywhere polynomial-time explicit obstruction against `n ^ (2 + ε)`-leaf De Morgan
formulas exists for some `ε > 0` if and only if one exists against `n ^ k`-leaf formulas for every
`k : ℕ`. -/
theorem exists_explicitFormulaObstructionAE_superquad_iff_forall_poly :
    (∃ ε : ℝ, 0 < ε ∧ HasExplicitFormulaObstructionAE fun n => ⌊(n : ℝ) ^ (2 + ε)⌋₊) ↔
      ∀ k : ℕ, HasExplicitFormulaObstructionAE fun n => n ^ k := by
  refine ⟨fun ⟨_, hε, hobs⟩ =>
    forall_poly_formula_ae_of_E_hard (E_formula_hard_ae_of_superquad hε hobs), fun hall => ?_⟩
  obtain ⟨A, hA, hae⟩ := hall 3
  exact ⟨1, by norm_num, A, hA, hae.mono fun n hobs => hobs.mono (floor_rpow_two_add_one n).le⟩

/-- **Formula sharp-threshold equivalence (a.e., part 2)** [ChenJinWilliams2020]:
polynomial-time almost-everywhere explicit obstructions exist against `n ^ k`-leaf De Morgan
formulas for every `k : ℕ` if and only if `E ⊄ i.o.-Formula[2 ^ o(n)]`. -/
theorem forall_poly_explicitFormulaObstructionAE_iff_E_hard :
    (∀ k : ℕ, HasExplicitFormulaObstructionAE fun n => n ^ k) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧
        ∀ᶠ m : ℕ in atTop, (2 : ℝ) ^ (δ * (m : ℝ)) < formulaSize (L.slice m) := by
  refine ⟨fun hall => ?_, forall_poly_formula_ae_of_E_hard⟩
  obtain ⟨A, hA, hae⟩ := hall 3
  exact E_formula_hard_ae_of_superquad (by norm_num)
    ⟨A, hA, hae.mono fun n hobs => hobs.mono (floor_rpow_two_add_one n).le⟩

/-- **Circuit sharp-threshold equivalence (i.o., part 1)** [ChenJinWilliams2020]:
an infinitely-often polynomial-time explicit obstruction against `n ^ (1 + ε)`-gate Boolean circuits
exists for some `ε > 0` if and only if one exists against `n ^ k`-gate circuits for every
`k : ℕ`. -/
theorem exists_explicitCircuitObstructionIO_superlin_iff_forall_poly :
    (∃ ε : ℝ, 0 < ε ∧ HasExplicitCircuitObstructionIO fun n => ⌊(n : ℝ) ^ (1 + ε)⌋₊) ↔
      ∀ k : ℕ, HasExplicitCircuitObstructionIO fun n => n ^ k := by
  refine ⟨fun ⟨_, hε, hobs⟩ =>
    forall_poly_circuit_io_of_E_hard (E_circuit_hard_io_of_superlin hε hobs), fun hall => ?_⟩
  obtain ⟨A, hA, hio⟩ := hall 2
  exact ⟨1, by norm_num, A, hA, hio.mono fun n hobs => hobs.mono (floor_rpow_one_add_one n).le⟩

/-- **Circuit sharp-threshold equivalence (i.o., part 2)** [ChenJinWilliams2020]:
polynomial-time infinitely-often explicit obstructions exist against `n ^ k`-gate Boolean circuits
for every `k : ℕ` if and only if `E ⊄ SIZE[2 ^ o(n)]`. -/
theorem forall_poly_explicitCircuitObstructionIO_iff_E_hard :
    (∀ k : ℕ, HasExplicitCircuitObstructionIO fun n => n ^ k) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ m : ℕ in atTop,
        (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m)) := by
  refine ⟨fun hall => ?_, forall_poly_circuit_io_of_E_hard⟩
  obtain ⟨A, hA, hio⟩ := hall 2
  exact E_circuit_hard_io_of_superlin (by norm_num)
    ⟨A, hA, hio.mono fun n hobs => hobs.mono (floor_rpow_one_add_one n).le⟩

/-- **Circuit sharp-threshold equivalence (a.e., part 1)** [ChenJinWilliams2020]:
an almost-everywhere polynomial-time explicit obstruction against `n ^ (1 + ε)`-gate Boolean
circuits exists for some `ε > 0` if and only if one exists against `n ^ k`-gate circuits for every
`k : ℕ`. -/
theorem exists_explicitCircuitObstructionAE_superlin_iff_forall_poly :
    (∃ ε : ℝ, 0 < ε ∧ HasExplicitCircuitObstructionAE fun n => ⌊(n : ℝ) ^ (1 + ε)⌋₊) ↔
      ∀ k : ℕ, HasExplicitCircuitObstructionAE fun n => n ^ k := by
  refine ⟨fun ⟨_, hε, hobs⟩ =>
    forall_poly_circuit_ae_of_E_hard (E_circuit_hard_ae_of_superlin hε hobs), fun hall => ?_⟩
  obtain ⟨A, hA, hae⟩ := hall 2
  exact ⟨1, by norm_num, A, hA, hae.mono fun n hobs => hobs.mono (floor_rpow_one_add_one n).le⟩

/-- **Circuit sharp-threshold equivalence (a.e., part 2)** [ChenJinWilliams2020]:
polynomial-time almost-everywhere explicit obstructions exist against `n ^ k`-gate Boolean circuits
for every `k : ℕ` if and only if `E ⊄ i.o.-SIZE[2 ^ o(n)]`. -/
theorem forall_poly_explicitCircuitObstructionAE_iff_E_hard :
    (∀ k : ℕ, HasExplicitCircuitObstructionAE fun n => n ^ k) ↔
      ∃ L : Language Bool, L ∈ E encBits ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ m : ℕ in atTop,
        (2 : ℝ) ^ (δ * (m : ℝ)) < complexity interpretation (single (L.slice m)) := by
  refine ⟨fun hall => ?_, forall_poly_circuit_ae_of_E_hard⟩
  obtain ⟨A, hA, hae⟩ := hall 2
  exact E_circuit_hard_ae_of_superlin (by norm_num)
    ⟨A, hA, hae.mono fun n hobs => hobs.mono (floor_rpow_one_add_one n).le⟩

end Cslib.Complexity
