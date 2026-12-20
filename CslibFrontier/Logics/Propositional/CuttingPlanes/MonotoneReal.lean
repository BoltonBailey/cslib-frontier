/-
Copyright (c) 2026 Michael Amir, Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Alexey Cherepanov
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Foundations.Combinatorics.Sunflower
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Monotone.Clique.Negative
import CslibFrontier.Foundations.Data.Nat.Choose
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.NatLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polymorphic Monotone Ordered-Value Circuits and Sunflower Clique–Coloring Lower Bounds

Formalizes Pudlák's monotone real/ordered-value circuit model (`MonRealDAG`, Section 4 Definition 1
of [Pudlak1997]) parameterized over an arbitrary `[Preorder V]` / `[LinearOrder V]` and proves
unconditional exponential binary-gate lower bounds of order `2 ^ Ω((n / log² n) ^ (1 / 8))` on
Clique vs. Coloring via Erdős–Rado sunflower step-function approximation (after [Pudlak1997],
[Razborov1985]). This does **not** formalize Pudlák's sharper Alon–Boppana closure bound
`2 ^ Ω((n / log n) ^ (1 / 3))` ([Pudlak1997], Section 5 Theorem 6; tracked in #12269):

1. **Polymorphic monotone ordered-value circuits (`MonRealDAG`):** acyclic circuits on `n` Boolean
   inputs over any `[Preorder V]` supporting constants, monotone input wires (`v₀ ≤ v₁`), arbitrary
   monotone unary gates (`Monotone f`), and arbitrary coordinatewise-monotone binary gates, counting
   only binary gates in `MonRealDAG.binCount`. Because `V` ranges over any `[LinearOrder V]`, the
   same lower bound applies natively to `ℝ`, `ℚ`, `ℤ`, `WithBot ℤ`, and `Bool`.
2. **Step-function method of approximations:** each wire over `[LinearOrder V]` is approximated by a
   step function `max ({bot} ∪ {val s | s ∈ terms, Contains x s})` over vertex subsets `2 ≤ |s| ≤ w`
   whose uniform size slices have cardinality at most `Cslib.sunflowerBound p d`. Overflowing slices
   are reduced by plucking a `p`-petal sunflower (`Cslib.containsSunflower_of_forall_card_le`),
   removing only a minimum-valued petal `m` and merging `(K, val m)` so positive evaluation never
   drops while negative errors on multipartite graphs are bounded via
   `Cslib.Circuits.Monotone.Negative.card_sunflowerBad_le`.
3. **Sunflower Clique–Coloring lower bounds (`monRealDAG_clique_coloring_exp_lb`,
   `monRealDAG_clique_coloring_exp_lb_of_le`):** for every `t ≥ 1`, at `rpR t = 2 ^ t`,
   `rpK t = 4 * (rpR t) ^ 2 + 1`, and `rpN t = Θ(t ^ 2 * 2 ^ (8 * t))`, every
   `D : MonRealDAG (edgeCount (rpN t)) V` separating `rpK t`-cliques from `(rpK t - 1)`-colorable
   graphs satisfies `2 ^ (2 * rpR t) ≤ D.binCount`. For **every** vertex count `n ≥ rpN 1`,
   choosing the largest index `rpT n` with `rpN (rpT n) ≤ n` extends the `2 ^ (2 * rpR (rpT n))`
   bound to all sufficiently large `n` with `n < 737280 * (Nat.log 2 n + 2) ^ 2 * rpR (rpT n) ^ 8`,
   yielding `2 ^ Ω((n / log² n) ^ (1 / 8))` binary gates and ruling out every `PolynomiallyBounded`
   upper bound for all sufficiently large `n` (`eventually_lt_binCount_monRealDAG_cliqueColoring`).

## Main definitions

* `Cslib.Logic.PL.CuttingPlanes.MonRealGate`, `Cslib.Logic.PL.CuttingPlanes.MonRealDAG`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.binCount`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.evalWire`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.eval`: polymorphic monotone ordered-value circuits.
* `Cslib.Logic.PL.CuttingPlanes.MonRealPrefix`: growing circuits, including the empty prefix,
  with stable wire evaluation and an incremental binary-gate count.
* `Cslib.Logic.PL.CuttingPlanes.rpR`, `Cslib.Logic.PL.CuttingPlanes.rpK`,
  `Cslib.Logic.PL.CuttingPlanes.rpN`, `Cslib.Logic.PL.CuttingPlanes.rpT`: explicit sunflower
  Clique–Coloring parameter family and all-`n` index map.

## Main results

* `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.binCount_le_size`,
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG.eval_mono`: structural and monotonicity properties of
  `MonRealDAG`.
* `Cslib.Logic.PL.CuttingPlanes.monRealDAG_stepApprox_dichotomy`: general sunflower step-function
  dichotomy for `MonRealDAG` over any `[LinearOrder Val]` and abstract term lattice.
* `Cslib.Logic.PL.CuttingPlanes.monRealDAG_clique_coloring_exp_lb`,
  `Cslib.Logic.PL.CuttingPlanes.monRealDAG_clique_coloring_exp_lb_of_le`: sunflower-approximation
  `2 ^ Ω((n / log² n) ^ (1 / 8))` binary-gate lower bounds over any `[LinearOrder V]`, along
  `rpN t` (`t ≥ 1`) and for every vertex count `n ≥ rpN 1` (after [Pudlak1997], [Razborov1985];
  weaker in exponent than Pudlák's Alon–Boppana Theorem 6, tracked in #12269).
* `Cslib.Logic.PL.CuttingPlanes.monRealDAG_clique_coloring_log_lb`: logarithmic-clique
  `2 ^ (m ^ 3)` binary-gate lower bound at `k = 4 * m ^ 2 + 1`, `n = 2 ^ k` (`m ≥ 11`), separating
  `MonRealDAG`s from `poly(n)`-size circuits.
* `Cslib.Logic.PL.CuttingPlanes.eventually_lt_binCount_monRealDAG_cliqueColoring`,
  `Cslib.Logic.PL.CuttingPlanes.not_exists_polynomiallyBounded_monRealDAG_cliqueColoring`:
  every polynomially bounded function of `edgeCount n` is eventually strictly below `D.binCount`
  for all sufficiently large `n` (and in particular along `rpN t`).

## References

* [P. Erdős, R. Rado, *Intersection theorems for systems of sets*][ErdosRado1960]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
* [A. A. Razborov, *Lower bounds on the monotone complexity of some Boolean
  functions*][Razborov1985]
-/

namespace Cslib.Logic.PL.CuttingPlanes

open Cslib Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Clique
open Cslib.Circuits.Monotone Finset

/-! ### Polymorphic Monotone Ordered-Value Circuits (`MonRealDAG`) -/

/-- Single gate of a polymorphic monotone ordered-value circuit on `n` Boolean inputs at step `t`.
Arbitrary monotone unary gates (`unary`) and coordinatewise-monotone binary gates (`bin`) are
permitted. -/
public inductive MonRealGate (n : ℕ) (V : Type*) [Preorder V] (t : ℕ) : Type _ where
  | const (c : V)
  | var (e : Fin n) (v₀ v₁ : V) (hle : v₀ ≤ v₁)
  | unary (i : Fin t) (f : V → V) (hmono : Monotone f)
  | bin (i j : Fin t) (g : V → V → V)
      (hmono : ∀ ⦃a₁ a₂ b₁ b₂⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → g a₁ b₁ ≤ g a₂ b₂)

/-- Boolean test for whether a `MonRealGate` is a binary gate. -/
@[expose] public def MonRealGate.isBin {n : ℕ} {V : Type*} [Preorder V] {t : ℕ} :
    MonRealGate n V t → Bool
  | .bin _ _ _ _ => true
  | _ => false

/-- Acyclic polymorphic monotone ordered-value circuit (`MonRealDAG`) on `n` Boolean inputs over
`[Preorder V]` with `size ≥ 1` gates, evaluated at its final gate `size - 1`. -/
public structure MonRealDAG (n : ℕ) (V : Type*) [Preorder V] where
  /-- Total number of gates `size ≥ 1`. -/
  size : ℕ
  /-- Non-emptiness witness `0 < size`. -/
  hPos : 0 < size
  /-- Gate specification at each wire index `t : Fin size`. -/
  gates : (t : Fin size) → MonRealGate n V t.val

/-- Number of binary gates in `D : MonRealDAG n V` (constants, variables, and monotone unary gates
cost `0`). -/
@[expose] public def MonRealDAG.binCount {n : ℕ} {V : Type*} [Preorder V]
    (D : MonRealDAG n V) : ℕ :=
  (List.finRange D.size).countP fun t => (D.gates t).isBin

/-- The binary-gate count `D.binCount` of a `MonRealDAG` never exceeds its total gate count
`D.size`. -/
public theorem MonRealDAG.binCount_le_size {n : ℕ} {V : Type*} [Preorder V]
    (D : MonRealDAG n V) : D.binCount ≤ D.size :=
  List.countP_le_length.trans_eq List.length_finRange

private def evalGatesAux {n : ℕ} {V : Type*} [Preorder V] {size : ℕ}
    (gates : (t : Fin size) → MonRealGate n V t.val)
    (x : Fin n → Bool) (t : ℕ) (ht : t < size) : V :=
  match gates ⟨t, ht⟩ with
  | .const c => c
  | .var e v₀ v₁ _ => if x e then v₁ else v₀
  | .unary i f _ => f (evalGatesAux gates x i.val (Nat.lt_trans i.isLt ht))
  | .bin i j g _ =>
      g (evalGatesAux gates x i.val (Nat.lt_trans i.isLt ht))
        (evalGatesAux gates x j.val (Nat.lt_trans j.isLt ht))
termination_by t
decreasing_by
  all_goals first | exact i.isLt | exact j.isLt

/-- Value computed at wire `t : Fin D.size` of `D : MonRealDAG n V` on input `x : Fin n → Bool`. -/
public def MonRealDAG.evalWire {n : ℕ} {V : Type*} [Preorder V] (D : MonRealDAG n V)
    (x : Fin n → Bool) (t : Fin D.size) : V :=
  evalGatesAux D.gates x t.val t.isLt

/-- Wire evaluation at a `.const c` gate. -/
public theorem MonRealDAG.evalWire_const {n : ℕ} {V : Type*} [Preorder V]
    (D : MonRealDAG n V) (x : Fin n → Bool) (t : Fin D.size) (c : V)
    (h : D.gates t = .const c) :
    D.evalWire x t = c := by
  rw [MonRealDAG.evalWire, evalGatesAux]
  simp only [Fin.eta, h]

/-- Wire evaluation at a `.var e v₀ v₁ hle` gate. -/
public theorem MonRealDAG.evalWire_var {n : ℕ} {V : Type*} [Preorder V]
    (D : MonRealDAG n V) (x : Fin n → Bool) (t : Fin D.size)
    (e : Fin n) (v₀ v₁ : V) (hle : v₀ ≤ v₁) (h : D.gates t = .var e v₀ v₁ hle) :
    D.evalWire x t = if x e then v₁ else v₀ := by
  rw [MonRealDAG.evalWire, evalGatesAux]
  simp only [Fin.eta, h]

/-- Wire evaluation at a `.unary i f hm` gate. -/
public theorem MonRealDAG.evalWire_unary {n : ℕ} {V : Type*} [Preorder V]
    (D : MonRealDAG n V) (x : Fin n → Bool) (t : Fin D.size)
    (i : Fin t.val) (f : V → V) (hm : Monotone f) (h : D.gates t = .unary i f hm) :
    D.evalWire x t = f (D.evalWire x ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩) := by
  conv_lhs => rw [MonRealDAG.evalWire, evalGatesAux]
  simp only [Fin.eta, h, MonRealDAG.evalWire]

/-- Wire evaluation at a `.bin i j g hm` gate. -/
public theorem MonRealDAG.evalWire_bin {n : ℕ} {V : Type*} [Preorder V]
    (D : MonRealDAG n V) (x : Fin n → Bool) (t : Fin D.size)
    (i j : Fin t.val) (g : V → V → V)
    (hm : ∀ ⦃a₁ a₂ b₁ b₂⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → g a₁ b₁ ≤ g a₂ b₂)
    (h : D.gates t = .bin i j g hm) :
    D.evalWire x t =
      g (D.evalWire x ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩)
        (D.evalWire x ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩) := by
  conv_lhs => rw [MonRealDAG.evalWire, evalGatesAux]
  simp only [Fin.eta, h, MonRealDAG.evalWire]

/-- Output value of `D : MonRealDAG n V` on `x : Fin n → Bool`, read at wire `D.size - 1`. -/
@[expose] public def MonRealDAG.eval {n : ℕ} {V : Type*} [Preorder V] (D : MonRealDAG n V)
    (x : Fin n → Bool) : V :=
  D.evalWire x ⟨D.size - 1, Nat.sub_lt D.hPos Nat.zero_lt_one⟩

/-! ### Building monotone circuits one gate at a time -/

/-- A possibly empty sequence of gates, with no designated output yet. -/
public structure MonRealPrefix (n : ℕ) (V : Type*) [Preorder V] where
  /-- Number of gates already emitted. -/
  size : ℕ
  /-- Each gate reads only earlier wires. -/
  gates : (t : Fin size) → MonRealGate n V t.val

/-- Append one gate reading from the prefix. -/
@[expose] public def MonRealPrefix.snoc {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : MonRealGate n V P.size) :
    MonRealPrefix n V where
  size := P.size + 1
  gates t :=
    if ht : t.val < P.size then P.gates ⟨t.val, ht⟩
    else
      have hEq : P.size = t.val := by
        have := t.isLt
        omega
      hEq ▸ g

/-- Evaluate a previously emitted wire using the same evaluator as the final DAG. -/
public def MonRealPrefix.evalWire {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (x : Fin n → Bool) (t : ℕ) (ht : t < P.size) : V :=
  evalGatesAux P.gates x t ht

private theorem evalGatesAux_congr {n : ℕ} {V : Type*} [Preorder V] {s₁ s₂ : ℕ}
    {gates₁ : (t : Fin s₁) → MonRealGate n V t.val}
    {gates₂ : (t : Fin s₂) → MonRealGate n V t.val}
    (x : Fin n → Bool) {t : ℕ} (ht₁ : t < s₁) (ht₂ : t < s₂)
    (h : ∀ (i : ℕ) (h₁ : i < s₁) (h₂ : i < s₂), i ≤ t → gates₁ ⟨i, h₁⟩ = gates₂ ⟨i, h₂⟩) :
    evalGatesAux gates₁ x t ht₁ = evalGatesAux gates₂ x t ht₂ := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    rw [evalGatesAux, evalGatesAux, h t ht₁ ht₂ le_rfl]
    cases gates₂ ⟨t, ht₂⟩ with
    | const _ | var _ _ _ _ => rfl
    | unary i f _ =>
      exact congrArg f (ih i.val i.isLt _ _ fun k h₁ h₂ hk => h k h₁ h₂ (hk.trans i.isLt.le))
    | bin i j op _ =>
      exact congrArg₂ op
        (ih i.val i.isLt _ _ fun k h₁ h₂ hk => h k h₁ h₂ (hk.trans i.isLt.le))
        (ih j.val j.isLt _ _ fun k h₁ h₂ hk => h k h₁ h₂ (hk.trans j.isLt.le))

/-- Appending a gate preserves every earlier wire. -/
public theorem MonRealPrefix.evalWire_snoc_lt {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : MonRealGate n V P.size)
    (x : Fin n → Bool) (t : ℕ) (ht : t < P.size) :
    (P.snoc g).evalWire x t (Nat.lt_succ_of_lt ht) = P.evalWire x t ht :=
  evalGatesAux_congr x (Nat.lt_succ_of_lt ht) ht fun _ _ h₂ _ => dite_eq_left h₂

/-- The appended gate reads its operands in the original prefix. -/
public theorem MonRealPrefix.evalWire_snoc_last {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : MonRealGate n V P.size)
    (x : Fin n → Bool) :
    (P.snoc g).evalWire x P.size (Nat.lt_succ_self P.size) =
      match g with
      | .const c => c
      | .var e v₀ v₁ _ => if x e then v₁ else v₀
      | .unary i f _ => f (P.evalWire x i.val i.isLt)
      | .bin i j op _ => op (P.evalWire x i.val i.isLt) (P.evalWire x j.val j.isLt) := by
  have hsz : P.size < (P.snoc g).size := Nat.lt_succ_self P.size
  change evalGatesAux (P.snoc g).gates x P.size hsz = _
  rw [evalGatesAux, show (P.snoc g).gates ⟨P.size, hsz⟩ = g from dite_eq_right (Nat.lt_irrefl _)]
  cases g with
  | const _ | var _ _ _ _ => rfl
  | unary i f _ => exact congrArg f (P.evalWire_snoc_lt _ x i.val i.isLt)
  | bin i j op _ =>
    exact congrArg₂ op (P.evalWire_snoc_lt _ x i.val i.isLt) (P.evalWire_snoc_lt _ x j.val j.isLt)

/-- Truncate the prefix immediately after the selected output. -/
@[expose] public def MonRealPrefix.toDAG {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (out : ℕ) (hout : out < P.size) :
    MonRealDAG n V where
  size := out + 1
  hPos := Nat.zero_lt_succ out
  gates t := P.gates ⟨t.val, Nat.lt_of_lt_of_le t.isLt hout⟩

/-- The resulting circuit computes the chosen wire. -/
public theorem MonRealPrefix.eval_toDAG {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (out : ℕ) (hout : out < P.size) (x : Fin n → Bool) :
    (P.toDAG out hout).eval x = P.evalWire x out hout :=
  evalGatesAux_congr x (Nat.lt_succ_self out) hout fun _ _ _ _ => rfl

/-- Count only binary gates in the prefix. -/
@[expose] public def MonRealPrefix.binCount {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) : ℕ :=
  (List.finRange P.size).countP fun t => (P.gates t).isBin

private theorem countP_finRange_succ (n : ℕ) (f : Fin (n + 1) → Bool) :
    (List.finRange (n + 1)).countP f =
      (List.finRange n).countP (fun i => f i.castSucc) + cond (f (Fin.last n)) 1 0 := by
  rw [List.finRange_succ_last, List.countP_append, List.countP_map, List.countP_singleton]
  cases f (Fin.last n) <;> rfl

/-- Appending a binary gate costs one. Every other append is free. -/
public theorem MonRealPrefix.binCount_snoc {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (g : MonRealGate n V P.size) :
    MonRealPrefix.binCount (P.snoc g) = MonRealPrefix.binCount P + cond g.isBin 1 0 := by
  refine (countP_finRange_succ P.size (fun t => ((P.snoc g).gates t).isBin)).trans ?_
  congr 1
  · exact List.countP_congr fun t _ => by
      simp [MonRealPrefix.snoc]
  · simp only [MonRealPrefix.snoc, Fin.last, dite_eq_right (Nat.lt_irrefl P.size)]

/-- Truncating a prefix does not increase its binary-gate count. -/
public theorem MonRealPrefix.binCount_toDAG_le {n : ℕ} {V : Type*} [Preorder V]
    (P : MonRealPrefix n V) (out : ℕ) (hout : out < P.size) :
    (P.toDAG out hout).binCount ≤ P.binCount := by
  suffices ∀ {k m : ℕ} (hkm : k ≤ m) (f : Fin m → Bool),
      (List.finRange k).countP (fun i => f (Fin.castLE hkm i)) ≤ (List.finRange m).countP f from
    this hout fun t => (P.gates t).isBin
  intro k m hkm
  induction hkm with
  | refl => exact fun _ => le_rfl
  | @step m _ ih => exact fun f =>
      (countP_finRange_succ m f) ▸ (ih fun i => f i.castSucc).trans (Nat.le_add_right _ _)

/-- Every `MonRealDAG` computes a monotone function with respect to the coordinatewise order on
`Fin n → Bool`. -/
public theorem MonRealDAG.eval_mono {n : ℕ} {V : Type*} [Preorder V] (D : MonRealDAG n V)
    {x y : Fin n → Bool} (hxy : x ≤ y) : D.eval x ≤ D.eval y := by
  suffices ∀ (t : ℕ) (ht : t < D.size),
      evalGatesAux D.gates x t ht ≤ evalGatesAux D.gates y t ht from this _ _
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    rw [evalGatesAux, evalGatesAux]
    cases D.gates ⟨t, ht⟩ with
    | const _ => exact le_rfl
    | var e v₀ v₁ hle =>
      dsimp only
      have he : x e ≤ y e := hxy e
      cases hx : x e <;> cases hy : y e
      · exact le_rfl
      · exact hle
      · rw [hx, hy] at he
        exact absurd he (by decide)
      · exact le_rfl
    | unary i f hf => exact hf (ih i.val i.isLt _)
    | bin i j g hgm => exact hgm (ih i.val i.isLt _) (ih j.val j.isLt _)

/-! ### Step-Function Method of Approximations over `[LinearOrder V]` -/

section StepApproximation

/-- Ordered-value step function over finite subsets of `α`: evaluates to the maximum of `bot` and
`val s` over all `s ∈ terms` satisfied under `Sat`. -/
private structure StepApprox (α Val : Type*) where
  bot : Val
  terms : Finset (Finset α)
  val : Finset α → Val

/-- Well-formedness at minimum term size `cmin`, width `w`, and petal threshold `p`: every term has
cardinality in `[cmin, w]`, and each uniform slice `d ∈ [cmin, w]` has size at most
`sunflowerBound p d`. -/
private def StepApprox.Wf {α Val : Type*} (cmin w p : ℕ) (A : StepApprox α Val) : Prop :=
  (∀ s ∈ A.terms, cmin ≤ s.card ∧ s.card ≤ w) ∧
    (∀ d, cmin ≤ d → d ≤ w → (A.terms.filter fun s => s.card = d).card ≤ sunflowerBound p d)

/-- Upper bound `w * sunflowerBound p w` on `A.terms.card + 1` for Clique–Coloring (`cmin = 2`). -/
private def termCap (p w : ℕ) : ℕ := w * sunflowerBound p w

private theorem sunflowerBound_mono_right (p : ℕ) {d w : ℕ} (hp : 2 ≤ p) (hdw : d ≤ w) :
    sunflowerBound p d ≤ sunflowerBound p w :=
  Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hdw) (Nat.factorial_le hdw)

private theorem StepApprox.card_terms_succ_le {cmin w p cap : ℕ} {α Val : Type*}
    {A : StepApprox α Val} (hp : 2 ≤ p)
    (hcap : (w + 1 - cmin + 1) * sunflowerBound p w ≤ cap) (hA : A.Wf cmin w p) :
    A.terms.card + 1 ≤ cap := by
  classical
  have hcard : A.terms.card ≤ (w + 1 - cmin) * sunflowerBound p w := calc
    A.terms.card ≤ ((Finset.Icc cmin w).biUnion fun d => A.terms.filter (·.card = d)).card :=
      card_le_card fun s hs => mem_biUnion.2 ⟨s.card, mem_Icc.2 (hA.1 s hs), mem_filter.2 ⟨hs, rfl⟩⟩
    _ ≤ ∑ d ∈ Finset.Icc cmin w, (A.terms.filter (·.card = d)).card := card_biUnion_le
    _ ≤ ∑ _d ∈ Finset.Icc cmin w, sunflowerBound p w :=
      sum_le_sum fun d hd => (hA.2 d (mem_Icc.1 hd).1 (mem_Icc.1 hd).2).trans
        (sunflowerBound_mono_right p hp (mem_Icc.1 hd).2)
    _ = (w + 1 - cmin) * sunflowerBound p w := by rw [sum_const, smul_eq_mul, Nat.card_Icc]
  exact (Nat.add_le_add hcard (sunflowerBound_pos hp w)).trans
    ((Nat.succ_mul _ _).symm.trans_le hcap)

private noncomputable def StepApprox.eval {α Val : Type*} [LinearOrder Val]
    (P : Finset α → Prop) (A : StepApprox α Val) : Val :=
  have := Classical.decPred P
  (insert A.bot ((A.terms.filter P).image A.val)).max' (insert_nonempty _ _)

private theorem StepApprox.bot_le_eval {α Val : Type*} [LinearOrder Val]
    (P : Finset α → Prop) (A : StepApprox α Val) :
    A.bot ≤ A.eval P :=
  le_max' _ _ (mem_insert_self _ _)

private theorem StepApprox.val_le_eval {α Val : Type*} [LinearOrder Val]
    (P : Finset α → Prop) (A : StepApprox α Val) {s : Finset α}
    (hs : s ∈ A.terms) (hc : P s) :
    A.val s ≤ A.eval P :=
  le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _
    (@mem_filter _ P (Classical.decPred P) A.terms s |>.2 ⟨hs, hc⟩)))

private theorem StepApprox.eval_le_iff {α Val : Type*} [LinearOrder Val]
    (P : Finset α → Prop) (A : StepApprox α Val) {u : Val} :
    A.eval P ≤ u ↔ A.bot ≤ u ∧ ∀ s ∈ A.terms, P s → A.val s ≤ u := by
  simp [StepApprox.eval, max'_le_iff, @mem_filter _ P (Classical.decPred P)]

private theorem StepApprox.eval_eq_bot_or_exists {α Val : Type*} [LinearOrder Val]
    (P : Finset α → Prop) (A : StepApprox α Val) :
    A.eval P = A.bot ∨ ∃ s ∈ A.terms, P s ∧ A.eval P = A.val s := by
  rcases mem_insert.1 (max'_mem _ (insert_nonempty A.bot _)) with heq | himg
  · exact Or.inl heq
  · obtain ⟨s, hsf, hval⟩ := mem_image.1 himg
    have hsf' := (@mem_filter _ P (Classical.decPred P) A.terms s).1 hsf
    exact Or.inr ⟨s, hsf'.1, hsf'.2, hval.symm⟩

private def StepApprox.mapUnary {α Val : Type*} (f : Val → Val) (A : StepApprox α Val) :
    StepApprox α Val :=
  ⟨f A.bot, A.terms, fun s => f (A.val s)⟩

private theorem StepApprox.eval_mapUnary {α Val : Type*} [LinearOrder Val]
    (P : Finset α → Prop) {f : Val → Val} (hf : Monotone f)
    (A : StepApprox α Val) :
    (A.mapUnary f).eval P = f (A.eval P) :=
  le_antisymm ((StepApprox.eval_le_iff P _).2
      ⟨hf (A.bot_le_eval P), fun _ hs hc => hf (A.val_le_eval P hs hc)⟩)
    (match A.eval_eq_bot_or_exists P with
    | .inl hbot => hbot ▸ (A.mapUnary f).bot_le_eval P
    | .inr ⟨_, hs, hc, hval⟩ => hval ▸ (A.mapUnary f).val_le_eval P hs hc)

/-- Plucking replacement: remove a minimum-valued petal `pet` and merge `(K, v)` into `bot` when
`K.card < cmin`, or into `terms` when `cmin ≤ K.card`. -/
private noncomputable def StepApprox.replaceTerm {α Val : Type*} [DecidableEq α] [LinearOrder Val]
    (cmin : ℕ) (A : StepApprox α Val) (pet K : Finset α) (v : Val) : StepApprox α Val :=
  if K.card < cmin then
    { bot := max A.bot v
      terms := A.terms.erase pet
      val := A.val }
  else if K ∈ A.terms.erase pet then
    { bot := A.bot
      terms := A.terms.erase pet
      val := Function.update A.val K (max (A.val K) v) }
  else
    { bot := A.bot
      terms := insert K (A.terms.erase pet)
      val := Function.update A.val K v }

private theorem StepApprox.replaceTerm_cards {cmin w : ℕ} {α Val : Type*} [DecidableEq α]
    [LinearOrder Val] (hcmin : 1 ≤ cmin) {A : StepApprox α Val} {pet K : Finset α} {v : Val}
    (hpet : pet ∈ A.terms) (hKlt : K.card < pet.card)
    (hA : ∀ s ∈ A.terms, cmin ≤ s.card ∧ s.card ≤ w) :
    (∀ s ∈ (A.replaceTerm cmin pet K v).terms, cmin ≤ s.card ∧ s.card ≤ w) ∧
      ∑ s ∈ (A.replaceTerm cmin pet K v).terms, s.card < ∑ s ∈ A.terms, s.card := by
  have hpet_card := hA pet hpet
  have hsum_erase := add_sum_erase A.terms Finset.card hpet
  unfold StepApprox.replaceTerm
  split_ifs with hKc hKmem
  · exact ⟨fun s hs => hA s (mem_of_mem_erase hs),
      show ∑ s ∈ A.terms.erase pet, s.card < ∑ s ∈ A.terms, s.card from by omega⟩
  · exact ⟨fun s hs => hA s (mem_of_mem_erase hs),
      show ∑ s ∈ A.terms.erase pet, s.card < ∑ s ∈ A.terms, s.card from by omega⟩
  · refine ⟨fun s hs => (mem_insert.1 hs).elim (fun h => h ▸ ⟨by omega, by omega⟩)
        (fun hs' => hA s (mem_of_mem_erase hs')), ?_⟩
    change ∑ s ∈ insert K (A.terms.erase pet), s.card < _
    rw [sum_insert hKmem]
    omega

private theorem StepApprox.eval_le_replaceTerm {cmin : ℕ} {α Val : Type*} [DecidableEq α]
    [LinearOrder Val] {P : Finset α → Prop}
    (hanti : ∀ ⦃s t : Finset α⦄, s ⊆ t → P t → P s)
    {A : StepApprox α Val} {pet K : Finset α} (hKpet : K ⊆ pet) :
    A.eval P ≤ (A.replaceTerm cmin pet K (A.val pet)).eval P := by
  set A' := A.replaceTerm cmin pet K (A.val pet)
  rw [StepApprox.eval_le_iff]
  refine ⟨?_, fun s hs hc => ?_⟩
  · refine le_trans ?_ (A'.bot_le_eval P)
    dsimp only [A', StepApprox.replaceTerm]
    split_ifs <;> simp
  · by_cases hsp : s = pet
    · subst hsp
      by_cases hKc : K.card < cmin
      · refine le_trans ?_ (A'.bot_le_eval P)
        simp [A', StepApprox.replaceTerm, hKc]
      · refine le_trans ?_ (A'.val_le_eval P ?_ (hanti hKpet hc))
        · dsimp only [A', StepApprox.replaceTerm]
          split_ifs <;> simp_all
        · dsimp only [A', StepApprox.replaceTerm]
          split_ifs <;> simp_all
    · have hser : s ∈ A.terms.erase pet := mem_erase.2 ⟨hsp, hs⟩
      refine le_trans ?_ (A'.val_le_eval P ?_ hc)
      · dsimp only [A', StepApprox.replaceTerm]
        split_ifs with hKc hKmem
        · exact le_rfl
        · by_cases hsK : s = K <;> simp [hsK]
        · simp [show s ≠ K from fun h => hKmem (h ▸ hser)]
      · dsimp only [A', StepApprox.replaceTerm]
        split_ifs <;> simp [hser]

private theorem StepApprox.replaceTerm_eval_le_of_dom {cmin : ℕ} {α Val : Type*} [DecidableEq α]
    [LinearOrder Val] {P : Finset α → Prop}
    {A : StepApprox α Val} {S : Finset (Finset α)} {pet K : Finset α}
    (hSA : S ⊆ A.terms) (hmin : ∀ s ∈ S, A.val pet ≤ A.val s)
    (hsmall : K.card < cmin → P K) (hsound : P K → ∃ s ∈ S, P s) :
    (A.replaceTerm cmin pet K (A.val pet)).eval P ≤ A.eval P := by
  have hdom : P K → A.val pet ≤ A.eval P := fun hK =>
    let ⟨s, hsS, hPs⟩ := hsound hK
    (hmin s hsS).trans (A.val_le_eval P (hSA hsS) hPs)
  rw [StepApprox.eval_le_iff]
  unfold StepApprox.replaceTerm
  split_ifs with hKc hKmem
  · exact ⟨max_le (A.bot_le_eval P) (hdom (hsmall hKc)),
      fun t ht hct => A.val_le_eval P (mem_of_mem_erase ht) hct⟩
  · refine ⟨A.bot_le_eval P, fun t ht hct => ?_⟩
    by_cases htK : t = K
    · subst htK
      simpa using max_le (A.val_le_eval P (mem_of_mem_erase ht) hct) (hdom hct)
    · simpa [htK] using A.val_le_eval P (mem_of_mem_erase ht) hct
  · refine ⟨A.bot_le_eval P, fun t ht hct => ?_⟩
    rcases mem_insert.1 ht with rfl | ht'
    · simpa using hdom hct
    · simpa [show t ≠ K from fun h => hKmem (h ▸ ht')] using
        A.val_le_eval P (mem_of_mem_erase ht') hct

/-- Bundled domain specification for the general step-function approximation engine. -/
private structure StepSpec (m : ℕ) (α ιU ιV : Type*) [DecidableEq α] where
  cmin : ℕ
  w : ℕ
  p : ℕ
  cap : ℕ
  capU : ℕ
  errCap : ℕ
  Sat : (Fin m → Bool) → Finset α → Prop
  PosSat : ιU → Finset α → Prop
  uMap : ιU → Fin m → Bool
  vMap : ιV → Fin m → Bool
  U : Finset ιU
  V : Finset ιV
  bad : Finset (Finset α) → Finset α → Finset ιV
  varTerm : Fin m → Finset α
  hcmin : 1 ≤ cmin
  hp : 2 ≤ p
  hcap : (w + 1 - cmin + 1) * sunflowerBound p w ≤ cap
  hSat_anti : ∀ (x : Fin m → Bool) ⦃s t : Finset α⦄, s ⊆ t → Sat x t → Sat x s
  hSat_small : ∀ b ∈ V, ∀ ⦃K : Finset α⦄, K.card < cmin → Sat (vMap b) K
  hPos_empty : ∀ a ∈ U, PosSat a ∅
  hPos_of_sat : ∀ a ∈ U, ∀ ⦃s : Finset α⦄, cmin ≤ s.card → Sat (uMap a) s → PosSat a s
  hPos_union : ∀ a ∈ U, ∀ ⦃s₁ s₂ : Finset α⦄, PosSat a s₁ → PosSat a s₂ → PosSat a (s₁ ∪ s₂)
  hPos_anti : ∀ a ∈ U, ∀ ⦃t s : Finset α⦄, t ⊆ s → PosSat a s → PosSat a t
  hSat_of_pos : ∀ a ∈ U, ∀ ⦃u : Finset α⦄, cmin ≤ u.card → PosSat a u → Sat (uMap a) u
  hcapU : ∀ t : Finset α, t.card = w + 1 → ∀ S ⊆ U, (∀ a ∈ S, PosSat a t) → S.card ≤ capU
  hbad_card : ∀ (S : Finset (Finset α)) (K : Finset α),
    S.card = p → IsSunflower S K → (∀ s ∈ S, s.card ≤ w) → (bad S K).card ≤ errCap
  hbad_sound : ∀ (S : Finset (Finset α)) (K : Finset α),
    ∀ b ∈ V, b ∉ bad S K → Sat (vMap b) K → ∃ s ∈ S, Sat (vMap b) s
  hvar_card : ∀ e : Fin m, cmin ≤ (varTerm e).card ∧ (varTerm e).card ≤ w
  hvar_sat : ∀ (x : Fin m → Bool) (e : Fin m), Sat x (varTerm e) ↔ x e = true

private theorem exists_plucked_step {m d : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV) (A : StepApprox α Val)
    (hA : ∀ s ∈ A.terms, SP.cmin ≤ s.card ∧ s.card ≤ SP.w)
    (hdw : d ≤ SP.w) (hbig : sunflowerBound SP.p d < (A.terms.filter fun s => s.card = d).card) :
    ∃ (A₁ : StepApprox α Val) (badSet : Finset ιV),
      (∀ s ∈ A₁.terms, SP.cmin ≤ s.card ∧ s.card ≤ SP.w) ∧
      ∑ s ∈ A₁.terms, s.card < ∑ s ∈ A.terms, s.card ∧
      badSet.card ≤ SP.errCap ∧
      (∀ x, A.eval (SP.Sat x) ≤ A₁.eval (SP.Sat x)) ∧
      (∀ b ∈ SP.V, b ∉ badSet → A₁.eval (SP.Sat (SP.vMap b)) ≤ A.eval (SP.Sat (SP.vMap b))) := by
  classical
  obtain ⟨S, hSFd, hScard, K, hSK⟩ := containsSunflower_of_forall_card_le SP.p d
    (A.terms.filter fun s => s.card = d) (fun s hs => (mem_filter.1 hs).2.le) hbig
  have hp := SP.hp
  obtain ⟨pet, hpetS, hmin⟩ := exists_min_image S A.val (card_pos.1 (by omega))
  have hpetA : pet ∈ A.terms := (mem_filter.1 (hSFd hpetS)).1
  have hKlt : K.card < pet.card := by
    obtain ⟨pet', hpet'S, hne⟩ := exists_mem_ne (by omega : 1 < S.card) pet
    have hcard : pet'.card = pet.card :=
      (mem_filter.1 (hSFd hpet'S)).2.trans (mem_filter.1 (hSFd hpetS)).2.symm
    exact card_lt_card <| Finset.ssubset_iff_subset_ne.2 ⟨hSK.1 pet hpetS, fun hKeq =>
      hne (eq_of_subset_of_card_le (hKeq ▸ hSK.1 pet' hpet'S) hcard.le).symm⟩
  obtain ⟨hA₁_cards, hpot_lt⟩ := StepApprox.replaceTerm_cards SP.hcmin hpetA hKlt hA
  exact ⟨A.replaceTerm SP.cmin pet K (A.val pet), SP.bad S K, hA₁_cards, hpot_lt,
    SP.hbad_card S K hScard hSK fun s hs => (mem_filter.1 (hSFd hs)).2.trans_le hdw,
    fun x => StepApprox.eval_le_replaceTerm (SP.hSat_anti x) (hSK.1 pet hpetS),
    fun b hbV hbn => StepApprox.replaceTerm_eval_le_of_dom (fun s hs => (mem_filter.1 (hSFd hs)).1)
      hmin (fun hK => SP.hSat_small b hbV hK) (SP.hbad_sound S K b hbV hbn)⟩

private theorem exists_plucked {m : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV)
    (A : StepApprox α Val) (hA : ∀ s ∈ A.terms, SP.cmin ≤ s.card ∧ s.card ≤ SP.w) :
    ∃ (B : StepApprox α Val) (negEx : Finset ιV),
      B.Wf SP.cmin SP.w SP.p ∧
      negEx.card ≤ (∑ s ∈ A.terms, s.card) * SP.errCap ∧
      (∀ x, A.eval (SP.Sat x) ≤ B.eval (SP.Sat x)) ∧
      (∀ b ∈ SP.V, b ∉ negEx → B.eval (SP.Sat (SP.vMap b)) ≤ A.eval (SP.Sat (SP.vMap b))) := by
  classical
  induction hM : ∑ s ∈ A.terms, s.card using Nat.strongRecOn generalizing A with
  | ind M ih =>
    by_cases hov : ∃ d ∈ Finset.Icc SP.cmin SP.w,
        sunflowerBound SP.p d < (A.terms.filter fun s => s.card = d).card
    · obtain ⟨d, hdIcc, hbig⟩ := hov
      obtain ⟨A₁, badSet, hA₁_cards, hpot_lt, hbad_le, hpos₀, hv₀⟩ :=
        exists_plucked_step SP A hA (mem_Icc.1 hdIcc).2 hbig
      obtain ⟨B, negEx₁, hBWf, hneg₁, hpos₁, hv₁⟩ := ih _ (hM ▸ hpot_lt) A₁ hA₁_cards rfl
      refine ⟨B, badSet ∪ negEx₁, hBWf, ?_, fun x => (hpos₀ x).trans (hpos₁ x),
        fun b hbV hbn => (hv₁ b hbV fun h => hbn (mem_union_right _ h)).trans
          (hv₀ b hbV fun h => hbn (mem_union_left _ h))⟩
      calc (badSet ∪ negEx₁).card
          ≤ SP.errCap + (∑ s ∈ A₁.terms, s.card) * SP.errCap :=
            (card_union_le _ _).trans (Nat.add_le_add hbad_le hneg₁)
        _ = ((∑ s ∈ A₁.terms, s.card) + 1) * SP.errCap := by ring
        _ ≤ M * SP.errCap := Nat.mul_le_mul_right _ (hM ▸ hpot_lt)
    · push Not at hov
      exact ⟨A, ∅, ⟨hA, fun d hdc hdw => hov d (mem_Icc.2 ⟨hdc, hdw⟩)⟩,
        by simp only [card_empty, Nat.zero_le], fun _ => le_rfl, fun _ _ _ => le_rfl⟩

private def StepApprox.extTerms {α Val : Type*} [DecidableEq α] (A : StepApprox α Val) :
    Finset (Finset α) :=
  insert ∅ A.terms

private def StepApprox.extVal {α Val : Type*} [DecidableEq α] (A : StepApprox α Val)
    (s : Finset α) : Val :=
  if s = ∅ then A.bot else A.val s

private theorem StepApprox.ne_empty_of_cards {cmin w : ℕ} {α Val : Type*} (hcmin : 1 ≤ cmin)
    {A : StepApprox α Val} (hA : ∀ s ∈ A.terms, cmin ≤ s.card ∧ s.card ≤ w) {s : Finset α}
    (hs : s ∈ A.terms) : s ≠ ∅ :=
  ne_empty_iff_nonempty.2 (card_pos.1 (hcmin.trans (hA s hs).1))

private theorem StepApprox.extVal_le_eval {α Val : Type*} [DecidableEq α] [LinearOrder Val]
    {P : Finset α → Prop} {A : StepApprox α Val} {s : Finset α}
    (hs : s ∈ A.extTerms) (hPs : s ≠ ∅ → P s) : A.extVal s ≤ A.eval P := by
  by_cases hs0 : s = ∅
  · simpa only [StepApprox.extVal, hs0, ↓reduceIte] using A.bot_le_eval P
  · simpa only [StepApprox.extVal, hs0, ↓reduceIte] using
      A.val_le_eval P ((mem_insert.1 hs).resolve_left hs0) (hPs hs0)

private def binPairs {α Val : Type*} [DecidableEq α] (A₁ A₂ : StepApprox α Val) :
    Finset (Finset α × Finset α) :=
  A₁.extTerms ×ˢ A₂.extTerms

private def binMidPairs {α Val : Type*} [DecidableEq α] (cmin w : ℕ) (A₁ A₂ : StepApprox α Val) :
    Finset (Finset α × Finset α) :=
  (binPairs A₁ A₂).filter fun st => cmin ≤ (st.1 ∪ st.2).card ∧ (st.1 ∪ st.2).card ≤ w

private def binBigPairs {α Val : Type*} [DecidableEq α] (w : ℕ) (A₁ A₂ : StepApprox α Val) :
    Finset (Finset α × Finset α) :=
  (binPairs A₁ A₂).filter fun st => w < (st.1 ∪ st.2).card

private def binFiber {α Val : Type*} [DecidableEq α] (cmin w : ℕ) (A₁ A₂ : StepApprox α Val)
    (u : Finset α) : Finset (Finset α × Finset α) :=
  (binMidPairs cmin w A₁ A₂).filter fun st => st.1 ∪ st.2 = u

private noncomputable def binRawVal {α Val : Type*} [DecidableEq α] [LinearOrder Val]
    (cmin w : ℕ) (g : Val → Val → Val) (A₁ A₂ : StepApprox α Val) (u : Finset α) : Val :=
  if hu : (binFiber cmin w A₁ A₂ u).Nonempty then
    ((binFiber cmin w A₁ A₂ u).image fun st => g (A₁.extVal st.1) (A₂.extVal st.2)).max'
      (hu.image _)
  else
    g A₁.bot A₂.bot

private noncomputable def binRawApprox {α Val : Type*} [DecidableEq α] [LinearOrder Val]
    (cmin w : ℕ) (g : Val → Val → Val) (A₁ A₂ : StepApprox α Val) : StepApprox α Val where
  bot := g A₁.bot A₂.bot
  terms := (binMidPairs cmin w A₁ A₂).image fun st => st.1 ∪ st.2
  val := binRawVal cmin w g A₁ A₂

private theorem card_binPairs_le {cmin w p cap : ℕ} {α Val : Type*} [DecidableEq α]
    (hp : 2 ≤ p) (hcap : (w + 1 - cmin + 1) * sunflowerBound p w ≤ cap)
    {A₁ A₂ : StepApprox α Val} (hA₁ : A₁.Wf cmin w p) (hA₂ : A₂.Wf cmin w p) :
    (binPairs A₁ A₂).card ≤ cap ^ 2 :=
  (card_product _ _).trans_le <| (sq cap).symm ▸ Nat.mul_le_mul
    ((card_insert_le _ _).trans (A₁.card_terms_succ_le hp hcap hA₁))
    ((card_insert_le _ _).trans (A₂.card_terms_succ_le hp hcap hA₂))

private theorem binRawApprox_cards {cmin w : ℕ} {α Val : Type*} [DecidableEq α] [LinearOrder Val]
    (g : Val → Val → Val) (A₁ A₂ : StepApprox α Val) :
    ∀ u ∈ (binRawApprox cmin w g A₁ A₂).terms, cmin ≤ u.card ∧ u.card ≤ w := fun _ hu =>
  let ⟨_, hst, h⟩ := mem_image.1 hu
  h ▸ (mem_filter.1 hst).2

private theorem sum_card_binRawApprox_le {cmin w p cap : ℕ} {α Val : Type*} [DecidableEq α]
    [LinearOrder Val] (hp : 2 ≤ p) (hcap : (w + 1 - cmin + 1) * sunflowerBound p w ≤ cap)
    (g : Val → Val → Val) {A₁ A₂ : StepApprox α Val}
    (hA₁ : A₁.Wf cmin w p) (hA₂ : A₂.Wf cmin w p) :
    ∑ u ∈ (binRawApprox cmin w g A₁ A₂).terms, u.card ≤ w * cap ^ 2 := by
  calc ∑ u ∈ (binRawApprox cmin w g A₁ A₂).terms, u.card
      ≤ ∑ _u ∈ (binRawApprox cmin w g A₁ A₂).terms, w :=
        sum_le_sum fun u hu => (binRawApprox_cards g A₁ A₂ u hu).2
    _ ≤ cap ^ 2 * w := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right w ((card_image_le.trans (card_filter_le _ _)).trans
          (card_binPairs_le hp hcap hA₁ hA₂))
    _ = w * cap ^ 2 := Nat.mul_comm _ _

private theorem card_binPosEx_le {m : ℕ} {α ιU ιV Val : Type*} [DecidableEq α] [DecidableEq ιU]
    (SP : StepSpec m α ιU ιV) [∀ a s, Decidable (SP.PosSat a s)]
    {A₁ A₂ : StepApprox α Val} (hA₁ : A₁.Wf SP.cmin SP.w SP.p) (hA₂ : A₂.Wf SP.cmin SP.w SP.p) :
    ((binBigPairs SP.w A₁ A₂).biUnion fun st =>
        SP.U.filter fun a => SP.PosSat a (st.1 ∪ st.2)).card ≤ SP.cap ^ 2 * SP.capU := by
  refine card_biUnion_le.trans <| (sum_le_sum (g := fun _ => SP.capU) fun st hst => ?_).trans ?_
  · obtain ⟨t, htu, ht⟩ := exists_subset_card_eq (n := SP.w + 1) (mem_filter.1 hst).2
    exact SP.hcapU t ht _ (filter_subset _ _) fun a ha =>
      SP.hPos_anti a (mem_filter.1 ha).1 htu (mem_filter.1 ha).2
  · rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans
      (card_binPairs_le SP.hp SP.hcap hA₁ hA₂))

private theorem eval_binRawApprox_pos {m : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV) (g : Val → Val → Val)
    {A₁ A₂ : StepApprox α Val} (hA₁ : A₁.Wf SP.cmin SP.w SP.p) (hA₂ : A₂.Wf SP.cmin SP.w SP.p)
    {a : ιU} (haU : a ∈ SP.U)
    (ha : ∀ st ∈ binBigPairs SP.w A₁ A₂, ¬ SP.PosSat a (st.1 ∪ st.2)) :
    g (A₁.eval (SP.Sat (SP.uMap a))) (A₂.eval (SP.Sat (SP.uMap a))) ≤
      (binRawApprox SP.cmin SP.w g A₁ A₂).eval (SP.Sat (SP.uMap a)) := by
  have hatt {A : StepApprox α Val} (hAW : A.Wf SP.cmin SP.w SP.p) :
      ∃ s ∈ A.extTerms, SP.PosSat a s ∧ A.eval (SP.Sat (SP.uMap a)) = A.extVal s :=
    (A.eval_eq_bot_or_exists _).elim
      (fun h => ⟨∅, mem_insert_self _ _, SP.hPos_empty a haU, by simp [StepApprox.extVal, h]⟩)
      (fun ⟨s, hs, hcs, heq⟩ => ⟨s, mem_insert_of_mem hs,
        SP.hPos_of_sat a haU (hAW.1 s hs).1 hcs,
        by simp [StepApprox.extVal, StepApprox.ne_empty_of_cards SP.hcmin hAW.1 hs, heq]⟩)
  obtain ⟨s₁, hs₁, hP₁, heq₁⟩ := hatt hA₁
  obtain ⟨s₂, hs₂, hP₂, heq₂⟩ := hatt hA₂
  have hmemP : (s₁, s₂) ∈ binPairs A₁ A₂ := mem_product.2 ⟨hs₁, hs₂⟩
  have hPu : SP.PosSat a (s₁ ∪ s₂) := SP.hPos_union a haU hP₁ hP₂
  rw [heq₁, heq₂]
  by_cases hemp : s₁ = ∅ ∧ s₂ = ∅
  · rcases hemp with ⟨rfl, rfl⟩
    simp only [StepApprox.extVal, ↓reduceIte]
    exact (binRawApprox SP.cmin SP.w g A₁ A₂).bot_le_eval _
  · have hcard_lo : SP.cmin ≤ (s₁ ∪ s₂).card := by
      rcases mem_insert.1 hs₁ with rfl | hs₁'
      · exact (hA₂.1 s₂ ((mem_insert.1 hs₂).resolve_left fun h => hemp ⟨rfl, h⟩)).1.trans
          (card_le_card subset_union_right)
      · exact (hA₁.1 s₁ hs₁').1.trans (card_le_card subset_union_left)
    have hmid : (s₁, s₂) ∈ binMidPairs SP.cmin SP.w A₁ A₂ := mem_filter.2 ⟨hmemP, hcard_lo,
      Nat.le_of_not_lt fun hgt => ha (s₁, s₂) (mem_filter.2 ⟨hmemP, hgt⟩) hPu⟩
    have hfib : (s₁, s₂) ∈ binFiber SP.cmin SP.w A₁ A₂ (s₁ ∪ s₂) := mem_filter.2 ⟨hmid, rfl⟩
    refine le_trans ?_ ((binRawApprox SP.cmin SP.w g A₁ A₂).val_le_eval _
      (mem_image_of_mem _ hmid) (SP.hSat_of_pos a haU hcard_lo hPu))
    change _ ≤ binRawVal SP.cmin SP.w g A₁ A₂ (s₁ ∪ s₂)
    rw [binRawVal, dite_eq_left ⟨(s₁, s₂), hfib⟩]
    exact le_max' _ _ (mem_image_of_mem (fun st => g (A₁.extVal st.1) (A₂.extVal st.2)) hfib)

private theorem eval_binRawApprox_neg {m : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV) (g : Val → Val → Val)
    (hmono : ∀ ⦃a₁ a₂ b₁ b₂⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → g a₁ b₁ ≤ g a₂ b₂)
    (A₁ A₂ : StepApprox α Val) (x : Fin m → Bool) :
    (binRawApprox SP.cmin SP.w g A₁ A₂).eval (SP.Sat x) ≤
      g (A₁.eval (SP.Sat x)) (A₂.eval (SP.Sat x)) := by
  refine (StepApprox.eval_le_iff _ _).2
    ⟨hmono (A₁.bot_le_eval _) (A₂.bot_le_eval _), fun u hu hcu => ?_⟩
  obtain ⟨st₀, hst₀, rfl⟩ := mem_image.1 hu
  change binRawVal SP.cmin SP.w g A₁ A₂ (st₀.1 ∪ st₀.2) ≤ _
  rw [binRawVal, dite_eq_left ⟨st₀, mem_filter.2 ⟨hst₀, rfl⟩⟩, max'_le_iff]
  intro _ hv
  obtain ⟨st, hst_fib, rfl⟩ := mem_image.1 hv
  have hst_P := (mem_filter.1 (mem_filter.1 hst_fib).1).1
  have hcu' : SP.Sat x (st.1 ∪ st.2) := (mem_filter.1 hst_fib).2.symm ▸ hcu
  exact hmono
    (A₁.extVal_le_eval (mem_product.1 hst_P).1 fun _ => SP.hSat_anti x subset_union_left hcu')
    (A₂.extVal_le_eval (mem_product.1 hst_P).2 fun _ => SP.hSat_anti x subset_union_right hcu')

private theorem exists_approx_of_bin {m : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV)
    (g : Val → Val → Val) (hmono : ∀ ⦃a₁ a₂ b₁ b₂⦄, a₁ ≤ a₂ → b₁ ≤ b₂ → g a₁ b₁ ≤ g a₂ b₂)
    {A₁ A₂ : StepApprox α Val} (hA₁ : A₁.Wf SP.cmin SP.w SP.p) (hA₂ : A₂.Wf SP.cmin SP.w SP.p) :
    ∃ (B : StepApprox α Val) (posEx : Finset ιU) (negEx : Finset ιV),
      B.Wf SP.cmin SP.w SP.p ∧
      posEx.card ≤ SP.cap ^ 2 * SP.capU ∧
      negEx.card ≤ SP.w * SP.cap ^ 2 * SP.errCap ∧
      (∀ a ∈ SP.U, a ∉ posEx →
        g (A₁.eval (SP.Sat (SP.uMap a))) (A₂.eval (SP.Sat (SP.uMap a))) ≤
          B.eval (SP.Sat (SP.uMap a))) ∧
      (∀ b ∈ SP.V, b ∉ negEx →
        B.eval (SP.Sat (SP.vMap b)) ≤
          g (A₁.eval (SP.Sat (SP.vMap b))) (A₂.eval (SP.Sat (SP.vMap b)))) := by
  classical
  obtain ⟨B, negEx, hBWf, hneg_card, hraw_le_B, hB_le_raw⟩ :=
    exists_plucked SP (binRawApprox SP.cmin SP.w g A₁ A₂) (binRawApprox_cards g A₁ A₂)
  exact ⟨B, _, negEx, hBWf, card_binPosEx_le SP hA₁ hA₂,
    hneg_card.trans (Nat.mul_le_mul_right _ (sum_card_binRawApprox_le SP.hp SP.hcap g hA₁ hA₂)),
    fun a haU ha => (eval_binRawApprox_pos SP g hA₁ hA₂ haU fun st hst hP =>
      ha (mem_biUnion.2 ⟨st, hst, mem_filter.2 ⟨haU, hP⟩⟩)).trans (hraw_le_B (SP.uMap a)),
    fun b hbV hb => (hB_le_raw b hbV hb).trans (eval_binRawApprox_neg SP g hmono A₁ A₂ _)⟩

private theorem exists_wire_approx_step {m t : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV) (D : MonRealDAG m Val)
    (ht_lt : t < D.size) (approx₀ : (i : Fin t) → StepApprox α Val)
    (posEx₀ : Finset ιU) (negEx₀ : Finset ιV)
    (hWf₀ : ∀ i : Fin t, (approx₀ i).Wf SP.cmin SP.w SP.p)
    (hU₀ : ∀ a ∈ SP.U, a ∉ posEx₀ → ∀ i : Fin t,
      D.evalWire (SP.uMap a) ⟨i.val, Nat.lt_trans i.isLt ht_lt⟩ ≤
        (approx₀ i).eval (SP.Sat (SP.uMap a)))
    (hV₀ : ∀ b ∈ SP.V, b ∉ negEx₀ → ∀ i : Fin t,
      (approx₀ i).eval (SP.Sat (SP.vMap b)) ≤
        D.evalWire (SP.vMap b) ⟨i.val, Nat.lt_trans i.isLt ht_lt⟩) :
    ∃ (A : StepApprox α Val) (pos₁ : Finset ιU) (neg₁ : Finset ιV),
      A.Wf SP.cmin SP.w SP.p ∧
      pos₁.card ≤ cond (D.gates ⟨t, ht_lt⟩).isBin 1 0 * (SP.cap ^ 2 * SP.capU) ∧
      neg₁.card ≤ cond (D.gates ⟨t, ht_lt⟩).isBin 1 0 * (SP.w * SP.cap ^ 2 * SP.errCap) ∧
      (∀ a ∈ SP.U, a ∉ posEx₀ → a ∉ pos₁ →
        D.evalWire (SP.uMap a) ⟨t, ht_lt⟩ ≤ A.eval (SP.Sat (SP.uMap a))) ∧
      (∀ b ∈ SP.V, b ∉ negEx₀ → b ∉ neg₁ →
        A.eval (SP.Sat (SP.vMap b)) ≤ D.evalWire (SP.vMap b) ⟨t, ht_lt⟩) := by
  cases hg : D.gates ⟨t, ht_lt⟩ with
  | const c =>
    let A : StepApprox α Val := ⟨c, ∅, fun _ => c⟩
    exact ⟨A, ∅, ∅, ⟨by simp [A], by simp [A]⟩, by simp, by simp,
      fun a _ _ _ => (D.evalWire_const _ ⟨t, ht_lt⟩ c hg).symm ▸ A.bot_le_eval _,
      fun b _ _ _ => (D.evalWire_const _ ⟨t, ht_lt⟩ c hg).symm ▸
        (StepApprox.eval_le_iff _ _).2 ⟨le_rfl, by simp [A]⟩⟩
  | var e v₀ v₁ hle =>
    let A : StepApprox α Val := ⟨v₀, {SP.varTerm e}, fun _ => v₁⟩
    refine ⟨A, ∅, ∅,
      ⟨fun _ hs => mem_singleton.1 hs ▸ SP.hvar_card e,
        fun d _ _ => (card_filter_le _ _).trans
          ((card_singleton _).trans_le (sunflowerBound_pos SP.hp d))⟩,
      by simp, by simp, fun a _ _ _ => ?_, fun b _ _ _ => ?_⟩
    · rw [D.evalWire_var _ ⟨t, ht_lt⟩ e v₀ v₁ hle hg]
      cases hue : SP.uMap a e
      · simpa only [Bool.false_eq_true, ↓reduceIte] using A.bot_le_eval _
      · simpa only [↓reduceIte] using A.val_le_eval _
          (mem_singleton_self _) ((SP.hvar_sat _ e).2 hue)
    · rw [D.evalWire_var _ ⟨t, ht_lt⟩ e v₀ v₁ hle hg, StepApprox.eval_le_iff]
      exact ⟨by cases SP.vMap b e <;> simp [A, hle], fun _ hs hc => by
        simp [A, (SP.hvar_sat _ e).1 (mem_singleton.1 hs ▸ hc)]⟩
  | unary i f hf =>
    exact ⟨(approx₀ i).mapUnary f, ∅, ∅, hWf₀ i, by simp, by simp,
      fun a haU ha0 _ => (D.evalWire_unary _ ⟨t, ht_lt⟩ i f hf hg).trans_le <|
        (StepApprox.eval_mapUnary _ hf _).symm ▸ hf (hU₀ a haU ha0 i),
      fun b hbV hb0 _ => (StepApprox.eval_mapUnary _ hf _).trans_le <|
        (hf (hV₀ b hbV hb0 i)).trans_eq (D.evalWire_unary _ ⟨t, ht_lt⟩ i f hf hg).symm⟩
  | bin i j g hgm =>
    obtain ⟨B, pos₁, neg₁, hBWf, hpos₁, hneg₁, hU₁, hV₁⟩ :=
      exists_approx_of_bin SP g hgm (hWf₀ i) (hWf₀ j)
    exact ⟨B, pos₁, neg₁, hBWf, by simpa [MonRealGate.isBin] using hpos₁,
      by simpa [MonRealGate.isBin] using hneg₁,
      fun a haU ha0 ha1 => (D.evalWire_bin _ ⟨t, ht_lt⟩ i j g hgm hg).trans_le
        ((hgm (hU₀ a haU ha0 i) (hU₀ a haU ha0 j)).trans (hU₁ a haU ha1)),
      fun b hbV hb0 hb1 => (hV₁ b hbV hb1).trans <|
        (hgm (hV₀ b hbV hb0 i) (hV₀ b hbV hb0 j)).trans_eq
          (D.evalWire_bin _ ⟨t, ht_lt⟩ i j g hgm hg).symm⟩

private theorem exists_wire_approxs {m : ℕ} {α ιU ιV Val : Type*} [DecidableEq α]
    [LinearOrder Val] (SP : StepSpec m α ιU ιV) (D : MonRealDAG m Val) :
    ∀ (t : ℕ) (ht : t ≤ D.size),
      ∃ (approx : (i : Fin t) → StepApprox α Val) (posEx : Finset ιU) (negEx : Finset ιV),
        (∀ i : Fin t, (approx i).Wf SP.cmin SP.w SP.p) ∧
        posEx.card ≤ ((List.finRange t).countP fun i =>
          (D.gates ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩).isBin) * (SP.cap ^ 2 * SP.capU) ∧
        negEx.card ≤ ((List.finRange t).countP fun i =>
          (D.gates ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩).isBin) *
          (SP.w * SP.cap ^ 2 * SP.errCap) ∧
        (∀ a ∈ SP.U, a ∉ posEx → ∀ i : Fin t,
          D.evalWire (SP.uMap a) ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩ ≤
            (approx i).eval (SP.Sat (SP.uMap a))) ∧
        (∀ b ∈ SP.V, b ∉ negEx → ∀ i : Fin t,
          (approx i).eval (SP.Sat (SP.vMap b)) ≤
            D.evalWire (SP.vMap b) ⟨i.val, Nat.lt_of_lt_of_le i.isLt ht⟩) := by
  classical
  intro t
  induction t with
  | zero =>
    exact fun _ => ⟨fun i => i.elim0, ∅, ∅, fun i => i.elim0, by simp, by simp,
      fun _ _ _ i => i.elim0, fun _ _ _ i => i.elim0⟩
  | succ t ih =>
    intro ht
    have ht_lt : t < D.size := Nat.lt_of_lt_of_le (Nat.lt_succ_self t) ht
    obtain ⟨approx₀, posEx₀, negEx₀, hWf₀, hpos₀, hneg₀, hU₀, hV₀⟩ := ih (Nat.le_of_lt ht_lt)
    obtain ⟨A, pos₁, neg₁, hAWf, hpos₁, hneg₁, hU₁, hV₁⟩ :=
      exists_wire_approx_step SP D ht_lt approx₀ posEx₀ negEx₀ hWf₀ hU₀ hV₀
    refine ⟨Fin.lastCases A approx₀, posEx₀ ∪ pos₁, negEx₀ ∪ neg₁,
      Fin.lastCases (by simpa using hAWf) (fun j => by simpa using hWf₀ j), ?_, ?_,
      fun a haU ha => Fin.lastCases
        (by
          simpa using hU₁ a haU (fun m => ha (mem_union_left _ m))
            (fun m => ha (mem_union_right _ m)))
        (fun j => by simpa using hU₀ a haU (fun m => ha (mem_union_left _ m)) j),
      fun b hbV hb => Fin.lastCases
        (by
          simpa using hV₁ b hbV (fun m => hb (mem_union_left _ m))
            (fun m => hb (mem_union_right _ m)))
        (fun j => by simpa using hV₀ b hbV (fun m => hb (mem_union_left _ m)) j)⟩
    · rw [countP_finRange_succ, Nat.add_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hpos₀ hpos₁)
    · rw [countP_finRange_succ, Nat.add_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add hneg₀ hneg₁)

/-- **Unified Pudlák–Razborov step-function dichotomy for `MonRealDAG`** [Pudlak1997],
[Razborov1985]. Over any `[LinearOrder Val]` and term universe `α`, if
`D : MonRealDAG m Val` separates `(U, uMap)` (`∀ a ∈ U, τ ≤ D.eval (uMap a)`) from `(V, vMap)`
(`∀ b ∈ V, ¬ τ ≤ D.eval (vMap b)`), then either positive truncation covers `U`, negative plucking
errors cover `V`, or there is a nonempty family `F` of terms with cardinalities in `[cmin, w]`
whose `Sat`-accepted subset of `V` has size at most `D.binCount * (w * cap ^ 2 * errCap)`. -/
public theorem monRealDAG_stepApprox_dichotomy {m cmin w p cap capU errCap : ℕ}
    {α ιU ιV Val : Type*} [DecidableEq α] [LinearOrder Val]
    {Sat : (Fin m → Bool) → Finset α → Prop} {PosSat : ιU → Finset α → Prop}
    {uMap : ιU → Fin m → Bool} {vMap : ιV → Fin m → Bool}
    {U : Finset ιU} {V : Finset ιV}
    {bad : Finset (Finset α) → Finset α → Finset ιV} {varTerm : Fin m → Finset α}
    (hcmin : 1 ≤ cmin) (hp : 2 ≤ p)
    (hcap : (w + 1 - cmin + 1) * sunflowerBound p w ≤ cap)
    (hSat_anti : ∀ (x : Fin m → Bool) ⦃s t : Finset α⦄, s ⊆ t → Sat x t → Sat x s)
    (hSat_small : ∀ b ∈ V, ∀ ⦃K : Finset α⦄, K.card < cmin → Sat (vMap b) K)
    (hPos_empty : ∀ a ∈ U, PosSat a ∅)
    (hPos_of_sat : ∀ a ∈ U, ∀ ⦃s : Finset α⦄, cmin ≤ s.card → Sat (uMap a) s → PosSat a s)
    (hPos_union : ∀ a ∈ U, ∀ ⦃s₁ s₂ : Finset α⦄,
      PosSat a s₁ → PosSat a s₂ → PosSat a (s₁ ∪ s₂))
    (hPos_anti : ∀ a ∈ U, ∀ ⦃t s : Finset α⦄, t ⊆ s → PosSat a s → PosSat a t)
    (hSat_of_pos : ∀ a ∈ U, ∀ ⦃u : Finset α⦄, cmin ≤ u.card → PosSat a u → Sat (uMap a) u)
    (hcapU : ∀ t : Finset α, t.card = w + 1 →
      ∀ S ⊆ U, (∀ a ∈ S, PosSat a t) → S.card ≤ capU)
    (hbad_card : ∀ (S : Finset (Finset α)) (K : Finset α),
      S.card = p → IsSunflower S K → (∀ s ∈ S, s.card ≤ w) → (bad S K).card ≤ errCap)
    (hbad_sound : ∀ (S : Finset (Finset α)) (K : Finset α),
      ∀ b ∈ V, b ∉ bad S K → Sat (vMap b) K → ∃ s ∈ S, Sat (vMap b) s)
    (hvar_card : ∀ e : Fin m, cmin ≤ (varTerm e).card ∧ (varTerm e).card ≤ w)
    (hvar_sat : ∀ (x : Fin m → Bool) (e : Fin m), Sat x (varTerm e) ↔ x e = true)
    (D : MonRealDAG m Val) (τ : Val)
    (hU : ∀ a ∈ U, τ ≤ D.eval (uMap a)) (hV : ∀ b ∈ V, ¬ τ ≤ D.eval (vMap b)) :
    U.card ≤ D.binCount * (cap ^ 2 * capU) ∨
      V.card ≤ D.binCount * (w * cap ^ 2 * errCap) ∨
      ∃ (F : Finset (Finset α)) (acc : Finset ιV),
        F.Nonempty ∧
        (∀ s ∈ F, cmin ≤ s.card ∧ s.card ≤ w) ∧
        (∀ b ∈ V, (∃ s ∈ F, Sat (vMap b) s) → b ∈ acc) ∧
        acc.card ≤ D.binCount * (w * cap ^ 2 * errCap) := by
  classical
  refine or_iff_not_imp_left.2 fun hpos_lt => ?_
  let SP : StepSpec m α ιU ιV :=
    { cmin, w, p, cap, capU, errCap, Sat, PosSat, uMap, vMap, U, V, bad, varTerm
      hcmin, hp, hcap, hSat_anti, hSat_small, hPos_empty, hPos_of_sat, hPos_union, hPos_anti
      hSat_of_pos, hcapU, hbad_card, hbad_sound, hvar_card, hvar_sat }
  obtain ⟨approx, posEx, negEx, hWf, hpos_card, hneg_card, hU_apx, hV_apx⟩ :=
    exists_wire_approxs SP D D.size le_rfl
  let lastIdx : Fin D.size := ⟨D.size - 1, Nat.sub_lt D.hPos Nat.zero_lt_one⟩
  set B := approx lastIdx
  obtain ⟨a, haU, ha_not⟩ : ∃ a ∈ U, a ∉ posEx := by
    by_contra! hall
    exact hpos_lt ((card_le_card hall).trans hpos_card)
  have hτ_le_Bu : τ ≤ B.eval (Sat (uMap a)) := (hU a haU).trans (hU_apx a haU ha_not lastIdx)
  by_cases hbot : τ ≤ B.bot
  · exact Or.inl <| (card_le_card fun b hbV => by_contra fun hbn =>
      hV b hbV (hbot.trans ((B.bot_le_eval _).trans (hV_apx b hbV hbn lastIdx)))).trans hneg_card
  · refine Or.inr ⟨B.terms.filter (τ ≤ B.val ·), negEx, ?_,
      fun s hs => (hWf lastIdx).1 s (mem_filter.1 hs).1, fun b hbV ⟨s, hsF, hsb⟩ =>
        by_contra fun hbn => hV b hbV <| ((mem_filter.1 hsF).2.trans
          (B.val_le_eval _ (mem_filter.1 hsF).1 hsb)).trans (hV_apx b hbV hbn lastIdx),
      hneg_card⟩
    rcases B.eval_eq_bot_or_exists (Sat (uMap a)) with heq | ⟨s, hs, _, heq⟩
    · exact absurd (heq ▸ hτ_le_Bu) hbot
    · exact ⟨s, mem_filter.2 ⟨hs, heq ▸ hτ_le_Bu⟩⟩

/-- **Razborov–Pudlák dichotomy for `MonRealDAG`:** any `MonRealDAG (edgeCount n) V` separating
`k`-cliques from `(k - 1)`-colorings at threshold `tau` exhausts either the positive truncation
budget or the negative plucking budget. -/
private theorem choose_le_or_pow_le_mul_binCount {n k w p : ℕ} {V : Type*} [LinearOrder V]
    (hp : 2 ≤ p) (hw : 2 ≤ w) (hwk : w + 1 ≤ k) (hr : 2 * w ^ 2 ≤ k - 1)
    (D : MonRealDAG (edgeCount n) V) (tau : V)
    (hPos : ∀ s : Finset (Fin n), s.card = k → tau ≤ D.eval (ofFinset s))
    (hNeg : ∀ col : Fin n → Fin (k - 1), ¬ tau ≤ D.eval (ofColoring col)) :
    n.choose k ≤ D.binCount * (termCap p w ^ 2 * (n - (w + 1)).choose (k - (w + 1))) ∨
      (k - 1) ^ n ≤
        2 * (D.binCount * (w * termCap p w ^ 2 * Negative.pluckErrorCap n (k - 1) p w)) := by
  rcases le_or_gt k n with hkn | hkn
  · have hdich := monRealDAG_stepApprox_dichotomy (cmin := 2) (cap := termCap p w)
      (PosSat := fun (c : CliqueSet n k) s => s ⊆ c.val)
      (uMap := fun c => ofFinset c.val) (vMap := ofColoring (r := k - 1))
      (U := univ) (V := univ) (bad := Negative.sunflowerBad (k - 1))
      (varTerm := fun e => ((edgeEquiv n).symm e).val.toFinset)
      (by omega) hp (Nat.mul_le_mul_right _ (by omega : w + 1 - 2 + 1 ≤ w))
      (fun _ _ _ hst ht => ht.mono hst)
      (fun _ _ _ hK => contains_of_card_le_one _ (by omega))
      (fun _ _ => empty_subset _)
      (fun _ _ _ hs hcs => subset_of_contains_ofFinset hs hcs)
      (fun _ _ _ _ h1 h2 => union_subset h1 h2)
      (fun _ _ _ _ hts hs => hts.trans hs)
      (fun c _ _ _ hsub => (contains_ofFinset c.val).mono hsub)
      (fun t ht S _ hS => (card_le_card fun c hc => Positive.mem_superCliques.2 (hS c hc)).trans
        (by rw [Positive.card_superCliques (by omega), ht]))
      (fun S K hSc hSK hSw => Negative.card_sunflowerBad_le hSc
        (hSK.2.imp fun _ _ h => h.subset) hSw)
      (fun S K col _ hgood hcK => by
        by_contra! hnone
        exact hgood (mem_filter.2 ⟨mem_univ _, contains_ofColoring_iff.1 hcK,
          fun s hsS => mt contains_ofColoring_iff.2 (hnone s hsS)⟩))
      (fun e => by
        have := Sym2.card_toFinset_of_not_isDiag _ ((edgeEquiv n).symm e).property
        omega)
      (fun x e => by rw [contains_toFinset_iff, Equiv.apply_symm_apply])
      D tau (fun c _ => hPos c.val (mem_powersetCard.1 c.property).2) (fun col _ => hNeg col)
    have hUcard : (univ : Finset (CliqueSet n k)).card = n.choose k := by simp
    have hVcard : (univ : Finset (Coloring n (k - 1))).card = (k - 1) ^ n := by simp
    rcases hdich with h1 | h2 | ⟨F, acc, hFne, hFw, hacc_sub, hacc_le⟩
    · exact Or.inl (hUcard ▸ h1)
    · exact Or.inr ((hVcard ▸ h2).trans (Nat.le_mul_of_pos_left _ (by omega)))
    · exact Or.inr <| (Negative.half_le_card_acceptedColorings (r := k - 1) (by omega) hr
          (fun s hs => (hFw s hs).2) hFne).trans <|
        Nat.mul_le_mul_left 2 ((card_le_card fun col hcol =>
          hacc_sub col (mem_univ _) (mem_filter.1 hcol).2).trans hacc_le)
  · exact Or.inl ((Nat.choose_eq_zero_of_lt hkn).symm ▸ Nat.zero_le _)

end StepApproximation

/-! ### Explicit Parameter Schedule and Exponential `MonRealDAG` Lower Bound -/

/-- Truncation width `rpR t = 2 ^ t` for the sunflower Clique–Coloring schedule. -/
@[expose] public def rpR (t : ℕ) : ℕ := 2 ^ t

/-- Internal sunflower petal count `rpP t = 8 * (t + 2) * rpR t`. -/
private def rpP (t : ℕ) : ℕ := 8 * (t + 2) * rpR t

/-- Clique size `rpK t = 4 * (rpR t) ^ 2 + 1` (chromatic threshold `rpK t - 1 = 4 * (rpR t) ^ 2`).
-/
@[expose] public def rpK (t : ℕ) : ℕ := 4 * (rpR t) ^ 2 + 1

/-- Vertex count `rpN t = 4 * (rpP t) ^ 2 * (rpR t) ^ 4 * rpK t` for the sunflower Clique–Coloring
schedule. -/
public def rpN (t : ℕ) : ℕ := 4 * (rpP t) ^ 2 * (rpR t) ^ 4 * rpK t

/-- Largest schedule index `t` with `rpN t ≤ n`, used to instantiate the sunflower step-function
lower bound on every vertex count `n ≥ rpN 1`. -/
public def rpT (n : ℕ) : ℕ := Nat.findGreatest (fun t => rpN t ≤ n) n

private theorem rpR_succ (t : ℕ) : rpR (t + 1) = 2 * rpR t := by
  rw [rpR, rpR, pow_succ']

private theorem rpN_strictMono : StrictMono rpN := by
  refine strictMono_nat_of_lt_succ fun t => ?_
  have hr : 1 ≤ rpR t := Nat.one_le_two_pow
  have hp : rpP t ≤ rpP (t + 1) := by
    simp only [rpP, rpR_succ]
    nlinarith
  have hk : rpK t < rpK (t + 1) := by
    simp only [rpK, rpR_succ]
    nlinarith
  have hpos : 0 < 4 * rpP (t + 1) ^ 2 * rpR (t + 1) ^ 4 := by
    dsimp only [rpP, rpR]
    positivity
  exact Nat.mul_lt_mul_of_le_of_lt
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp 2))
      (Nat.pow_le_pow_left (Nat.pow_le_pow_right (by omega) (Nat.le_succ t)) 4))
    hk hpos

private theorem rpN_succ_le (t : ℕ) : rpN (t + 1) ≤ 576 * rpN t := by
  have hr : 1 ≤ rpR t := Nat.one_le_two_pow
  have hp : rpP (t + 1) ≤ 3 * rpP t := by
    simp only [rpP, rpR_succ]
    nlinarith
  have hk : rpK (t + 1) ≤ 4 * rpK t := by
    simp only [rpK, rpR_succ]
    nlinarith
  calc rpN (t + 1) = 4 * rpP (t + 1) ^ 2 * (2 * rpR t) ^ 4 * rpK (t + 1) := by
        simp only [rpN, rpR_succ]
    _ ≤ 4 * (3 * rpP t) ^ 2 * (2 * rpR t) ^ 4 * (4 * rpK t) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp 2))) hk
    _ = 576 * rpN t := by
        dsimp only [rpN]
        ring

private theorem rpR_le_rpN (t : ℕ) : rpR t ≤ rpN t := by
  dsimp only [rpN]
  have : 0 < 4 * rpP t ^ 2 * rpR t ^ 3 * rpK t := by
    dsimp only [rpP, rpR, rpK]
    positivity
  exact (Nat.le_mul_of_pos_left _ this).trans_eq (by ring)

private theorem succ_le_rpN (t : ℕ) : t + 1 ≤ rpN t :=
  (Nat.lt_two_pow_self (n := t)).trans_le (rpR_le_rpN t)

/-- `rpT` recovers `t` exactly on the schedule vertex counts `rpN t`. -/
public theorem rpT_rpN (t : ℕ) : rpT (rpN t) = t :=
  le_antisymm
    (rpN_strictMono.le_iff_le.1 <| Nat.findGreatest_spec (P := (rpN · ≤ rpN t))
      ((Nat.le_succ t).trans (succ_le_rpN t)) le_rfl)
    (Nat.le_findGreatest (P := (rpN · ≤ rpN t)) ((Nat.le_succ t).trans (succ_le_rpN t)) le_rfl)

/-- The schedule index map `rpT` is monotone in the vertex count `n`. -/
public theorem rpT_mono : Monotone rpT := fun n₁ n₂ h₁₂ => by
  by_cases h0 : rpT n₁ = 0
  · rw [h0]
    exact Nat.zero_le _
  · exact Nat.le_findGreatest ((Nat.findGreatest_le _).trans h₁₂)
      ((Nat.findGreatest_of_ne_zero rfl h0).trans h₁₂)

private theorem rpN_rpT_le {n : ℕ} (hn : rpN 1 ≤ n) : rpN (rpT n) ≤ n :=
  Nat.findGreatest_spec (P := fun s => rpN s ≤ n) (m := 1)
    ((Nat.le_succ 1).trans ((succ_le_rpN 1).trans hn)) hn

private theorem lt_rpN_rpT_succ {n : ℕ} (hn : rpN 1 ≤ n) : n < rpN (rpT n + 1) :=
  Nat.lt_of_not_ge <| Nat.findGreatest_is_greatest (P := fun s => rpN s ≤ n)
    (Nat.lt_succ_self (rpT n)) ((succ_le_rpN (rpT n)).trans (rpN_rpT_le hn))

private theorem rpN_le_mul_sq_mul_pow_eight (t : ℕ) :
    rpN t ≤ 1280 * (t + 2) ^ 2 * rpR t ^ 8 := by
  have hr : 1 ≤ rpR t := Nat.one_le_two_pow
  have hk : rpK t ≤ 5 * rpR t ^ 2 := by
    dsimp only [rpK]
    nlinarith
  calc rpN t ≤ 4 * (8 * (t + 2) * rpR t) ^ 2 * rpR t ^ 4 * (5 * rpR t ^ 2) :=
        Nat.mul_le_mul_left _ hk
    _ = 1280 * (t + 2) ^ 2 * rpR t ^ 8 := by ring

private theorem lt_mul_log_sq_mul_rpR_rpT_pow_eight {n : ℕ} (hn : rpN 1 ≤ n) :
    n < 737280 * (Nat.log 2 n + 2) ^ 2 * rpR (rpT n) ^ 8 := by
  have hlog : rpT n ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by omega) ((rpR_le_rpN _).trans (rpN_rpT_le hn))
  calc n < rpN (rpT n + 1) := lt_rpN_rpT_succ hn
    _ ≤ 576 * (1280 * (rpT n + 2) ^ 2 * rpR (rpT n) ^ 8) :=
        (rpN_succ_le _).trans (Nat.mul_le_mul_left 576 (rpN_le_mul_sq_mul_pow_eight _))
    _ = 737280 * (rpT n + 2) ^ 2 * rpR (rpT n) ^ 8 := by ring
    _ ≤ 737280 * (Nat.log 2 n + 2) ^ 2 * rpR (rpT n) ^ 8 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 737280 (Nat.pow_le_pow_left (by omega) 2))

private theorem termCap_sq_le (p w : ℕ) (hw : 1 ≤ w) :
    termCap p w ^ 2 ≤ (p ^ 2 * w ^ 4) ^ w := by
  have hB : termCap p w ≤ (p * w ^ 2) ^ w := calc
    termCap p w ≤ w ^ w * (p ^ w * w ^ w) :=
      Nat.mul_le_mul (Nat.le_self_pow (by omega) w)
        (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.sub_le p 1) w) (Nat.factorial_le_pow w))
    _ = (p * w ^ 2) ^ w := by
      rw [← mul_pow, ← mul_pow]
      exact congrArg (· ^ w) (by ring)
  exact ((Nat.pow_le_pow_left hB 2).trans_eq (pow_right_comm _ w 2)).trans_eq
    (congrArg (· ^ w) (by ring))

private theorem binCount_ge_of_clique_coloring_core {n w p q B : ℕ} {V : Type*} [LinearOrder V]
    (hp : 2 ≤ p) (hw : 2 ≤ w) (hq : 0 < q) (hqn : q * (4 * w ^ 2 + 1) ≤ n) (hpn : p ≤ n)
    (D : MonRealDAG (edgeCount n) V) (tau : V)
    (hPos : ∀ x : Fin (edgeCount n) → Bool, clique n (4 * w ^ 2 + 1) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x : Fin (edgeCount n) → Bool, (graph x).Colorable (4 * w ^ 2) → ¬ tau ≤ D.eval x)
    (hcore_pos : ∀ b < B, b * termCap p w ^ 2 < q ^ (w + 1))
    (hcore_neg : ∀ b < B, 2 * (b * (w * termCap p w ^ 2)) < 4 ^ p) :
    B ≤ D.binCount := by
  by_contra hlt
  replace hlt := Nat.lt_of_not_ge hlt
  have hwk : w + 1 ≤ 4 * w ^ 2 + 1 := by nlinarith
  have hkn : 4 * w ^ 2 + 1 ≤ n := (Nat.le_mul_of_pos_left _ hq).trans hqn
  rcases choose_le_or_pow_le_mul_binCount (k := 4 * w ^ 2 + 1) hp hw hwk (by omega) D tau
      (fun s hs => hPos (ofFinset s) (clique_ofFinset hs))
      (fun col => hNeg (ofColoring col) (colorable_graph_ofColoring col)) with
    hpos_case | hneg_case
  · exact absurd hpos_case <| not_le.2 <| (mul_assoc D.binCount _ _).symm.trans_lt <|
      (Nat.mul_lt_mul_of_pos_right (hcore_pos _ hlt)
        (Nat.choose_pos (Nat.sub_le_sub_right hkn _))).trans_le
        (Nat.pow_mul_choose_sub_le_choose hq hwk hqn)
  · have htail : 0 < Negative.pluckErrorCap n (4 * w ^ 2) p w := by
      dsimp only [Negative.pluckErrorCap]
      positivity
    refine absurd hneg_case (not_le.2 ?_)
    simp only [Nat.add_sub_cancel]
    calc 2 * (D.binCount * (w * termCap p w ^ 2 * Negative.pluckErrorCap n (4 * w ^ 2) p w))
        = 2 * (D.binCount * (w * termCap p w ^ 2)) *
            Negative.pluckErrorCap n (4 * w ^ 2) p w := by ring
      _ < 4 ^ p * ((w ^ 2) ^ p * (4 * w ^ 2) ^ (n - p)) :=
          Nat.mul_lt_mul_of_pos_right (hcore_neg _ hlt) htail
      _ = (4 * w ^ 2) ^ n := by rw [← mul_assoc, ← mul_pow, ← pow_add, Nat.add_sub_of_le hpn]

private theorem exp_lb_neg_core_lt {t b : ℕ} (hb_lt : b < 2 ^ (2 * rpR t)) :
    2 * (b * (rpR t * termCap (rpP t) (rpR t) ^ 2)) < 4 ^ rpP t := by
  have htc := termCap_sq_le (rpP t) (rpR t) Nat.one_le_two_pow
  have hr : rpR t ≤ 2 ^ t := le_rfl
  have hp : rpP t ≤ 2 ^ (2 * t + 4) := by
    have : t + 2 ≤ 2 ^ (t + 1) := Nat.lt_two_pow_self
    dsimp only [rpP, rpR]
    nat_log
  have htc2 : termCap (rpP t) (rpR t) ^ 2 ≤ 2 ^ ((8 * t + 8) * rpR t) := by
    have hbase : rpP t ^ 2 * rpR t ^ 4 ≤ 2 ^ (8 * t + 8) := by nat_log
    nat_log
  have hexp : 1 + (2 * rpR t + (t + (8 * t + 8) * rpR t)) ≤ 2 * rpP t := by
    have : t ≤ rpR t := Nat.lt_two_pow_self.le
    have : 1 ≤ rpR t := Nat.one_le_two_pow
    dsimp only [rpP]
    nlinarith
  rw [show 4 ^ rpP t = 2 ^ (2 * rpP t) from (pow_mul 2 2 _).symm]
  nat_log

private theorem monRealDAG_clique_coloring_exp_lb_aux {t n : ℕ} (ht : 1 ≤ t) (hn : rpN t ≤ n)
    {V : Type*} [LinearOrder V]
    (D : MonRealDAG (edgeCount n) V) (tau : V)
    (hPos : ∀ x : Fin (edgeCount n) → Bool,
      clique n (rpK t) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x : Fin (edgeCount n) → Bool,
      (graph x).Colorable (rpK t - 1) → ¬ tau ≤ D.eval x) :
    2 ^ (2 * rpR t) ≤ D.binCount := by
  let w := rpR t
  let p := rpP t
  let q := 4 * p ^ 2 * w ^ 4
  have hw2 : 2 ≤ w := Nat.le_self_pow (by omega) 2
  have hp2 : 2 ≤ p := by
    dsimp only [p, rpP]
    nlinarith
  have hpn : p ≤ n :=
    ((Nat.le_mul_of_pos_right p (by positivity)).trans_eq
      (show p * (4 * p * w ^ 4) = q by ring)).trans
      ((Nat.le_mul_of_pos_right q (Nat.succ_pos _)).trans hn)
  refine binCount_ge_of_clique_coloring_core (w := w) (p := p) (q := q)
    hp2 hw2 (by positivity) hn hpn D tau hPos hNeg
    (fun b hb => ?_) (fun _ hb => exp_lb_neg_core_lt hb)
  calc b * termCap p w ^ 2
      < 4 ^ w * (p ^ 2 * w ^ 4) ^ w :=
        Nat.mul_lt_mul_of_lt_of_le ((pow_mul 2 2 w).symm ▸ hb) (termCap_sq_le p w (by omega))
          (by positivity)
    _ = q ^ w := by rw [← mul_pow, ← mul_assoc]
    _ ≤ q ^ (w + 1) := Nat.pow_le_pow_right (by positivity) (Nat.le_succ w)

/-- **Sunflower-approximation exponential `MonRealDAG` lower bound on Clique vs. Coloring along
`rpN t`** (after [Pudlak1997], [Razborov1985]; does not formalize the sharper
`2 ^ Ω((n / log n) ^ (1 / 3))` Alon–Boppana closure bound of Pudlák's Section 5 Theorem 6, tracked
in #12269). For every `t ≥ 1`, over any `[LinearOrder V]` and threshold `tau : V`, every
`MonRealDAG` on `edgeCount (rpN t)` inputs separating graphs with an `rpK t`-clique from
`(rpK t - 1)`-colorable graphs has at least `2 ^ (2 * rpR t)` binary gates (giving
`2 ^ Ω((n / log² n) ^ (1 / 8))` at `n = rpN t`). -/
public theorem monRealDAG_clique_coloring_exp_lb {t : ℕ} (ht : 1 ≤ t)
    {V : Type*} [LinearOrder V]
    (D : MonRealDAG (edgeCount (rpN t)) V) (tau : V)
    (hPos : ∀ x : Fin (edgeCount (rpN t)) → Bool,
      clique (rpN t) (rpK t) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x : Fin (edgeCount (rpN t)) → Bool,
      (graph x).Colorable (rpK t - 1) → ¬ tau ≤ D.eval x) :
    2 ^ (2 * rpR t) ≤ D.binCount :=
  monRealDAG_clique_coloring_exp_lb_aux ht le_rfl D tau hPos hNeg

/-- **All-`n` sunflower-approximation exponential `MonRealDAG` lower bound on Clique vs. Coloring**
(after [Pudlak1997], [Razborov1985]; does not formalize the sharper `2 ^ Ω((n / log n) ^ (1 / 3))`
Alon–Boppana closure bound of Pudlák's Section 5 Theorem 6, tracked in #12269). For **every**
vertex count `n ≥ rpN 1`, over any `[LinearOrder V]` and threshold `tau : V`, every `MonRealDAG` on
`edgeCount n` inputs separating `rpK (rpT n)`-cliques from `(rpK (rpT n) - 1)`-colorable graphs
has at least `2 ^ (2 * rpR (rpT n))` binary gates, where
`n < 737280 * (Nat.log 2 n + 2) ^ 2 * rpR (rpT n) ^ 8` (explicitly witnessing a
`2 ^ Ω((n / log² n) ^ (1 / 8))` lower bound for all sufficiently large `n`). -/
public theorem monRealDAG_clique_coloring_exp_lb_of_le {n : ℕ} (hn : rpN 1 ≤ n)
    {V : Type*} [LinearOrder V]
    (D : MonRealDAG (edgeCount n) V) (tau : V)
    (hPos : ∀ x : Fin (edgeCount n) → Bool,
      clique n (rpK (rpT n)) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x : Fin (edgeCount n) → Bool,
      (graph x).Colorable (rpK (rpT n) - 1) → ¬ tau ≤ D.eval x) :
    2 ^ (2 * rpR (rpT n)) ≤ D.binCount ∧
      n < 737280 * (Nat.log 2 n + 2) ^ 2 * rpR (rpT n) ^ 8 :=
  ⟨monRealDAG_clique_coloring_exp_lb_aux (rpT_rpN 1 ▸ rpT_mono hn) (rpN_rpT_le hn) D tau hPos hNeg,
    lt_mul_log_sq_mul_rpR_rpT_pow_eight hn⟩

private theorem edgeCount_le_const_mul_rpR_rpT_pow {n : ℕ} (hn : rpN 1 ≤ n) :
    edgeCount n ≤ (2949120 * (2 * rpR (rpT n)) ^ 10) ^ 2 := by
  have ht2 : rpT n + 2 ≤ 2 * rpR (rpT n) := by
    have ht1 : 1 ≤ rpT n := rpT_rpN 1 ▸ rpT_mono hn
    have : 2 ≤ rpR (rpT n) := Nat.le_self_pow (by omega) 2
    have : rpT n ≤ rpR (rpT n) := Nat.lt_two_pow_self.le
    omega
  have hn_le : n ≤ 2949120 * (2 * rpR (rpT n)) ^ 10 := calc
    n ≤ 576 * (1280 * (rpT n + 2) ^ 2 * rpR (rpT n) ^ 8) :=
        (lt_rpN_rpT_succ hn).le.trans <|
          (rpN_succ_le _).trans (Nat.mul_le_mul_left 576 (rpN_le_mul_sq_mul_pow_eight _))
    _ ≤ 576 * (1280 * (2 * rpR (rpT n)) ^ 2 * rpR (rpT n) ^ 8) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left 1280 (Nat.pow_le_pow_left ht2 2)))
    _ = 2949120 * rpR (rpT n) ^ 10 := by ring
    _ ≤ 2949120 * (2 * rpR (rpT n)) ^ 10 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 10)
  rw [edgeCount_eq_choose, Nat.choose_two_right]
  exact ((Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))).trans
    ((sq n).symm.trans_le (Nat.pow_le_pow_left hn_le 2))

/-- For every `PolynomiallyBounded` function `f`, eventually for **all** vertex counts `n` (not
only along `rpN t`), every `MonRealDAG` on `edgeCount n` inputs over any `[LinearOrder V]`
separating `rpK (rpT n)`-cliques from `(rpK (rpT n) - 1)`-colorable graphs satisfies
`f (edgeCount n) < D.binCount`. -/
public theorem eventually_lt_binCount_monRealDAG_cliqueColoring {f : ℕ → ℕ}
    (hf : PolynomiallyBounded f) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ {V : Type*} [LinearOrder V]
      (D : MonRealDAG (edgeCount n) V) (tau : V),
      (∀ x, clique n (rpK (rpT n)) x = true → tau ≤ D.eval x) →
      (∀ x, (graph x).Colorable (rpK (rpT n) - 1) → ¬ tau ≤ D.eval x) →
      f (edgeCount n) < D.binCount := by
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 hf
  have hg : PolynomiallyBounded fun m => c * ((2949120 * m ^ 10) ^ 2 + 1) ^ d := by fun_prop
  obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.1 hg.eventually_lt_two_pow
  refine ⟨rpN (m₀ + 1), fun n hn _ _ D tau hPos hNeg => ?_⟩
  have hn1 : rpN 1 ≤ n := (rpN_strictMono.monotone (by omega : 1 ≤ m₀ + 1)).trans hn
  have hm₀_le : m₀ ≤ 2 * rpR (rpT n) := by
    have : m₀ + 1 ≤ rpT n := rpT_rpN (m₀ + 1) ▸ rpT_mono hn
    have : rpT n ≤ rpR (rpT n) := Nat.lt_two_pow_self.le
    omega
  calc f (edgeCount n)
      ≤ c * (edgeCount n + 1) ^ d := hcd _
    _ ≤ c * ((2949120 * (2 * rpR (rpT n)) ^ 10) ^ 2 + 1) ^ d :=
        Nat.mul_le_mul_left c (Nat.pow_le_pow_left
          (Nat.add_le_add_right (edgeCount_le_const_mul_rpR_rpT_pow hn1) 1) d)
    _ < 2 ^ (2 * rpR (rpT n)) := hm₀ _ hm₀_le
    _ ≤ D.binCount := (monRealDAG_clique_coloring_exp_lb_of_le hn1 D tau hPos hNeg).1

/-- No `PolynomiallyBounded` function of `edgeCount (rpN t)` upper-bounds the binary-gate count of
`MonRealDAG`s separating `rpK t`-cliques from `(rpK t - 1)`-colorable graphs. -/
public theorem not_exists_polynomiallyBounded_monRealDAG_cliqueColoring :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
      ∀ t ≥ 1, ∃ (V : Type) (_ : LinearOrder V)
        (D : MonRealDAG (edgeCount (rpN t)) V) (tau : V),
        D.binCount ≤ f (edgeCount (rpN t)) ∧
        (∀ x, clique (rpN t) (rpK t) x = true → tau ≤ D.eval x) ∧
        (∀ x, (graph x).Colorable (rpK t - 1) → ¬ tau ≤ D.eval x) := by
  rintro ⟨f, hf, hfam⟩
  obtain ⟨N₀, hN₀⟩ := eventually_lt_binCount_monRealDAG_cliqueColoring hf
  obtain ⟨V, _, D, tau, hbin, hPos, hNeg⟩ := hfam (max 1 N₀) (le_max_left _ _)
  have hlt := hN₀ (rpN (max 1 N₀))
    ((le_max_right 1 N₀).trans ((Nat.le_succ _).trans (succ_le_rpN _))) D tau
    (by simpa [rpT_rpN] using hPos) (by simpa [rpT_rpN] using hNeg)
  omega

private theorem four_mul_add_one_le_two_pow_succ {x : ℕ} (hx : 4 ≤ x) :
    4 * x + 1 ≤ 2 ^ (x + 1) := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x _ ih =>
    rw [pow_succ]
    omega

/-- **Logarithmic-clique `MonRealDAG` superpolynomial lower bound** (after [Pudlak1997],
re-instantiating the dichotomy at `w = m`, `p = m ^ 3`): for every `m ≥ 11`, at clique size
`k = 4 * m ^ 2 + 1` and vertex count `n = 2 ^ k`, every `MonRealDAG` on `edgeCount n` inputs over
any `[LinearOrder V]` separating `k`-cliques from `(k - 1)`-colorable graphs has at least
`2 ^ (m ^ 3)` binary gates (`n ^ Ω(√(log n))` in `n`). -/
public theorem monRealDAG_clique_coloring_log_lb {m : ℕ} (hm : 11 ≤ m)
    {V : Type*} [LinearOrder V]
    (D : MonRealDAG (edgeCount (2 ^ (4 * m ^ 2 + 1))) V) (tau : V)
    (hPos : ∀ x : Fin (edgeCount (2 ^ (4 * m ^ 2 + 1))) → Bool,
      clique (2 ^ (4 * m ^ 2 + 1)) (4 * m ^ 2 + 1) x = true → tau ≤ D.eval x)
    (hNeg : ∀ x : Fin (edgeCount (2 ^ (4 * m ^ 2 + 1))) → Bool,
      (graph x).Colorable (4 * m ^ 2) → ¬ tau ≤ D.eval x) :
    2 ^ (m ^ 3) ≤ D.binCount := by
  have hm3 : m ^ 3 = m * m ^ 2 := by ring
  have htc : termCap (m ^ 3) m ^ 2 ≤ 2 ^ (10 * m ^ 2) := by
    have h1 := termCap_sq_le (m ^ 3) m (by omega)
    rw [show (m ^ 3) ^ 2 * m ^ 4 = m ^ 10 by ring, ← pow_mul] at h1
    have : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    have : m * (10 * m) = 10 * m ^ 2 := by ring
    nat_log
  refine binCount_ge_of_clique_coloring_core (w := m) (p := m ^ 3) (q := 2 ^ (3 * m ^ 2))
    (by nlinarith) (by omega) (by positivity) ?_ ?_ D tau hPos hNeg ?_ ?_
  · have : 4 * m ^ 2 + 1 ≤ 2 ^ (m ^ 2 + 1) := four_mul_add_one_le_two_pow_succ (by nlinarith)
    nat_log
  · have : 3 * m ≤ 4 * m ^ 2 + 1 := by nlinarith
    nat_log
  · intro b hb
    have : m ^ 3 + 10 * m ^ 2 ≤ 3 * m ^ 2 * (m + 1) := by nlinarith
    nat_log
  · intro b hb
    have : 1 + (m ^ 3 + (m + 10 * m ^ 2)) ≤ 2 * m ^ 3 := by nlinarith
    rw [show 4 ^ (m ^ 3) = 2 ^ (2 * m ^ 3) from (pow_mul 2 2 _).symm]
    nat_log

end Cslib.Logic.PL.CuttingPlanes
