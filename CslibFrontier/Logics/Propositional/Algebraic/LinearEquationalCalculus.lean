/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.CuttingPlanes
public import CslibFrontier.Logics.Propositional.LinearEquationalCalculus
public import CslibFrontier.Logics.Propositional.Resolution.CliqueColoring
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import CslibFrontier.Logics.Propositional.Resolution.ResLin
public import CslibFrontier.Logics.Propositional.SemanticDerivation
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Circuit.MapOp
import CslibFrontier.Computability.Communication.BinarySearch
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.Propositional.CuttingPlanes.CliqueColoring
import CslibFrontier.Logics.Propositional.CuttingPlanes.Interpolation
import CslibFrontier.Logics.Propositional.LinearEquationalCalculus.Interpolation
import CslibFrontier.Logics.Propositional.LineProof.SemanticDerivation
import CslibFrontier.Logics.Propositional.Resolution.SemanticDerivation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Linear Equational Calculus (`LEC`), Monotone `ℬ`-Side Semantic Interpolation, and
Resolution Theorem 6.1 via `SemanticDerivation`

This module closes the remaining feasible-interpolation clients of
`CslibFrontier/Logics/Propositional/SemanticDerivation.lean` from [Krajíček][Krajicek1997]:

1. **Monotone `ℬ`-side semantic feasible interpolation (`SemanticDerivation` dual,
   [Krajíček, Theorem 5.1][Krajicek1997]) and Cutting Planes `ℬ`-side client
   ([Krajíček, Theorem 6.4][Krajicek1997]):**
   - Via De Morgan duality on monotone circuits (`Monotone.Op`: swapping `.and ↔ .or`,
     `.const b ↦ .const (!b)` via `Circuit.mapOp`, preserving exact gate count) and
     shared-variable negation + player swapping (`Protocol.swap`), reduces `ℬ`-side
     monotone semantic interpolation (`MemLeft` + `SearchRight` on `S ∈ ℬ`, or
     `monotoneCommComplexityRight` `MCC_V` when `Models ℬ` is downward-closed in shared
     variables) directly to `IsSemanticRefutation.exists_monotone_circuit` with **exact same**
     circuit bound `(k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)`.
   - Instantiates the `ℬ`-side theorem for **Cutting Planes** when shared variables occur with
     only nonpositive coefficients in `Γ_B` (`CuttingPlanes.IsProof.exists_monotone_circuit_right`
     and `CuttingPlanes.IsProof.exists_monotone_circuit_right_of_abs_coeff_le`), bounding only the
     `Z`-side private coefficients in `ls` (applied to `CNF.cliqueColoring` via
     `CNF.eq_false_of_mem_coloring`).
2. **Krajíček Theorem 6.1 — Resolution feasible interpolation client atop
   `SemanticDerivation.lean` ([Krajíček, Theorem 6.1][Krajicek1997]):**
   - Translates canonical Resolution refutations (`CNF.IsProof`) into `IsSemanticRefutation`
     (`CNF.IsProof.isSemanticRefutation`), bounds clause `MemRight`/`MemLeft` communication by `2`
     bits and shared-variable search by `⌈log₂ w_s⌉` bits (`0` bits when each initial clause has
     at most `1` shared literal, `⌈log₂ (n + 1)⌉` bits in general), and derives general,
     `𝒜`-positive monotone, and `ℬ`-negative monotone feasible interpolation directly through
     `SemanticDerivation.lean`.
3. **Linear Equational Calculus (`LEC`) over `ℤ`/`ℚ` and Bounded Multi-Variable Width `Res(lin_R)`
   Feasible Interpolation ([Krajíček][Krajicek1997]) over `ℤ`, `ℚ`, and finite rings `ZMod p`:**
   - Reuses the library's canonical single-equation linear equational calculus
     `LinearEquation` and `LinearEquationalCalculus.rules`
     (`CslibFrontier/Logics/Propositional/LinearEquationalCalculus.lean`), whose finite-semiring
     feasible interpolation ([Krajíček, Theorem 6.3][Krajicek1997]) is proved in
     `CslibFrontier/Logics/Propositional/LinearEquationalCalculus/Interpolation.lean`, together
     with the canonical disjunctive system `ResLin.LinEq`, `ResLin.LinClause`, and `ResLin.IsProof`
     (`CslibFrontier/Logics/Propositional/Resolution/ResLin.lean`).
   - Extends canonical `LinearEquationalCalculus` (`LineProof (LinearEquationalCalculus.rules R V)`)
     to bounded-weight `ℤ` and cleared-integer-weight `ℚ` refutations
     (`LinearEquationalCalculus.exists_circuit_int`,
     `LinearEquationalCalculus.exists_circuit_rat`), and translates `ResLin.IsProof` into
     `IsSemanticRefutation` (`ResLin.IsProof.isSemanticRefutation`).
   - Splits each `ResLin.LinClause C` into single-variable/constant equations
     (`e.coeff.support.card ≤ 1`, whose `MemRight`/`MemLeft` disjunction costs at most `1` bit from
     the sender regardless of how many literals appear in `C`) and multi-variable linear equations
     (`C_lin := C.filter fun e => 2 ≤ e.coeff.support.card`), proving exact communication bounds:
     * Over any finite ring `R` (in particular `ZMod p`, `p ≥ 2`):
       `C_lin.card · ⌈log₂ |R|⌉ + 2` bits for a linear clause `C`.
     * Over `ℤ` (coefficients `|a_v| ≤ M`) and `ℚ` (cleared integer coefficients `|a_v| ≤ M`):
       `⌈log₂ (2 M |Y| + 1)⌉ + 1` bits per single `LinearEquation`
       (`C_lin.card · ⌈log₂ (2 M |Y| + 1)⌉ + 2` for a linear clause `C`) and
       `⌈log₂ n⌉ · (⌈log₂ (2 M₀ n + 1)⌉ + 1)` bits for binary search on `≠` over `Fin n`.
   - Proves feasible interpolation for canonical `LinearEquationalCalculus` over `ℤ` and `ℚ`, and
     general plus monotone (`𝒜`-side & `ℬ`-side) feasible interpolation for `ResLin.IsProof`
     (and arbitrary 2-premise semantic refutations whose lines are `ResLin.LinClause`s over
     `ZMod p`).
   - Proves non-vacuity (`ResLin.exists_isProof_multiVar_zero_of_isProof`,
     `ResLin.exists_isProof_multiVar_zero_cliqueColoring`): every Resolution refutation compiles
     into a `ResLin.IsProof` refutation with `C_lin.card = 0` on every line, so bounding
     `C_lin.card ≤ d` is genuinely non-vacuous on `CNF.cliqueColoring` for every `d ≥ 0` and
     every `M ≥ 0` while allowing up to `d` arbitrary multi-variable linear equations per clause.
4. **Unconditional exponential bounded multi-variable width `Res(lin_R)` / disjunctive `LEC` lower
   bounds on `CNF.cliqueColoring`:**
   - Combines monotone feasible interpolation with Alon–Boppana
     (`Monotone.two_pow_lt_size_of_separates_sqrt`) to prove explicit `2 ^ Ω(n^{1/4})` line-count
     lower bounds and asymptotic superpolynomial exclusions on `CNF.cliqueColoring` for
     `ResLin.IsProof` refutations with at most `d` multi-variable equations per line over `ZMod p`,
     `ℤ`, and `ℚ`.

## Scope and citation note

Pure single-equation `LEC` (`LineProof (LinearEquationalCalculus.rules R V)`) admits non-monotone
feasible interpolation over finite semirings
(`CslibFrontier/Logics/Propositional/LinearEquationalCalculus/Interpolation.lean`,
[Krajíček, Theorem 6.3][Krajicek1997]) and, with bounded integer or cleared-integer weights, over
`ℤ` and `ℚ` (`LinearEquationalCalculus.exists_circuit_int`,
`LinearEquationalCalculus.exists_circuit_rat`, following the remark after Theorem 6.3); because a
single equality `∑ a_i x_i = b` with `a_i ≠ 0` is never upward-closed in `x_i`, monotone feasible
interpolation and exponential `CNF.cliqueColoring` lower bounds apply to disjunctive / semantic
linear-equation refutations of CNFs (`ResLin.IsProof` or 2-premise semantic derivations with
`(C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d`) whose initial clauses have positive-only
(`𝒜`) or negative-only (`ℬ`) shared occurrences, in the bounded multi-variable width and
bounded-coefficient (or bounded-modulus) regime `4 * t + 2 < ⌊n^{1/4}⌋ / 2`. Theorem-level
locators verified in this library (`Definition 4.3`, `Theorem 5.1`, `Theorem 6.1`, `Theorem 6.3`,
`Theorem 6.4`, `Section 7`, `Corollary 7.3`) follow `SemanticDerivation.lean`,
`CslibFrontier/Logics/Propositional/LinearEquationalCalculus/Interpolation.lean`, and
`CslibFrontier/Logics/Propositional/CuttingPlanes/Interpolation.lean`.

## Main definitions

* `Cslib.Logic.PL.SemanticDerivation.SearchRight`,
  `Cslib.Logic.PL.SemanticDerivation.monotoneCommComplexityRight`: dual `ℬ`-side search and
  monotone communication complexity `MCC_V` [Krajíček, Definition 4.3][Krajicek1997].
* `Cslib.Logic.PL.ResLin.LinEq.relabel`, `Cslib.Logic.PL.ResLin.LinEq.HasClearedWeight`: variable
  relabelling and cleared-integer-weight predicate on `ResLin.LinEq`.

## Main results

* `Cslib.Logic.PL.IsSemanticRefutation.exists_monotone_circuit_right`,
  `Cslib.Logic.PL.IsSemanticRefutation.exists_monotone_circuit_of_monotoneCommComplexityRight_le`:
  monotone `ℬ`-side semantic feasible interpolation [Krajíček, Theorem 5.1][Krajicek1997].
* `Cslib.Logic.PL.CuttingPlanes.IsProof.exists_monotone_circuit_right`,
  `Cslib.Logic.PL.CuttingPlanes.IsProof.exists_monotone_circuit_right_of_abs_coeff_le`,
  `Cslib.Logic.PL.CuttingPlanes.exists_separates_of_isProof_cliqueColoring_right`:
  `ℬ`-side monotone Cutting Planes interpolation [Krajíček, Theorem 6.4][Krajicek1997].
* `Cslib.Logic.PL.CNF.IsProof.exists_circuit_via_semanticDerivation`,
  `Cslib.Logic.PL.CNF.IsProof.exists_monotone_circuit_of_positive_via_semanticDerivation`,
  `Cslib.Logic.PL.CNF.IsProof.exists_monotone_circuit_of_negative_via_semanticDerivation`:
  Krajíček Theorem 6.1 Resolution feasible interpolation via `SemanticDerivation.lean`.
* `Cslib.Logic.PL.LinearEquationalCalculus.exists_circuit_int`,
  `Cslib.Logic.PL.LinearEquationalCalculus.exists_circuit_rat`: bounded-weight feasible
  interpolation for canonical `LinearEquationalCalculus` over `ℤ` and `ℚ`.
* `Cslib.Logic.PL.ResLin.IsProof.exists_circuit_of_fintype`,
  `Cslib.Logic.PL.ResLin.IsProof.exists_monotone_circuit_of_fintype`,
  `Cslib.Logic.PL.ResLin.IsProof.exists_monotone_circuit_right_of_fintype`,
  `Cslib.Logic.PL.ResLin.IsProof.exists_monotone_circuit_zmod`,
  `Cslib.Logic.PL.ResLin.exists_monotone_circuit_of_semanticRefutation_linClause_zmod`,
  `Cslib.Logic.PL.ResLin.IsProof.exists_monotone_circuit_int`,
  `Cslib.Logic.PL.ResLin.IsProof.exists_monotone_circuit_rat`,
  `Cslib.Logic.PL.ResLin.exists_isProof_multiVar_zero_of_isProof`,
  `Cslib.Logic.PL.ResLin.exists_isProof_multiVar_zero_cliqueColoring`,
  `Cslib.Logic.PL.ResLin.two_pow_div_eight_lt_length_cliqueColoring_zmod`,
  `Cslib.Logic.PL.ResLin.two_pow_div_eight_lt_length_cliqueColoring_int`,
  `Cslib.Logic.PL.ResLin.two_pow_div_eight_lt_length_cliqueColoring_rat`,
  `Cslib.Logic.PL.ResLin.not_exists_polynomiallyBounded_refutation_cliqueColoring_zmod`,
  `Cslib.Logic.PL.ResLin.not_exists_polynomiallyBounded_refutation_cliqueColoring_int`,
  `Cslib.Logic.PL.ResLin.not_exists_polynomiallyBounded_refutation_cliqueColoring_rat`:
  feasible interpolation, non-vacuous zero-multi-variable compilation of Resolution proofs, and
  exponential `2 ^ Ω(n^{1/4})` `CNF.cliqueColoring` lower bounds for bounded multi-variable width
  `Res(lin_R)` / disjunctive `LEC` over `ZMod p`, `ℤ`, and `ℚ`.

## References

* [N. Alon, R. B. Boppana, *The monotone circuit complexity of Boolean functions*][AlonBoppana1987]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
-/

public section

open Finset Cslib Cslib.Communication Cslib.Circuits Cslib.Circuits.Clique
open Cslib.BitString.Graph Cslib.Logic.PL.SemanticDerivation

namespace Cslib.Logic.PL

/-! ### Part 1: Monotone `ℬ`-Side Semantic Feasible Interpolation and Cutting Planes Client -/

section MonotoneRightSemantic

/-! #### De Morgan duality for monotone circuits -/

private def dualMonotoneOp : Monotone.Op → Monotone.Op
  | .const b => .const (!b)
  | .and => .or
  | .or => .and

private def dualMonotoneHom : Monotone.signature.Hom Monotone.signature where
  toFun := dualMonotoneOp
  arity_eq
    | .const _ => rfl
    | .and => rfl
    | .or => rfl

private theorem eval_dualMonotone_op (op : Monotone.Op)
    (x : Fin (Monotone.signature.Arity op) → Bool) :
    Monotone.interpretation (dualMonotoneHom op)
        (fun a => !(x (Fin.cast (dualMonotoneHom.arity_eq op) a))) =
      !(Monotone.interpretation op x) := by
  cases op with
  | const b => change (!b) = (!b); rfl
  | and => change (!(x 0) || !(x 1)) = !(x 0 && x 1); cases x 0 <;> cases x 1 <;> rfl
  | or => change (!(x 0) && !(x 1)) = !(x 0 || x 1); cases x 0 <;> cases x 1 <;> rfl

private theorem eval_mapOp_dualMonotone {n g : ℕ} (p : Program Monotone.signature n g)
    (u : Fin n → Bool) :
    (p.mapOp dualMonotoneHom).eval Monotone.interpretation u =
      fun k => !(p.eval Monotone.interpretation (fun i => !(u i)) k) := by
  induction p with
  | empty => funext k; exact k.elim0
  | gate p line ih =>
    funext k
    induction k using Fin.lastCases with
    | last =>
      rw [Program.mapOp_gate, Program.eval_gate_last, Program.eval_gate_last, ih]
      have hwire : ∀ w : Wire n _,
          Wire.elim u (fun j => !(p.eval Monotone.interpretation (fun i => !(u i)) j)) w =
            !(Wire.elim (fun i => !(u i))
              (p.eval Monotone.interpretation (fun i => !(u i))) w) := fun w => by
        cases w <;> simp [Wire.elim]
      change Monotone.interpretation (dualMonotoneHom line.op)
          (fun a => Wire.elim u (fun j => !(p.eval Monotone.interpretation (fun i => !(u i)) j))
            (line.wires (Fin.cast (dualMonotoneHom.arity_eq line.op) a))) =
        !(Monotone.interpretation line.op
          (fun a => Wire.elim (fun i => !(u i))
            (p.eval Monotone.interpretation (fun i => !(u i))) (line.wires a)))
      simpa only [hwire] using eval_dualMonotone_op line.op fun a =>
        Wire.elim (fun i => !(u i)) (p.eval Monotone.interpretation (fun i => !(u i)))
          (line.wires a)
    | cast k =>
      rw [Program.mapOp_gate, Program.eval_gate_castSucc, Program.eval_gate_castSucc, ih]

/-- De Morgan dual of a monotone circuit `C`: swaps `.and ↔ .or` and `.const b ↦ .const (!b)`,
preserving gate count while evaluating to `!(C.eval (!u))`. -/
private def dualMonotoneCircuit {n m : ℕ} (C : Circuit Monotone.signature n m) :
    Circuit Monotone.signature n m :=
  C.mapOp dualMonotoneHom

private theorem size_dualMonotoneCircuit {n m : ℕ} (C : Circuit Monotone.signature n m) :
    (dualMonotoneCircuit C).size = C.size :=
  Circuit.size_mapOp C

private theorem eval_dualMonotoneCircuit {n m : ℕ} (C : Circuit Monotone.signature n m)
    (u : Fin n → Bool) (j : Fin m) :
    (dualMonotoneCircuit C).eval Monotone.interpretation u j =
      !(C.eval Monotone.interpretation (fun i => !(u i)) j) := by
  change Wire.elim u
      ((C.program.mapOp dualMonotoneHom).eval Monotone.interpretation u) (C.outputs j) =
    !(Wire.elim (fun i => !(u i))
      (C.program.eval Monotone.interpretation (fun i => !(u i))) (C.outputs j))
  rw [eval_mapOp_dualMonotone]
  cases C.outputs j <;> simp [Wire.elim]

/-! #### `ℬ`-side search, `MCC_V`, and duality reduction -/

namespace SemanticDerivation

variable {X Y Z : Type*}

/-- The dual **search problem** at an initial set `S` of `ℬ` [Krajíček, Theorem 5.1][Krajicek1997]:
if `(v, r)` lies in `S` and `(u, r)` does not, the answer is a coordinate `i` with `R u v i`. -/
@[expose] def SearchRight (S : Set (X ⊕ Z → Bool)) (R : (X → Bool) → (X → Bool) → X → Prop)
    (a : (X → Bool) × (Y → Bool)) (b : (X → Bool) × (Z → Bool)) (o : Option X) : Prop :=
  Sum.elim b.1 b.2 ∈ S → Sum.elim a.1 b.2 ∉ S → ∃ i ∈ o, R a.1 b.1 i

/-- The dual **monotone communication complexity** `MCC_V(D)` with respect to `V` (the `ℬ` side)
[Krajíček, Definition 4.3][Krajicek1997]: the larger of `CC(D)` and the number of bits needed,
when `(v, q, r) ∈ D` and `(u, q, r) ∉ D`, to either find `i` with `u i = 1` and `v i = 0` (answer
`some i`) or learn that `(v', q, r) ∉ D` for some `v' ≤ v` (answer `none`). -/
@[expose] noncomputable def monotoneCommComplexityRight (D : Set (X ⊕ (Y ⊕ Z) → Bool)) : ℕ∞ :=
  max (commComplexity D)
    (Protocol.ecomplexity (fun (a : (X → Bool) × (Y → Bool)) (b : (X → Bool) × (Z → Bool))
        (o : Option X) => MemRight D a b → ¬ MemLeft D a b →
      o.elim (∃ v', v' ≤ b.1 ∧ ¬ MemRight D a (v', b.2)) fun i => a.1 i = true ∧ b.1 i = false)
      Set.univ Set.univ)

theorem ecomplexity_memLeft_le_commComplexity (D : Set (X ⊕ (Y ⊕ Z) → Bool)) :
    Protocol.ecomplexity (Decides (MemLeft D)) Set.univ Set.univ ≤ commComplexity D :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem commComplexity_le_monotoneCommComplexityRight (D : Set (X ⊕ (Y ⊕ Z) → Bool)) :
    commComplexity D ≤ monotoneCommComplexityRight D :=
  le_max_left _ _

end SemanticDerivation

/-- Negate shared coordinates and swap the two private variable blocks `Y` and `Z`. -/
private def flipShared {X Y Z : Type*} (σ : X ⊕ (Z ⊕ Y) → Bool) : X ⊕ (Y ⊕ Z) → Bool
  | .inl i => !(σ (.inl i))
  | .inr (.inl y) => σ (.inr (.inr y))
  | .inr (.inr z) => σ (.inr (.inl z))

/-- Negate shared coordinates on a one-sided set of assignments. -/
private def flipOneSide {X W : Type*} (S : Set (X ⊕ W → Bool)) : Set (X ⊕ W → Bool) :=
  {τ | (fun | .inl i => !(τ (.inl i)) | .inr w => τ (.inr w)) ∈ S}

private theorem flipShared_sumElim {X Y Z : Type*} (x : X → Bool) (r : Z → Bool) (q : Y → Bool) :
    flipShared (Sum.elim x (Sum.elim r q)) = Sum.elim (fun i => !(x i)) (Sum.elim q r) := by
  funext w
  rcases w with i | (y | z) <;> rfl

private theorem preimage_flipShared_leftCylinder {X Y Z : Type*} (S : Set (X ⊕ Y → Bool)) :
    flipShared ⁻¹' (leftCylinder (Z := Z) S) = rightCylinder (flipOneSide S) :=
  Set.ext fun σ => by
    simp only [Set.mem_preimage, leftCylinder, rightCylinder, flipOneSide, Set.mem_ofPred_eq]
    exact iff_of_eq <| congrArg (· ∈ S) <| funext fun | .inl _ | .inr _ => rfl

private theorem preimage_flipShared_rightCylinder {X Y Z : Type*} (S : Set (X ⊕ Z → Bool)) :
    flipShared ⁻¹' (rightCylinder (Y := Y) S) = leftCylinder (flipOneSide S) :=
  Set.ext fun σ => by
    simp only [Set.mem_preimage, leftCylinder, rightCylinder, flipOneSide, Set.mem_ofPred_eq]
    exact iff_of_eq <| congrArg (· ∈ S) <| funext fun | .inl _ | .inr _ => rfl

private theorem sumElim_comp_swap {X Y Z : Type*} (u : X → Bool) (q : Y → Bool) (r : Z → Bool) :
    Sum.elim u (Sum.elim r q) ∘ Sum.map id Sum.swap = Sum.elim u (Sum.elim q r) := by
  funext w; rcases w with _ | (_ | _) <;> rfl

private theorem ecomplexity_memLeft_of_memRight_swap {n : ℕ} {Y Z : Type*} {t : ℕ}
    {D : Set (Fin n ⊕ (Y ⊕ Z) → Bool)} {D' : Set (Fin n ⊕ (Z ⊕ Y) → Bool)}
    {A : Set ((Fin n → Bool) × (Y → Bool))} {B : Set ((Fin n → Bool) × (Z → Bool))}
    (hiff : ∀ u q r, Sum.elim u (Sum.elim r q) ∈ D' ↔ Sum.elim u (Sum.elim q r) ∈ D)
    (h : Protocol.ecomplexity (Decides (MemRight D')) B A ≤ t) :
    Protocol.ecomplexity (Decides (MemLeft D)) A B ≤ t := by
  obtain ⟨p, hp, hd⟩ := Protocol.ecomplexity_le_iff.1 h
  refine (Protocol.ecomplexity_le_depth (p := p.swap) ?_).trans (by
    simp only [Protocol.depth_swap]; exact_mod_cast hd)
  intro a ha b hb
  simpa only [Protocol.run_swap, Decides, MemLeft, MemRight, hiff] using hp b hb a ha

private theorem mem_flipOneSide_sumElim {X W : Type*} {S : Set (X ⊕ W → Bool)}
    {u : X → Bool} {w : W → Bool} :
    Sum.elim u w ∈ flipOneSide S ↔ Sum.elim (fun i => !(u i)) w ∈ S := by
  simp only [flipOneSide, Set.mem_ofPred_eq]
  have heq : (fun | .inl i => !(Sum.elim u w (.inl i)) | .inr y => Sum.elim u w (.inr y)) =
      Sum.elim (fun i => !(u i)) w := by
    funext v; rcases v with i | y <;> rfl
  rw [heq]

private theorem mem_models_flipOneSide {X W : Type*} {𝒮 : Set (Set (X ⊕ W → Bool))}
    {x : X → Bool} {w : W → Bool} :
    (x, w) ∈ Models (flipOneSide '' 𝒮) ↔ ((fun i => !(x i)), w) ∈ Models 𝒮 := by
  simp only [Models, Set.mem_ofPred_eq, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, mem_flipOneSide_sumElim]

private theorem ecomplexity_comap_flip_swap {n t : ℕ} {Y Z α : Type*}
    {R : ((Fin n → Bool) × (Y → Bool)) → ((Fin n → Bool) × (Z → Bool)) → α → Prop}
    {R' : ((Fin n → Bool) × (Z → Bool)) → ((Fin n → Bool) × (Y → Bool)) → α → Prop}
    {𝒜 : Set (Set (Fin n ⊕ Y → Bool))} {ℬ : Set (Set (Fin n ⊕ Z → Bool))}
    (h : Protocol.ecomplexity R (Models 𝒜) (Models ℬ) ≤ t)
    (himpl : ∀ a' b' o,
      R (fun i => !(b'.1 i), b'.2) (fun i => !(a'.1 i), a'.2) o → R' a' b' o) :
    Protocol.ecomplexity R' (Models (flipOneSide '' ℬ)) (Models (flipOneSide '' 𝒜)) ≤ t := by
  obtain ⟨p, hp, hd⟩ := Protocol.ecomplexity_le_iff.1 h
  let p' : Protocol ((Fin n → Bool) × (Z → Bool)) ((Fin n → Bool) × (Y → Bool)) α :=
    p.swap.comap (fun a' => (fun i => !(a'.1 i), a'.2))
      (fun b' => (fun i => !(b'.1 i), b'.2))
  refine (Protocol.ecomplexity_le_depth (p := p') ?_).trans (by
    simp only [p', Protocol.depth_comap, Protocol.depth_swap]; exact_mod_cast hd)
  intro a' ha' b' hb'
  simp only [p', Protocol.run_comap, Protocol.run_swap]
  exact himpl a' b' _ (hp _ (mem_models_flipOneSide.mp hb') _ (mem_models_flipOneSide.mp ha'))

/-- **Monotone `ℬ`-side interpolation for semantic refutations** [Krajíček, Theorem 5.1]
[Krajicek1997]: dual to `IsSemanticRefutation.exists_monotone_circuit`, deciding `MemLeft (D j)`
at every line and running `SearchRight S ExceedsAt` only at `ℬ`-cylinders yields a monotone
circuit of size at most `(k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` that is true on shared parts of
`Models 𝒜` and false on shared parts of `Models ℬ`. -/
theorem IsSemanticRefutation.exists_monotone_circuit_right {n k t : ℕ} {Y Z : Type*}
    {𝒜 : Set (Set (Fin n ⊕ Y → Bool))} {ℬ : Set (Set (Fin n ⊕ Z → Bool))}
    {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (initSets 𝒜 ℬ) D)
    (hmem : ∀ j, Protocol.ecomplexity (Decides (MemLeft (D j))) (Models 𝒜) (Models ℬ) ≤ t)
    (hsearch : ∀ j, ∀ S ∈ ℬ, rightCylinder S = D j →
      Protocol.ecomplexity (SearchRight S ExceedsAt) (Models 𝒜) (Models ℬ) ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (u, q) ∈ Models 𝒜 → C.eval Monotone.interpretation u 0 = true) ∧
      ∀ v r, (v, r) ∈ Models ℬ → C.eval Monotone.interpretation v 0 = false := by
  let 𝒜' : Set (Set (Fin n ⊕ Z → Bool)) := flipOneSide '' ℬ
  let ℬ' : Set (Set (Fin n ⊕ Y → Bool)) := flipOneSide '' 𝒜
  let D' : Fin k → Set (Fin n ⊕ (Z ⊕ Y) → Bool) := fun j => flipShared ⁻¹' (D j)
  have hD' : IsSemanticRefutation (initSets 𝒜' ℬ') D' := by
    refine ⟨fun j => ?_, let ⟨j₀, hj₀⟩ := hD.2; ⟨j₀, by simp [D', hj₀]⟩⟩
    rcases hD.1 j with (⟨S, hS, hSD⟩ | ⟨S, hS, hSD⟩) | huniv | ⟨i₁, i₂, h₁, h₂, hsub⟩
    · refine Or.inl (Or.inr ⟨flipOneSide S, ⟨S, hS, rfl⟩, ?_⟩)
      rw [← preimage_flipShared_leftCylinder, hSD]
    · refine Or.inl (Or.inl ⟨flipOneSide S, ⟨S, hS, rfl⟩, ?_⟩)
      rw [← preimage_flipShared_rightCylinder, hSD]
    · exact Or.inr (Or.inl (by simp [D', huniv]))
    · exact Or.inr (Or.inr ⟨i₁, i₂, h₁, h₂, fun σ hσ => hsub hσ⟩)
  have hmem' : ∀ j, Protocol.ecomplexity (Decides (MemRight (D' j))) (Models 𝒜') (Models ℬ') ≤ t :=
    fun j => ecomplexity_comap_flip_swap (hmem j) fun a' b' o hrun => by
      simpa only [Decides, MemLeft, MemRight, D', Set.mem_preimage, flipShared_sumElim] using hrun
  have hsearch' : ∀ j, ∀ S' ∈ 𝒜', leftCylinder S' = D' j →
      Protocol.ecomplexity (Search S' ExceedsAt) (Models 𝒜') (Models ℬ') ≤ t := by
    intro j S' hS' hSD'
    obtain ⟨S, hS, rfl⟩ := hS'
    have hSD : rightCylinder (Y := Y) S = D j := by
      ext σ
      have hinv : ∃ τ : Fin n ⊕ (Z ⊕ Y) → Bool, flipShared τ = σ :=
        ⟨fun | .inl i => !(σ (.inl i)) | .inr (.inl z) => σ (.inr (.inr z))
             | .inr (.inr y) => σ (.inr (.inl y)),
          funext fun | .inl i => Bool.not_not _ | .inr (.inl _) | .inr (.inr _) => rfl⟩
      obtain ⟨τ, rfl⟩ := hinv
      have h1 : τ ∈ leftCylinder (flipOneSide S) ↔ τ ∈ D' j := by rw [hSD']
      rwa [← preimage_flipShared_rightCylinder] at h1
    refine ecomplexity_comap_flip_swap (hsearch j S hS hSD) fun a' b' o hrun h1 h2 => ?_
    obtain ⟨i, hi, hEx⟩ := hrun (mem_flipOneSide_sumElim.mp h1)
      (fun h => h2 (mem_flipOneSide_sumElim.mpr h))
    refine ⟨i, hi, ?_⟩
    simp only [ExceedsAt, Bool.not_eq_true', Bool.not_eq_false'] at hEx ⊢
    exact ⟨hEx.2, hEx.1⟩
  obtain ⟨C', hsize', hU', hV'⟩ := hD'.exists_monotone_circuit hmem' hsearch'
  refine ⟨dualMonotoneCircuit C', (size_dualMonotoneCircuit C').le.trans hsize', fun u q hq => ?_,
    fun v r hr => ?_⟩
  · rw [eval_dualMonotoneCircuit, hV' (fun i => !(u i)) q
      (mem_models_flipOneSide.mpr (by simpa [Bool.not_not] using hq))]; rfl
  · rw [eval_dualMonotoneCircuit, hU' (fun i => !(v i)) r
      (mem_models_flipOneSide.mpr (by simpa [Bool.not_not] using hr))]; rfl

/-- **Krajíček's monotone `ℬ`-side interpolation theorem for semantic derivations**
[Krajíček, Theorem 5.1][Krajicek1997]: if `Models ℬ` is downward closed in the shared variables
(`(v, r) ∈ Models ℬ → v' ≤ v → (v', r) ∈ Models ℬ`) and every line of `D` has
`monotoneCommComplexityRight (D j) ≤ t`, then a monotone circuit of size at most
`(k · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` separates `Models 𝒜` from `Models ℬ`. -/
theorem IsSemanticRefutation.exists_monotone_circuit_of_monotoneCommComplexityRight_le
    {n k t : ℕ} {Y Z : Type*} {𝒜 : Set (Set (Fin n ⊕ Y → Bool))}
    {ℬ : Set (Set (Fin n ⊕ Z → Bool))} {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (initSets 𝒜 ℬ) D)
    (hmono : ∀ v v' r, (v, r) ∈ Models ℬ → v' ≤ v → (v', r) ∈ Models ℬ)
    (hmcc : ∀ j, monotoneCommComplexityRight (D j) ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (u, q) ∈ Models 𝒜 → C.eval Monotone.interpretation u 0 = true) ∧
      ∀ v r, (v, r) ∈ Models ℬ → C.eval Monotone.interpretation v 0 = false := by
  refine hD.exists_monotone_circuit_right (fun j => ?_) fun j S hS hSD => ?_
  · exact (Protocol.ecomplexity_mono (Set.subset_univ _) (Set.subset_univ _)).trans
      ((ecomplexity_memLeft_le_commComplexity _).trans
        ((commComplexity_le_monotoneCommComplexityRight _).trans (hmcc j)))
  · obtain ⟨p, hp, hd⟩ := Protocol.ecomplexity_le_iff.1 ((le_max_right _ _).trans (hmcc j) :)
    refine (Protocol.ecomplexity_le_depth (p := p) ?_).trans (by exact_mod_cast hd)
    intro a _ b hb h1 h2
    have hrun := hp a trivial b trivial (by rwa [MemRight, ← hSD, mem_rightCylinder])
      (by rwa [MemLeft, ← hSD, mem_rightCylinder])
    cases ho : p.run a b <;> rw [ho] at hrun
    · obtain ⟨v', hv', hn⟩ := hrun
      rw [MemRight, ← hSD, mem_rightCylinder] at hn
      exact absurd (hmono b.1 v' b.2 hb hv' S hS) hn
    · exact ⟨_, rfl, hrun⟩

/-! #### Cutting Planes `ℬ`-side monotone interpolation -/

section CuttingPlanesRight

private theorem sum_coeff_mem_Icc {ι : Type*} [Fintype ι] {a : ι → ℤ} {M : ℕ}
    (ha : ∀ i, |a i| ≤ M) (σ : ι → Bool) :
    (∑ i, a i * (σ i).toInt) ∈ Finset.Icc (-((M * Fintype.card ι : ℕ) : ℤ))
      ((M * Fintype.card ι : ℕ) : ℤ) := by
  refine Finset.mem_Icc.2 (abs_le.1 ?_)
  have h : ∀ i ∈ (univ : Finset ι), |a i * (σ i).toInt| ≤ M := fun i _ => by
    cases σ i <;> simp [ha i]
  simpa [mul_comm] using (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

private theorem sum_coeff_ite_mem_Icc {ι : Type*} [Fintype ι] {a : ι → ℤ} {M : ℕ}
    (ha : ∀ i, |a i| ≤ M) (σ : ι → Bool) :
    (∑ i, a i * (if σ i then (1 : ℤ) else 0)) ∈
      Finset.Icc (-((M * Fintype.card ι : ℕ) : ℤ)) ((M * Fintype.card ι : ℕ) : ℤ) := by
  convert sum_coeff_mem_Icc ha σ using 2 with i
  cases σ i <;> simp

private theorem list_sum_mem_Icc {ι : Type*} (h : ι → ℤ) {M L : ℕ} (hh : ∀ i, |h i| ≤ M)
    {l : List ι} (hl : l.length ≤ L) :
    (l.map h).sum ∈ Finset.Icc (-((M * L : ℕ) : ℤ)) ((M * L : ℕ) : ℤ) := by
  refine Finset.mem_Icc.2 (abs_le.1 ?_)
  have hlen : |(l.map h).sum| ≤ (M : ℤ) * l.length := by
    clear hl
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add,
        mul_one, add_comm ((M : ℤ) * l.length)]
      exact (abs_add_le _ _).trans (add_le_add (hh i) ih)
  exact hlen.trans (by
    push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (Nat.cast_nonneg _))

private theorem card_Icc_neg_mul (M k : ℕ) :
    (Finset.Icc (-((M * k : ℕ) : ℤ)) ((M * k : ℕ) : ℤ)).card = 2 * M * k + 1 := by
  rw [Int.card_Icc, Nat.mul_assoc]; omega

private theorem exists_sublist_rel_Icc {X Y ι : Type*} {M L : ℕ} (f : X → ι → ℤ) (g : Y → ι → ℤ)
    (hf : ∀ x i, |f x i| ≤ M) (rel : ℤ → ℤ → Prop) (l : List ι)
    (hl : l.length ≤ L) :
    ∃ p : Protocol X Y Bool, p.depth ≤ Nat.clog 2 (2 * M * L + 1) + 1 ∧
      ∀ x y, p.run x y = true ↔ rel (l.map (g y)).sum (l.map (f x)).sum := by
  classical
  let K : ℕ := M * L
  have h := Protocol.ecomplexityFun_le_clog_card_finset_succ (Finset.Icc (-(K : ℤ)) K)
    (fun x => (l.map (f x)).sum) (fun x => list_sum_mem_Icc (f x) (hf x) hl)
    fun w y => decide (rel (l.map (g y)).sum w)
  rw [card_Icc_neg_mul] at h
  obtain ⟨p, hp, hd⟩ := Protocol.ecomplexityFun_le_iff.1 (by exact_mod_cast h)
  exact ⟨p, hd, fun x y => by simp [hp]⟩

private theorem cp_holds_sum_elim_sum_elim_iff {n : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]
    (I : Ineq (Fin n ⊕ (Y ⊕ Z))) (v : Fin n → Bool) (q : Y → Bool) (r : Z → Bool) :
    I.Holds (Sum.elim v (Sum.elim q r)) ↔
      I.bound ≤ (∑ i, I.coeff (.inl i) * (v i).toInt + ∑ y, I.coeff (.inr (.inl y)) *
        (q y).toInt) + ∑ z, I.coeff (.inr (.inr z)) * (r z).toInt := by
  rw [Ineq.Holds, Ineq.lhs_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← add_assoc]

private theorem cp_holds_sum_elim_iff {n : ℕ} {Z : Type*} [Fintype Z] (E : Ineq (Fin n ⊕ Z))
    (u : Fin n → Bool) (r : Z → Bool) :
    E.Holds (Sum.elim u r) ↔ E.bound ≤ ∑ i, E.coeff (.inl i) * (u i).toInt +
      ∑ z, E.coeff (.inr z) * (r z).toInt := by
  rw [Ineq.Holds, Ineq.lhs_eq_sum, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]

/-- Deciding `MemLeft {σ | I.Holds σ}` (`(u, q, r)` satisfies `I`): Bob sends the `Z`-contribution
in `⌈log₂ (2 M |Z| + 1)⌉` bits and Alice answers. -/
theorem CuttingPlanes.ecomplexity_memLeft_holds_le {n : ℕ} {Y Z : Type*} [Finite Y] [Fintype Z]
    (I : Ineq (Fin n ⊕ (Y ⊕ Z))) {M : ℕ} (hM : ∀ z, |I.coeff (.inr (.inr z))| ≤ M)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemLeft {σ | I.Holds σ})) A B ≤
      Nat.clog 2 (2 * M * Fintype.card Z + 1) + 1 := by
  classical
  have := Fintype.ofFinite Y
  let K : ℕ := M * Fintype.card Z
  have h := Protocol.ecomplexityFun_le_clog_card_finset_succ (Finset.Icc (-(K : ℤ)) K)
    (fun b : (Fin n → Bool) × (Z → Bool) => ∑ z, I.coeff (.inr (.inr z)) * (b.2 z).toInt)
    (fun b => sum_coeff_mem_Icc hM b.2)
    (fun w (a : (Fin n → Bool) × (Y → Bool)) => decide (I.bound ≤
      (∑ i, I.coeff (.inl i) * (a.1 i).toInt + ∑ y, I.coeff (.inr (.inl y)) * (a.2 y).toInt) + w))
  rw [card_Icc_neg_mul] at h
  obtain ⟨p, hp, hd⟩ := Protocol.ecomplexityFun_le_iff.1 (by exact_mod_cast h)
  refine (Protocol.ecomplexity_le_depth (p := p.swap) ?_).trans (by
    simp only [Protocol.depth_swap]; exact_mod_cast hd)
  intro a _ b _
  simp only [Protocol.run_swap, hp, Decides, decide_eq_true_eq, MemLeft, Set.mem_ofPred_eq,
    cp_holds_sum_elim_sum_elim_iff]

/-- Search at an inequality `E ∈ Γ_B` with nonpositive shared coefficients: if `(v, r)` holds at `E`
and `(u, r)` does not, binary search finds `i` with `E_i u_i < E_i v_i`, hence `u_i = 1, v_i = 0`
(`ExceedsAt u v i`). -/
theorem CuttingPlanes.ecomplexity_searchRight_holds_le {n : ℕ} {Y Z : Type*} [Finite Z]
    (E : Ineq (Fin n ⊕ Z)) {M₀ : ℕ} (hneg : ∀ i, E.coeff (.inl i) ≤ 0)
    (hM₀ : ∀ i, |E.coeff (.inl i)| ≤ M₀)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (SearchRight {σ | E.Holds σ} ExceedsAt) A B ≤
      Nat.clog 2 n * (Nat.clog 2 (2 * M₀ * n + 1) + 1) := by
  classical
  have := Fintype.ofFinite Z
  set f : (Fin n → Bool) × (Z → Bool) → Fin n → ℤ := fun b i => E.coeff (.inl i) * (b.1 i).toInt
  set g : (Fin n → Bool) × (Y → Bool) → Fin n → ℤ := fun a i => E.coeff (.inl i) * (a.1 i).toInt
  have hf : ∀ b i, |f b i| ≤ M₀ := fun b i => by
    simp only [f, abs_mul]; cases b.1 i <;> simp [hM₀ i]
  obtain ⟨p, hd, hp⟩ := Protocol.exists_search_lt f g n _
    (fun l hl => exists_sublist_rel_Icc f g hf (· < ·) l hl) (List.finRange n) (by simp)
  rw [List.length_finRange] at hd
  refine (Protocol.ecomplexity_le_depth (p := p.swap) ?_).trans (by
    simp only [Protocol.depth_swap]; exact_mod_cast hd)
  intro a _ b _ h1 h2
  simp only [Set.mem_ofPred_eq, cp_holds_sum_elim_iff] at h1 h2
  obtain ⟨i, hi, hlt⟩ := hp b a (by simp only [f, g, ← Fin.sum_univ_def]; omega)
  refine ⟨i, by simpa [Protocol.run_swap] using hi, ?_⟩
  have hni := hneg i
  dsimp only [f, g] at hlt
  cases hu : a.1 i <;> cases hv : b.1 i
  · simp [hu, hv] at hlt
  · simp only [hu, hv, Bool.toInt_false, Bool.toInt_true, mul_zero, mul_one] at hlt; omega
  · exact ⟨hu, hv⟩
  · simp [hu, hv] at hlt

/-- **Krajíček's `ℬ`-side monotone Cutting Planes interpolation (separate coefficient bounds)**
[Krajíček, Theorem 6.4][Krajicek1997]: if the shared variables occur in `Γ_B` with **nonpositive**
coefficients only (`≤ 0`, bounded by `M₀`) and the `Z`-private coefficients in `ls` are bounded by
`M`, then a monotone circuit of size at most `(|ls| · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` separates
`Γ_A` from `Γ_B`. -/
theorem CuttingPlanes.IsProof.exists_monotone_circuit_right {n M₀ M t : ℕ} {Y Z : Type*}
    [Finite Y] [Fintype Z] {ΓA : Set (Ineq (Fin n ⊕ Y))} {ΓB : Set (Ineq (Fin n ⊕ Z))}
    {ls : List (Ineq (Fin n ⊕ (Y ⊕ Z)))}
    (h : CuttingPlanes.IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls) (hc : Ineq.contra ∈ ls)
    (hneg : ∀ E ∈ ΓB, ∀ i, E.coeff (.inl i) ≤ 0)
    (hM₀ : ∀ E ∈ ΓB, ∀ i, |E.coeff (.inl i)| ≤ M₀)
    (hM : ∀ I ∈ ls, ∀ z, |I.coeff (.inr (.inr z))| ≤ M)
    (ht₁ : Nat.clog 2 (2 * M * Fintype.card Z + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 n * (Nat.clog 2 (2 * M₀ * n + 1) + 1) ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Monotone.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Monotone.interpretation v 0 = false := by
  obtain ⟨C, hsize, hU, hV⟩ := (h.isSemanticRefutation hc).exists_monotone_circuit_right (t := t)
    (fun j => (CuttingPlanes.ecomplexity_memLeft_holds_le _
      (hM _ (List.mem_reverse.1 (List.getElem_mem _))) _ _).trans (by exact_mod_cast ht₁))
    (fun j S hS _ => by
      obtain ⟨E, hE, rfl⟩ := hS
      exact (CuttingPlanes.ecomplexity_searchRight_holds_le E (hneg E hE) (hM₀ E hE) _ _).trans
        (by exact_mod_cast ht₃))
  rw [List.length_reverse] at hsize
  exact ⟨C, hsize, fun u q hq => hU u q (CuttingPlanes.mem_models_iff.2 hq),
    fun v r hr => hV v r (CuttingPlanes.mem_models_iff.2 hr)⟩

/-- **Krajíček's `ℬ`-side monotone Cutting Planes interpolation (global coefficient bound `M`)**
[Krajíček, Theorem 6.4][Krajicek1997]. -/
theorem CuttingPlanes.IsProof.exists_monotone_circuit_right_of_abs_coeff_le {n M t : ℕ}
    {Y Z : Type*} [Finite Y] [Fintype Z] {ΓA : Set (Ineq (Fin n ⊕ Y))}
    {ΓB : Set (Ineq (Fin n ⊕ Z))} {ls : List (Ineq (Fin n ⊕ (Y ⊕ Z)))}
    (h : CuttingPlanes.IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) '' ΓB) ls) (hc : Ineq.contra ∈ ls)
    (hneg : ∀ E ∈ ΓB, ∀ i, E.coeff (.inl i) ≤ 0)
    (hM : ∀ I ∈ ls, ∀ w, |I.coeff w| ≤ M)
    (ht₁ : Nat.clog 2 (2 * M * Fintype.card Z + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 n * (Nat.clog 2 (2 * M * n + 1) + 1) ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Monotone.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Monotone.interpretation v 0 = false := by
  have hrest : CuttingPlanes.IsProof (Ineq.relabel (Sum.map id Sum.inl) '' ΓA ∪
      Ineq.relabel (Sum.map id Sum.inr) ''
        {E | E ∈ ΓB ∧ E.relabel (Sum.map id Sum.inr) ∈ ls}) ls := by
    refine h.restrict.mono ?_
    rintro I ⟨hI | ⟨E, hE, rfl⟩, hls⟩
    · exact Or.inl hI
    · exact Or.inr ⟨E, ⟨hE, hls⟩, rfl⟩
  have hM₀ : ∀ E ∈ {E | E ∈ ΓB ∧ E.relabel (Sum.map id Sum.inr) ∈ ls}, ∀ i,
      |E.coeff (.inl i)| ≤ M := by
    intro E hE i
    have := hM _ hE.2 (.inl i)
    rwa [show (Sum.inl i : Fin n ⊕ (Y ⊕ Z)) = Sum.map id Sum.inr (.inl i) from rfl,
      Ineq.coeff_relabel_apply (Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩)]
      at this
  obtain ⟨C, hsize, hU, hV⟩ := hrest.exists_monotone_circuit_right hc
    (fun E hE i => hneg E hE.1 i) hM₀ (fun I hI z => hM I hI _) ht₁ ht₃
  exact ⟨C, hsize, hU, fun v r hr => hV v r fun E hE => hr E hE.1⟩

/-- **`ℬ`-side monotone Cutting Planes interpolation on `CNF.cliqueColoring`** using the negative
edge occurrences in `CNF.coloring n r` (`CNF.eq_false_of_mem_coloring`): bounds only the coloring
private-variable coefficients `z` in `ls`. -/
theorem CuttingPlanes.exists_separates_of_isProof_cliqueColoring_right {n k r M t : ℕ}
    {ls : List (Ineq (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)))}
    (h : CuttingPlanes.IsProof (CNF.cliqueColoring n k r).toIneqs ls) (hc : Ineq.contra ∈ ls)
    (hM : ∀ I ∈ ls, ∀ z, |I.coeff (.inr (.inr z))| ≤ M)
    (ht₁ : Nat.clog 2 (2 * M * (n * r) + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 (edgeCount n) * (Nat.clog 2 (2 * edgeCount n + 1) + 1) ≤ t) :
    ∃ C : Circuit Monotone.signature (edgeCount n) 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      Separates k r fun x => C.eval Monotone.interpretation x 0 := by
  have hrew : (CNF.cliqueColoring n k r).toIneqs =
      Ineq.relabel (Sum.map id Sum.inl) '' (CNF.clique n k).toIneqs ∪
        Ineq.relabel (Sum.map id Sum.inr) '' (CNF.coloring n r).toIneqs :=
    CNF.toIneqs_appendShared (CNF.clique n k) (CNF.coloring n r)
  rw [hrew] at h
  have hcoeff_neg : ∀ {c : Clause (Fin (edgeCount n) ⊕ Fin n × Fin r)}, c ∈ CNF.coloring n r →
      ∀ i, c.toIneq.coeff (.inl i) ≤ 0 ∧ |c.toIneq.coeff (.inl i)| ≤ (1 : ℕ) := by
    intro c hc' i
    have hcoeff : c.toIneq.coeff (.inl i) = ∑ l ∈ c.toFinset, l.toIneq.coeff (.inl i) := by
      simp only [Clause.toIneq, Ineq.coeff_add, Ineq.coeff_contra, zero_add, Ineq.coeff_sum]
      rw [sum_apply]
    have hterm : ∀ l ∈ c.toFinset,
        l.toIneq.coeff (.inl i) = if l = (.inl i, false) then -1 else 0 := by
      intro l hl
      rcases l with ⟨w, b⟩
      by_cases hw : w = .inl i
      · subst hw
        have hb : b = false := CNF.eq_false_of_mem_coloring hc' (List.mem_toFinset.1 hl)
        subst hb
        simp only [Literal.toIneq, Bool.cond_false, Ineq.leOne, Finsupp.single_eq_same, ↓reduceIte]
      · cases b <;>
          simp only [Literal.toIneq, Bool.cond_false, Bool.cond_true, Ineq.nonneg, Ineq.leOne,
            Finsupp.single_eq_of_ne (Ne.symm hw), Prod.mk.injEq, hw, false_and, ↓reduceIte]
    rw [hcoeff, Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs <;> decide
  have hcardZ : Fintype.card (Fin n × Fin r) = n * r := by simp
  obtain ⟨C, hsize, hU, hV⟩ := h.exists_monotone_circuit_right (t := t) hc
    (fun E ⟨c, hc', hE⟩ i => hE ▸ (hcoeff_neg hc' i).1)
    (fun E ⟨c, hc', hE⟩ i => hE ▸ (hcoeff_neg hc' i).2)
    hM (by rwa [hcardZ]) (by simpa [one_mul] using ht₃)
  refine ⟨C, hsize, CNF.isInterpolant_clique_coloring_iff.1 ⟨fun u q hq => ?_, fun v z hz => ?_⟩⟩
  · exact hU u q ((CNF.holds_toIneqs_iff (Sum.elim u q) (CNF.clique n k)).2 hq)
  · exact hV v z ((CNF.holds_toIneqs_iff (Sum.elim v z) (CNF.coloring n r)).2 hz)

end CuttingPlanesRight

end MonotoneRightSemantic

/-! ### Part 2: Krajíček Theorem 6.1 — Resolution Feasible Interpolation via `SemanticDerivation` -/

section ResolutionSemanticClient

variable {X Y Z : Type*}

/-- The model set of a relabelled clause on `X ⊕ Y` is the left cylinder over its model set. -/
theorem CNF.setOf_eval_relabel_inl (c : Clause (X ⊕ Y)) :
    {σ : X ⊕ (Y ⊕ Z) → Bool | (c.relabel (Sum.map id Sum.inl)).eval σ = true} =
      leftCylinder {σ | c.eval σ = true} :=
  Set.ext fun _ => by simp [leftCylinder, Clause.eval_relabel]

/-- The model set of a relabelled clause on `X ⊕ Z` is the right cylinder over its model set. -/
theorem CNF.setOf_eval_relabel_inr (c : Clause (X ⊕ Z)) :
    {σ : X ⊕ (Y ⊕ Z) → Bool | (c.relabel (Sum.map id Sum.inr)).eval σ = true} =
      rightCylinder {σ | c.eval σ = true} :=
  Set.ext fun _ => by simp [rightCylinder, Clause.eval_relabel]

/-- Resolution refutations of `φ.appendShared ψ` as semantic refutations of the left/right
cylinders, directly reusing `Cslib.Logic.PL.CNF.IsProof.isSemanticRefutation`. -/
private theorem isSemanticRefutation_appendShared [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {φ : CNF (X ⊕ Y)} {ψ : CNF (X ⊕ Z)} {ls : List (Clause (X ⊕ (Y ⊕ Z)))}
    (h : (φ.appendShared ψ).IsProof ls) (hnil : [] ∈ ls) :
    IsSemanticRefutation (initSets ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ})
      ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ}))
      fun j : Fin ls.reverse.length => {σ | ls.reverse[j].eval σ = true} := by
  refine h.isSemanticRefutation (fun c hc => ?_) hnil
  simp only [CNF.appendShared, List.mem_append, CNF.relabel, List.mem_map] at hc
  rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
  · exact Or.inl ⟨_, ⟨c₀, hc₀, rfl⟩, (CNF.setOf_eval_relabel_inl c₀).symm⟩
  · exact Or.inr ⟨_, ⟨c₀, hc₀, rfl⟩, (CNF.setOf_eval_relabel_inr c₀).symm⟩

/-- Deciding `MemRight` for a clause costs at most `2` bits: Alice sends `1` bit reporting whether
`q` satisfies any `Y`-literal of `c`, and Bob announces the disjunction. -/
theorem CNF.ecomplexity_memRight_clause_le {n : ℕ} (c : Clause (Fin n ⊕ (Y ⊕ Z)))
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | c.eval σ = true})) A B ≤ 2 := by
  classical
  let fA : (Fin n → Bool) × (Y → Bool) → Bool :=
    fun a => c.any fun l => match l.1 with | .inr (.inl y) => a.2 y == l.2 | _ => false
  let gB : Bool → (Fin n → Bool) × (Z → Bool) → Bool :=
    fun w b => w || c.any fun l => match l.1 with
      | .inl i => b.1 i == l.2
      | .inr (.inr z) => b.2 z == l.2
      | .inr (.inl _) => false
  have h := Protocol.ecomplexityFun_le_clog_card_finset_succ (Finset.univ : Finset Bool) fA
    (fun _ => Finset.mem_univ _) gB
  have hbound : (Nat.clog 2 (Finset.univ : Finset Bool).card : ℕ∞) + 1 ≤ 2 := by
    have : Nat.clog 2 (Finset.univ : Finset Bool).card + 1 = 2 := by decide
    exact_mod_cast this.le
  refine Protocol.ecomplexity_decides_le.trans ((le_of_eq_of_le ?_ h).trans hbound)
  congr 1; funext a b
  apply Bool.eq_iff_iff.2
  simp only [decide_eq_true_eq, MemRight, Set.mem_ofPred_eq, Clause.eval, Literal.eval, fA, gB,
    Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨i | (y | z), p⟩, hv, hev⟩
    · exact Or.inr ⟨(.inl i, p), hv, by simpa using hev⟩
    · exact Or.inl ⟨(.inr (.inl y), p), hv, by simpa using hev⟩
    · exact Or.inr ⟨(.inr (.inr z), p), hv, by simpa using hev⟩
  · rintro (⟨⟨_ | (y | _), p⟩, hv, hev⟩ | ⟨⟨i | (_ | z), p⟩, hv, hev⟩)
    · cases hev
    · exact ⟨(.inr (.inl y), p), hv, by simpa using hev⟩
    · cases hev
    · exact ⟨(.inl i, p), hv, by simpa using hev⟩
    · cases hev
    · exact ⟨(.inr (.inr z), p), hv, by simpa using hev⟩

/-- Deciding `MemLeft` for a clause costs at most `2` bits (dual to
`ecomplexity_memRight_clause_le`, with Bob sending `1` bit for the `Z`-literals of `c`). -/
theorem CNF.ecomplexity_memLeft_clause_le {n : ℕ} (c : Clause (Fin n ⊕ (Y ⊕ Z)))
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemLeft {σ | c.eval σ = true})) A B ≤ 2 :=
  ecomplexity_memLeft_of_memRight_swap
    (D' := {σ | (c.relabel (Sum.map id Sum.swap)).eval σ = true})
    (fun u q r => by simp only [Set.mem_ofPred_eq, Clause.eval_relabel, sumElim_comp_swap])
    (CNF.ecomplexity_memRight_clause_le (c.relabel (Sum.map id Sum.swap)) B A)

/-- The finite set of shared variables occurring in a one-sided clause `c : Clause (Fin n ⊕ W)`. -/
@[expose] def CNF.sharedVars {n : ℕ} {W : Type*} (c : Clause (Fin n ⊕ W)) : Finset (Fin n) :=
  (c.filterMap fun l => match l.1 with | .inl i => some i | .inr _ => none).toFinset

/-- Searching for a differing shared variable in a clause `c : Clause (Fin n ⊕ Y)` takes at most
`⌈log₂ #(sharedVars c)⌉` bits (and `0` bits whenever `#(sharedVars c) ≤ 1`): Alice sends an
encoding of a satisfied shared literal in `c`, with no reply needed from Bob. -/
theorem CNF.ecomplexity_search_clause_le {n : ℕ} (c : Clause (Fin n ⊕ Y))
    {R : (Fin n → Bool) → (Fin n → Bool) → Fin n → Prop}
    (hR : ∀ u v i b, (.inl i, b) ∈ c → u i = b → v i ≠ b → R u v i)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Search {σ | c.eval σ = true} R) A B ≤
      Nat.clog 2 (CNF.sharedVars c).card := by
  classical
  have hshared_of : ∀ (a : (Fin n → Bool) × (Y → Bool)) (b : (Fin n → Bool) × (Z → Bool)),
      c.eval (Sum.elim a.1 a.2) = true → ¬ c.eval (Sum.elim b.1 a.2) = true →
      ∃ i p, (.inl i, p) ∈ c ∧ a.1 i = p := fun a b h1 h2 => by
    obtain ⟨⟨i | y, p⟩, hvq, hevq⟩ := (Clause.eval_eq_true_iff _ _).mp h1
    · exact ⟨i, p, hvq, hevq⟩
    · exact absurd ((Clause.eval_eq_true_iff _ _).mpr ⟨(.inr y, p), hvq, hevq⟩) h2
  by_cases hne : (CNF.sharedVars c).Nonempty
  · let k : ℕ := Nat.clog 2 (CNF.sharedVars c).card
    have hcard : Fintype.card (CNF.sharedVars c) ≤ Fintype.card (BitString k) := by
      rw [Fintype.card_coe, BitString.card]
      exact Nat.le_pow_clog one_lt_two _
    obtain ⟨enc⟩ : Nonempty ((CNF.sharedVars c) ↪ BitString k) :=
      Function.Embedding.nonempty_of_card_le hcard
    have : Nonempty (CNF.sharedVars c) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    let pick : (Fin n → Bool) × (Y → Bool) → CNF.sharedVars c := fun a =>
      match h : c.find? fun l => match l.1 with | .inl i => a.1 i == l.2 | .inr _ => false with
      | some (.inl i, b) =>
        ⟨i, List.mem_toFinset.mpr (List.mem_filterMap.mpr
          ⟨(.inl i, b), List.mem_of_find?_eq_some h, rfl⟩)⟩
      | _ => ⟨hne.choose, hne.choose_spec⟩
    let p : Protocol ((Fin n → Bool) × (Y → Bool)) ((Fin n → Bool) × (Z → Bool))
        (Option (Fin n)) :=
      Protocol.runAll
        (fun j : Fin k => Protocol.alice (fun a => enc (pick a) j) (.output false) (.output true))
        (fun bits => some (Function.invFun enc bits).val)
    have hdepth : p.depth ≤ k :=
      (Protocol.depth_runAll_le (d := 1) fun _ => by
        simp only [Protocol.depth, max_self, zero_add, le_rfl]).trans_eq (mul_one k)
    refine (Protocol.ecomplexity_le_depth (p := p) ?_).trans (by exact_mod_cast hdepth)
    intro a _ b _ h1 h2
    obtain ⟨i, q, hvq, hevq⟩ := hshared_of a b h1 h2
    have hfind : ∃ l ∈ c, (match l.1 with | .inl i => a.1 i == l.2 | .inr _ => false) = true :=
      ⟨(.inl i, q), hvq, beq_iff_eq.mpr hevq⟩
    obtain ⟨⟨i₀ | y₀, b₀⟩, hl₀⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hfind)
    · have hl₀_mem := List.mem_of_find?_eq_some hl₀
      have hl₀_pred := List.find?_some hl₀
      have hu : a.1 i₀ = b₀ := beq_iff_eq.mp hl₀_pred
      have hv : b.1 i₀ ≠ b₀ := fun heq =>
        h2 ((Clause.eval_eq_true_iff _ _).mpr ⟨(.inl i₀, b₀), hl₀_mem, heq⟩)
      have hbits : (fun j : Fin k =>
          (Protocol.alice (fun a => enc (pick a) j) (.output false) (.output true)).run a b) =
          enc (pick a) := funext fun j => by
        cases hbit : enc (pick a) j <;>
          simp only [Protocol.run, hbit, Bool.cond_false, Bool.cond_true]
      have hpick : (pick a).val = i₀ := by
        dsimp only [pick]
        split
        · rename_i i' b' h'
          cases hl₀.symm.trans h'
          rfl
        · rename_i _ h'
          exact absurd hl₀ (h' i₀ b₀)
      have hrun : p.run a b = some i₀ := by
        simp only [p, Protocol.run_runAll, hbits]
        rw [Function.leftInverse_invFun enc.injective, hpick]
      exact ⟨i₀, hrun, hR a.1 b.1 i₀ b₀ hl₀_mem hu hv⟩
    · exact absurd (List.find?_some hl₀) Bool.false_ne_true
  · refine (Protocol.ecomplexity_le_depth (p := Protocol.output none) ?_).trans (by simp)
    intro a _ b _ h1 h2
    obtain ⟨i, q, hvq, -⟩ := hshared_of a b h1 h2
    exact absurd ⟨i, List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨(.inl i, q), hvq, rfl⟩)⟩ hne

/-- Dual `ℬ`-side clause search (`SearchRight`): at most `⌈log₂ #(sharedVars c)⌉` bits, and `0`
bits when `#(sharedVars c) ≤ 1`. -/
theorem CNF.ecomplexity_searchRight_clause_le {n : ℕ} (c : Clause (Fin n ⊕ Z))
    {R : (Fin n → Bool) → (Fin n → Bool) → Fin n → Prop}
    (hR : ∀ u v i b, (.inl i, b) ∈ c → v i = b → u i ≠ b → R u v i)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (SearchRight {σ | c.eval σ = true} R) A B ≤
      Nat.clog 2 (CNF.sharedVars c).card := by
  have h := CNF.ecomplexity_search_clause_le (Y := Z) (Z := Y) c
    (R := fun v u i => R u v i) (fun v u i b hm hv hu => hR u v i b hm hv hu) B A
  obtain ⟨p, hp, hd⟩ := Protocol.ecomplexity_le_iff.1 h
  refine (Protocol.ecomplexity_le_depth (p := p.swap) ?_).trans (by
    simp only [Protocol.depth_swap]; exact_mod_cast hd)
  intro a ha b hb h1 h2
  obtain ⟨i, hi, hRi⟩ := hp b hb a ha h1 h2
  exact ⟨i, by simpa [Protocol.run_swap] using hi, hRi⟩

private theorem cnf_mem_models {X W : Type*} {φ : CNF (X ⊕ W)} {u : X → Bool} {w : W → Bool}
    (h : φ.eval (Sum.elim u w) = true) :
    (u, w) ∈ Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ}) := by
  rintro _ ⟨c, hc, rfl⟩; exact (CNF.eval_eq_true_iff _ _).mp h c hc

private theorem cnf_exists_circuit_of_semRef {n k w t : ℕ} {φ : CNF (Fin n ⊕ Y)}
    {ψ : CNF (Fin n ⊕ Z)} {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (initSets ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ})
      ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ})) D)
    (hmem : ∀ j, Protocol.ecomplexity (Decides (MemRight (D j)))
      (Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ}))
      (Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ})) ≤ t)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w) (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Boolean.interpretation u 0 := by
  obtain ⟨C, hsize, hU, hV⟩ := hD.exists_circuit (t := t) hmem fun j S hS _ => by
    obtain ⟨c, hc, rfl⟩ := hS
    refine (CNF.ecomplexity_search_clause_le c (R := DiffersAt)
      (fun u v i b _ hu hv hEq => hv (hEq ▸ hu)) _ _).trans ?_
    exact_mod_cast (Nat.clog_mono_right 2 (hw c hc)).trans htw
  exact ⟨C, hsize, fun u q hq => hU u q (cnf_mem_models hq),
    fun v r hr => hV v r (cnf_mem_models hr)⟩

private theorem cnf_exists_monotone_circuit_of_semRef {n k w t : ℕ} {φ : CNF (Fin n ⊕ Y)}
    {ψ : CNF (Fin n ⊕ Z)} {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (initSets ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ})
      ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ})) D)
    (hmem : ∀ j, Protocol.ecomplexity (Decides (MemRight (D j)))
      (Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ}))
      (Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ})) ≤ t)
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w) (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  obtain ⟨C, hsize, hU, hV⟩ := hD.exists_monotone_circuit (t := t) hmem fun j S hS _ => by
    obtain ⟨c, hc, rfl⟩ := hS
    refine (CNF.ecomplexity_search_clause_le c (R := ExceedsAt)
      (fun u v i b hm hu hv => by
        have hb := hpos c hc i b hm; subst hb; exact ⟨hu, Bool.eq_false_iff.mpr hv⟩) _ _).trans ?_
    exact_mod_cast (Nat.clog_mono_right 2 (hw c hc)).trans htw
  exact ⟨C, hsize, fun u q hq => hU u q (cnf_mem_models hq),
    fun v r hr => hV v r (cnf_mem_models hr)⟩

private theorem cnf_exists_monotone_circuit_right_of_semRef {n k w t : ℕ} {φ : CNF (Fin n ⊕ Y)}
    {ψ : CNF (Fin n ⊕ Z)} {D : Fin k → Set (Fin n ⊕ (Y ⊕ Z) → Bool)}
    (hD : IsSemanticRefutation (initSets ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ})
      ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ})) D)
    (hmem : ∀ j, Protocol.ecomplexity (Decides (MemLeft (D j)))
      (Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ}))
      (Models ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ})) ≤ t)
    (hneg : ∀ c ∈ ψ, ∀ i b, (.inl i, b) ∈ c → b = false)
    (hw : ∀ c ∈ ψ, (CNF.sharedVars c).card ≤ w) (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  obtain ⟨C, hsize, hU, hV⟩ := hD.exists_monotone_circuit_right (t := t) hmem fun j S hS _ => by
    obtain ⟨c, hc, rfl⟩ := hS
    refine (CNF.ecomplexity_searchRight_clause_le c (R := ExceedsAt)
      (fun u v i b hm hv hu => by
        have hb := hneg c hc i b hm; subst hb
        exact ⟨Bool.eq_true_of_not_eq_false hu, hv⟩) _ _).trans ?_
    exact_mod_cast (Nat.clog_mono_right 2 (hw c hc)).trans htw
  exact ⟨C, hsize, fun u q hq => hU u q (cnf_mem_models hq),
    fun v r hr => hV v r (cnf_mem_models hr)⟩

/-- **Krajíček Theorem 6.1 — Resolution feasible interpolation via `SemanticDerivation.lean`**
[Krajíček, Theorem 6.1][Krajicek1997]: every Resolution refutation `ls` of `φ.appendShared ψ`
where each clause of `φ` has at most `w` shared variables yields a De Morgan circuit of size at
most `(ls.length * 2 ^ (2 * t) + 1) · 2 ^ (2 * t + 1)` with `t = max 2 ⌈log₂ w⌉` (purely linear
`O(|ls|)` when `w ≤ 1`, polynomial `O(|ls| · n ^ 4)` for arbitrary CNFs via `w = n`). -/
theorem CNF.IsProof.exists_circuit_via_semanticDerivation {n w t : ℕ} [DecidableEq Y]
    [DecidableEq Z] {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)}
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}
    (h : (φ.appendShared ψ).IsProof ls) (hnil : [] ∈ ls)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (ht2 : 2 ≤ t) (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Boolean.interpretation u 0 := by
  simpa only [List.length_reverse] using cnf_exists_circuit_of_semRef
    (isSemanticRefutation_appendShared h hnil)
    (fun _ => (CNF.ecomplexity_memRight_clause_le _ _ _).trans (by exact_mod_cast ht2)) hw htw

/-- **Krajíček Theorem 6.1 — Monotone `𝒜`-side Resolution feasible interpolation via
`SemanticDerivation.lean`** [Krajíček, Theorem 6.1][Krajicek1997]. -/
theorem CNF.IsProof.exists_monotone_circuit_of_positive_via_semanticDerivation {n w t : ℕ}
    [DecidableEq Y] [DecidableEq Z] {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)}
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}
    (h : (φ.appendShared ψ).IsProof ls) (hnil : [] ∈ ls)
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (ht2 : 2 ≤ t) (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  simpa only [List.length_reverse] using cnf_exists_monotone_circuit_of_semRef
    (isSemanticRefutation_appendShared h hnil)
    (fun _ => (CNF.ecomplexity_memRight_clause_le _ _ _).trans (by exact_mod_cast ht2)) hpos hw htw

/-- **Krajíček Theorem 6.1 — Monotone `ℬ`-side Resolution feasible interpolation via
`SemanticDerivation.lean`** (using Part 1 `exists_monotone_circuit_right`)
[Krajíček, Theorem 6.1][Krajicek1997]. -/
theorem CNF.IsProof.exists_monotone_circuit_of_negative_via_semanticDerivation {n w t : ℕ}
    [DecidableEq Y] [DecidableEq Z] {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)}
    {ls : List (Clause (Fin n ⊕ (Y ⊕ Z)))}
    (h : (φ.appendShared ψ).IsProof ls) (hnil : [] ∈ ls)
    (hneg : ∀ c ∈ ψ, ∀ i b, (.inl i, b) ∈ c → b = false)
    (hw : ∀ c ∈ ψ, (CNF.sharedVars c).card ≤ w)
    (ht2 : 2 ≤ t) (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  simpa only [List.length_reverse] using cnf_exists_monotone_circuit_right_of_semRef
    (isSemanticRefutation_appendShared h hnil)
    (fun _ => (CNF.ecomplexity_memLeft_clause_le _ _ _).trans (by exact_mod_cast ht2)) hneg hw htw

end ResolutionSemanticClient

/-! ### Part 3: Linear Equational Calculus (`LEC`) and `Res(lin_R)` Feasible Interpolation -/

namespace ResLin

namespace LinEq

variable {V W R : Type*}

/-- Relabel variables of a `ResLin.LinEq` along `f : V → W`. -/
@[expose] noncomputable def relabel [CommRing R] (f : V → W) (e : LinEq V R) : LinEq W R :=
  ⟨e.coeff.mapDomain f, e.const⟩

theorem holds_relabel [CommRing R] (f : V → W) (e : LinEq V R) (σ : W → Bool) :
    (e.relabel f).Holds σ ↔ e.Holds (σ ∘ f) := by
  unfold Holds eval relabel
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)]
  rfl

theorem eval_eq_sum [Fintype V] [CommRing R] (σ : V → Bool) (e : LinEq V R) :
    e.eval σ = e.const + ∑ v : V, e.coeff v * (if σ v then (1 : R) else 0) := by
  classical
  unfold eval
  rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
  congr 1
  refine Finset.sum_congr rfl fun v _ => by cases σ v <;> simp

/-- A rational linear equation `e : LinEq V ℚ` has **cleared integer weight at most `M`** on a
predicate `P : V → Prop` if there exists an integer equation `eZ : LinEq V ℤ` with the exact same
Boolean solution set and `|eZ.coeff v| ≤ M` for all `v` with `P v`. -/
@[expose] def HasClearedWeight (e : LinEq V ℚ) (P : V → Prop) (M : ℕ) : Prop :=
  ∃ eZ : LinEq V ℤ, (∀ σ, eZ.Holds σ ↔ e.Holds σ) ∧ ∀ v, P v → |eZ.coeff v| ≤ M

/-- Clearing denominators of `e : LinEq V ℚ` by a common positive multiple `D` of all coefficient
denominators yields an exact integer equation `eZ : LinEq V ℤ` with the same Boolean solution set
and `|eZ.coeff v| ≤ M` on `P` (using `ofConst 1` when `¬ e.const.den ∣ D`, in which case `e` has
no 0/1 solutions). -/
theorem hasClearedWeight_of_den_dvd (e : LinEq V ℚ) {D M : ℕ} (hD : 0 < D)
    {P : V → Prop}
    (hden_c : ∀ v, (e.coeff v).den ∣ D)
    (hbd : ∀ v, P v → (D : ℚ) * |e.coeff v| ≤ M) :
    e.HasClearedWeight P M := by
  let scale : ℚ → ℤ := fun q => q.num * (D / q.den : ℕ)
  have hq_eq : ∀ q : ℚ, (q.den : ℚ) * q = q.num := fun q => by
    have h : (q.den : ℚ) * ((q.num : ℚ) / q.den) = q.num :=
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)
    rwa [Rat.num_div_den] at h
  have hscale : ∀ q : ℚ, q.den ∣ D → (scale q : ℚ) = (D : ℚ) * q := fun q hq => by
    have hD_eq : (D : ℚ) = (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mul_div_cancel' hq).symm
    calc (scale q : ℚ) = (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) := by
            simp only [scale, Int.cast_mul, Int.cast_natCast]
      _ = ((q.den : ℚ) * q) * ((D / q.den : ℕ) : ℚ) := by rw [hq_eq]
      _ = (q.den : ℚ) * ((D / q.den : ℕ) : ℚ) * q := by ring
      _ = (D : ℚ) * q := by rw [← hD_eq]
  let coeffZ : V →₀ ℤ := e.coeff.mapRange scale (by simp [scale])
  have hsum (σ : V → Bool) :
      ((coeffZ.sum fun v a => if σ v then a else 0 : ℤ) : ℚ) =
        (D : ℚ) * e.coeff.sum (fun v a => if σ v then a else 0) := by
    rw [Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, Int.cast_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    cases σ v <;> simp [hscale _ (hden_c v)]
  by_cases hden_r : e.const.den ∣ D
  · refine ⟨⟨coeffZ, scale e.const⟩, fun σ => ?_, fun v hv => ?_⟩
    · have hDne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
      have heval : (((⟨coeffZ, scale e.const⟩ : LinEq V ℤ).eval σ : ℤ) : ℚ) =
          (D : ℚ) * e.eval σ := by
        simp only [LinEq.eval, Int.cast_add, mul_add, hscale e.const hden_r, hsum σ]
      simp only [LinEq.Holds]
      rw [← @Int.cast_eq_zero ℚ, heval, mul_eq_zero]
      exact ⟨fun h => h.resolve_left hDne, Or.inr⟩
    · have hQ : (|coeffZ v| : ℚ) ≤ (M : ℚ) := by
        rw [show (|coeffZ v| : ℚ) = |(coeffZ v : ℚ)| by exact_mod_cast (Int.cast_abs ..).symm]
        simpa only [coeffZ, Finsupp.mapRange_apply, hscale _ (hden_c v), abs_mul,
          abs_of_nonneg (Nat.cast_nonneg (α := ℚ) D)] using hbd v hv
      exact_mod_cast hQ
  · refine ⟨ofConst 1, fun σ => iff_of_false (by simp [Holds]) fun hH => hden_r ?_,
      fun _ _ => by simp [ofConst]⟩
    set s : ℤ := -(coeffZ.sum fun v a => if σ v then a else 0)
    have hmul : (D : ℚ) * e.const = (s : ℚ) := by
      have h0 : (D : ℚ) * e.eval σ = 0 := by rw [hH, mul_zero]
      simp only [LinEq.eval, mul_add, ← hsum σ] at h0
      simpa only [s, Int.cast_neg] using eq_neg_of_add_eq_zero_left h0
    have hint : (D : ℤ) * e.const.num = s * (e.const.den : ℤ) := by
      have hrat : ((D : ℤ) * e.const.num : ℚ) = (s * (e.const.den : ℤ) : ℚ) := by
        push_cast
        rw [← hq_eq e.const, mul_left_comm, hmul, mul_comm]
      exact_mod_cast hrat
    have hnat : D * e.const.num.natAbs = s.natAbs * e.const.den := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hint
    exact e.const.reduced.symm.dvd_of_dvd_mul_right ⟨s.natAbs, hnat.trans (mul_comm _ _)⟩

end LinEq

/-! #### `ResLin.IsProof` as a semantic refutation -/

/-- **Canonical `Res(lin_R)` refutations of `φ.appendShared ψ` are semantic refutations** of the
left/right clause cylinders of the exact same length. -/
theorem IsProof.isSemanticRefutation {X Y Z R : Type*} [DecidableEq X] [DecidableEq Y]
    [DecidableEq Z] [CommRing R] [DecidableEq R] [Nontrivial R]
    {φ : CNF (X ⊕ Y)} {ψ : CNF (X ⊕ Z)} {ls : List (LinClause (X ⊕ (Y ⊕ Z)) R)}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls)
    (hbot : (∅ : LinClause (X ⊕ (Y ⊕ Z)) R) ∈ ls) :
    IsSemanticRefutation (initSets ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ})
      ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ}))
      fun j : Fin ls.reverse.length => {σ | ls.reverse[j].Holds σ} := by
  refine h.lineProof.toSemanticRefutation (models := fun C => {σ | C.Holds σ}) (fun C hC => ?_)
    (fun _ hr => hr.1) (fun _ hr σ hp => hr.2 σ hp) hbot
    (by rintro σ ⟨_, he, _⟩; exact Finset.notMem_empty _ he)
  obtain ⟨c, hc, rfl⟩ := hC
  simp only [CNF.appendShared, List.mem_append, CNF.relabel, List.mem_map] at hc
  rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
  · exact Or.inl ⟨_, ⟨c₀, hc₀, rfl⟩, Set.ext fun σ => by
      simp [holds_clauseToLinClause_iff, Clause.eval_relabel, leftCylinder]⟩
  · exact Or.inr ⟨_, ⟨c₀, hc₀, rfl⟩, Set.ext fun σ => by
      simp [holds_clauseToLinClause_iff, Clause.eval_relabel, rightCylinder]⟩

/-! #### Communication complexity of `ResLin.LinClause` (`ZMod p`, `ℤ`, `ℚ`) -/

/-- Split `LinEq.Holds` across `Fin n ⊕ (Y ⊕ Z)`. -/
private theorem linEq_holds_sum_elim_sum_elim_iff {n : ℕ} {Y Z R : Type*} [Fintype Y] [Fintype Z]
    [CommRing R] (e : LinEq (Fin n ⊕ (Y ⊕ Z)) R) (v : Fin n → Bool) (q : Y → Bool) (r : Z → Bool) :
    e.Holds (Sum.elim v (Sum.elim q r)) ↔
      e.const + (∑ i : Fin n, e.coeff (.inl i) * (if v i then (1 : R) else 0)) +
        (∑ y : Y, e.coeff (.inr (.inl y)) * (if q y then (1 : R) else 0)) +
        (∑ z : Z, e.coeff (.inr (.inr z)) * (if r z then (1 : R) else 0)) = 0 := by
  rw [LinEq.Holds, LinEq.eval_eq_sum, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← add_assoc, ← add_assoc]
  rfl

private theorem clog_two_mul_pow_le (c m : ℕ) :
    Nat.clog 2 (2 * m ^ c) ≤ c * Nat.clog 2 m + 1 := by
  have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by omega) m
  have h2 : 2 * m ^ c ≤ 2 ^ (c * Nat.clog 2 m + 1) := by
    calc 2 * m ^ c ≤ 2 * (2 ^ Nat.clog 2 m) ^ c :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 c)
      _ = 2 * 2 ^ (c * Nat.clog 2 m) := by rw [← pow_mul, mul_comm (Nat.clog 2 m) c]
      _ = 2 ^ (c * Nat.clog 2 m + 1) := by rw [pow_succ']
  exact Nat.clog_le_of_le_pow h2

private theorem holds_of_support_card_le_one_Y {n : ℕ} {Y Z R : Type*} [CommRing R]
    {e : LinEq (Fin n ⊕ (Y ⊕ Z)) R} (hcard : e.coeff.support.card ≤ 1)
    (hY : ∃ y : Y, e.coeff (.inr (.inl y)) ≠ 0)
    (u : Fin n → Bool) (q : Y → Bool) (r : Z → Bool) :
    e.Holds (Sum.elim u (Sum.elim q r)) ↔
      e.Holds (Sum.elim (fun _ => false) (Sum.elim q (fun _ => false))) := by
  obtain ⟨y₀, hy₀⟩ := hY
  have hy₀_mem : (.inr (.inl y₀) : Fin n ⊕ (Y ⊕ Z)) ∈ e.coeff.support :=
    Finsupp.mem_support_iff.2 hy₀
  suffices h : e.eval (Sum.elim u (Sum.elim q r)) =
      e.eval (Sum.elim (fun _ => false) (Sum.elim q (fun _ => false))) by
    simp only [LinEq.Holds, h]
  unfold LinEq.eval
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  have hveq : v = .inr (.inl y₀) := Finset.card_le_one.1 hcard v hv _ hy₀_mem
  subst hveq; rfl

private theorem holds_of_no_Y {n : ℕ} {Y Z R : Type*} [CommRing R]
    {e : LinEq (Fin n ⊕ (Y ⊕ Z)) R} (hnoY : ∀ y : Y, e.coeff (.inr (.inl y)) = 0)
    (u : Fin n → Bool) (q : Y → Bool) (r : Z → Bool) :
    e.Holds (Sum.elim u (Sum.elim q r)) ↔
      e.Holds (Sum.elim u (Sum.elim (fun _ => false) r)) := by
  suffices h : e.eval (Sum.elim u (Sum.elim q r)) =
      e.eval (Sum.elim u (Sum.elim (fun _ => false) r)) by
    simp only [LinEq.Holds, h]
  unfold LinEq.eval
  congr 1
  refine Finset.sum_congr rfl fun v hv => ?_
  rcases v with i | (y | z)
  · rfl
  · exact absurd (hnoY y) (Finsupp.mem_support_iff.1 hv)
  · rfl

/-- Generic splitting protocol for `MemRight {σ | C.Holds σ}`: Alice sends `1` bit summarizing all
single-variable/constant equations (`e.coeff.support.card ≤ 1`) depending on `Y`, paired with any
finite message `fA a ∈ S` enabling Bob to decide the multi-variable equations
(`2 ≤ e.coeff.support.card`) of `C`, costing at most `⌈log₂ (2 · |S|)⌉ + 1` bits. -/
private theorem ecomplexity_memRight_linClause_of_multi {n : ℕ} {Y Z R α : Type*}
    [CommRing R] (C : LinClause (Fin n ⊕ (Y ⊕ Z)) R)
    (S : Finset α) (fA : ((Fin n → Bool) × (Y → Bool)) → α) (hfA : ∀ a, fA a ∈ S)
    (gB : α → ((Fin n → Bool) × (Z → Bool)) → Bool)
    (hmulti : ∀ a b, gB (fA a) b = true ↔
      ∃ e ∈ C, 2 ≤ e.coeff.support.card ∧ e.Holds (Sum.elim b.1 (Sum.elim a.2 b.2)))
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | C.Holds σ})) A B ≤
      Nat.clog 2 (2 * S.card) + 1 := by
  classical
  let aBit : ((Fin n → Bool) × (Y → Bool)) → Bool := fun a =>
    decide (∃ e ∈ C, e.coeff.support.card ≤ 1 ∧ (∃ y : Y, e.coeff (.inr (.inl y)) ≠ 0) ∧
      e.Holds (Sum.elim (fun _ => false) (Sum.elim a.2 (fun _ => false))))
  let bUnit : ((Fin n → Bool) × (Z → Bool)) → Bool := fun b =>
    decide (∃ e ∈ C, e.coeff.support.card ≤ 1 ∧ (∀ y : Y, e.coeff (.inr (.inl y)) = 0) ∧
      e.Holds (Sum.elim b.1 (Sum.elim (fun _ => false) b.2)))
  let msg : ((Fin n → Bool) × (Y → Bool)) → Bool × α := fun a => (aBit a, fA a)
  let dec : Bool × α → ((Fin n → Bool) × (Z → Bool)) → Bool := fun w b =>
    w.1 || bUnit b || gB w.2 b
  have hmem : ∀ a, msg a ∈ (Finset.univ : Finset Bool) ×ˢ S := fun a =>
    Finset.mem_product.2 ⟨Finset.mem_univ _, hfA a⟩
  have h := Protocol.ecomplexityFun_le_clog_card_finset_succ
    ((Finset.univ : Finset Bool) ×ˢ S) msg hmem dec
  have hcard : ((Finset.univ : Finset Bool) ×ˢ S).card = 2 * S.card := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
  rw [hcard] at h
  refine Protocol.ecomplexity_decides_le.trans (le_of_eq_of_le ?_ h)
  congr 1; funext a b
  apply Bool.eq_iff_iff.2
  rw [decide_eq_true_eq]
  simp only [MemRight, Set.mem_ofPred_eq, LinClause.Holds, dec, msg, Bool.or_eq_true, aBit, bUnit,
    decide_eq_true_eq, hmulti]
  constructor
  · rintro ⟨e, he, hhe⟩
    by_cases h2 : 2 ≤ e.coeff.support.card
    · exact Or.inr ⟨e, he, h2, hhe⟩
    · have hle1 : e.coeff.support.card ≤ 1 := by omega
      by_cases hY : ∃ y : Y, e.coeff (.inr (.inl y)) ≠ 0
      · exact Or.inl (Or.inl ⟨e, he, hle1, hY,
          (holds_of_support_card_le_one_Y hle1 hY b.1 a.2 b.2).1 hhe⟩)
      · push Not at hY
        exact Or.inl (Or.inr ⟨e, he, hle1, hY, (holds_of_no_Y hY b.1 a.2 b.2).1 hhe⟩)
  · rintro ((⟨e, he, hle1, hY, hhe⟩ | ⟨e, he, hle1, hnoY, hhe⟩) | ⟨e, he, -, hhe⟩)
    · exact ⟨e, he, (holds_of_support_card_le_one_Y hle1 hY b.1 a.2 b.2).2 hhe⟩
    · exact ⟨e, he, (holds_of_no_Y hnoY b.1 a.2 b.2).2 hhe⟩
    · exact ⟨e, he, hhe⟩

private theorem ecomplexity_memRight_linClause_of_multiList {n : ℕ} {Y Z R R' : Type*}
    [Fintype Y] [Finite Z] [CommRing R] [CommRing R']
    (C : LinClause (Fin n ⊕ (Y ⊕ Z)) R) (L : List (LinEq (Fin n ⊕ (Y ⊕ Z)) R')) (S : Finset R')
    (hiff : ∀ σ, (∃ e ∈ L, e.Holds σ) ↔ ∃ e ∈ C, 2 ≤ e.coeff.support.card ∧ e.Holds σ)
    (hS : ∀ e ∈ L, ∀ q : Y → Bool,
      (∑ y : Y, e.coeff (.inr (.inl y)) * (if q y then (1 : R') else 0)) ∈ S)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | C.Holds σ})) A B ≤
      L.length * Nat.clog 2 S.card + 2 := by
  classical
  have := Fintype.ofFinite Z
  let fA : (Fin n → Bool) × (Y → Bool) → (Fin L.length → R') := fun a idx =>
    ∑ y : Y, (L[idx]).coeff (.inr (.inl y)) * (if a.2 y then (1 : R') else 0)
  let gB : (Fin L.length → R') → (Fin n → Bool) × (Z → Bool) → Bool := fun w b =>
    decide (∃ idx : Fin L.length,
      (L[idx]).const + (∑ i : Fin n, (L[idx]).coeff (.inl i) * (if b.1 i then (1 : R') else 0)) +
        w idx + (∑ z : Z, (L[idx]).coeff (.inr (.inr z)) * (if b.2 z then (1 : R') else 0)) = 0)
  have h := ecomplexity_memRight_linClause_of_multi C (Fintype.piFinset fun _ : Fin L.length => S)
    fA (fun a => Fintype.mem_piFinset.2 fun idx => hS _ (List.getElem_mem idx.isLt) a.2) gB
    (fun a b => by
      simp only [gB, fA, decide_eq_true_eq, ← hiff]
      constructor
      · rintro ⟨idx, h⟩
        exact ⟨L[idx], List.getElem_mem _, (linEq_holds_sum_elim_sum_elim_iff _ _ _ _).mpr h⟩
      · rintro ⟨e, he, h⟩
        obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp he
        exact ⟨⟨idx, hlt⟩, (linEq_holds_sum_elim_sum_elim_iff _ _ _ _).mp h⟩) A B
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h.trans (by exact_mod_cast Nat.add_le_add_right (clog_two_mul_pow_le L.length _) 1)

/-- **Deciding `MemRight` for a `ResLin.LinClause` over a finite ring `R`** by separating
single-variable/constant equations (`e.coeff.support.card ≤ 1`) from multi-variable equations:
`≤ (C.filter fun e => 2 ≤ e.coeff.support.card).card * ⌈log₂ |R|⌉ + 2` bits. -/
theorem ecomplexity_memRight_linClause_le {n : ℕ} {Y Z R : Type*} [Finite Y] [Finite Z]
    [CommRing R] [Fintype R] (C : LinClause (Fin n ⊕ (Y ⊕ Z)) R)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | C.Holds σ})) A B ≤
      (C.filter fun e => 2 ≤ e.coeff.support.card).card * Nat.clog 2 (Fintype.card R) + 2 := by
  have := Fintype.ofFinite Y
  simpa only [Finset.length_toList, Finset.card_univ] using
    ecomplexity_memRight_linClause_of_multiList C
      (C.filter fun e => 2 ≤ e.coeff.support.card).toList Finset.univ
      (fun _ => by simp only [Finset.mem_toList, Finset.mem_filter, and_assoc])
      (fun _ _ _ => Finset.mem_univ _) A B

/-- **Deciding `MemLeft` for a `ResLin.LinClause` over a finite ring `R`** (dual to
`ecomplexity_memRight_linClause_le`, Bob sending `1` bit for single-variable `Z`-equations plus the
`Z`-contributions of multi-variable equations):
`≤ (C.filter fun e => 2 ≤ e.coeff.support.card).card * ⌈log₂ |R|⌉ + 2` bits. -/
theorem ecomplexity_memLeft_linClause_le {n : ℕ} {Y Z R : Type*} [Finite Y] [Finite Z]
    [CommRing R] [Fintype R] (C : LinClause (Fin n ⊕ (Y ⊕ Z)) R)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemLeft {σ | C.Holds σ})) A B ≤
      (C.filter fun e => 2 ≤ e.coeff.support.card).card * Nat.clog 2 (Fintype.card R) + 2 := by
  classical
  let sw : Fin n ⊕ (Y ⊕ Z) → Fin n ⊕ (Z ⊕ Y) := Sum.map id Sum.swap
  have hsw_inj : Function.Injective sw :=
    Sum.map_injective.2 ⟨Function.injective_id, (Equiv.sumComm Y Z).injective⟩
  have hrel_inj : Function.Injective (LinEq.relabel (R := R) sw) := fun e₁ e₂ h => by
    cases e₁; cases e₂; simp only [LinEq.relabel, LinEq.mk.injEq] at h
    exact congrArg₂ LinEq.mk (Finsupp.mapDomain_injective hsw_inj h.1) h.2
  have hsupp : ∀ e : LinEq (Fin n ⊕ (Y ⊕ Z)) R,
      (e.relabel sw).coeff.support.card = e.coeff.support.card := fun e => by
    have hmap : (e.relabel sw).coeff.support = e.coeff.support.image sw :=
      Finset.Subset.antisymm Finsupp.mapDomain_support fun _ hv => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
        exact Finsupp.mem_support_iff.mpr <| by
          rwa [LinEq.relabel, Finsupp.mapDomain_apply_of_injective hsw_inj,
            ← Finsupp.mem_support_iff]
    rw [hmap, Finset.card_image_of_injective _ hsw_inj]
  let C' : LinClause (Fin n ⊕ (Z ⊕ Y)) R := C.image (LinEq.relabel sw)
  have hcard : (C'.filter fun e => 2 ≤ e.coeff.support.card).card =
      (C.filter fun e => 2 ≤ e.coeff.support.card).card := by
    have hfilt : C'.filter (fun e => 2 ≤ e.coeff.support.card) =
        (C.filter fun e => 2 ≤ e.coeff.support.card).image (LinEq.relabel sw) := by
      ext e; simp only [C', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨e₀, h0, rfl⟩, h2⟩; exact ⟨e₀, ⟨h0, hsupp e₀ ▸ h2⟩, rfl⟩
      · rintro ⟨e₀, ⟨h0, h2⟩, rfl⟩; exact ⟨⟨e₀, h0, rfl⟩, (hsupp e₀).symm ▸ h2⟩
    rw [hfilt, Finset.card_image_of_injective _ hrel_inj]
  have hiff : ∀ u q r, Sum.elim u (Sum.elim r q) ∈ {σ | C'.Holds σ} ↔
      Sum.elim u (Sum.elim q r) ∈ {σ | C.Holds σ} := fun u q r => by
    simp only [Set.mem_ofPred_eq, LinClause.Holds, C', Finset.mem_image, exists_exists_and_eq_and,
      LinEq.holds_relabel, sw, sumElim_comp_swap]
  simpa only [hcard, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
    ecomplexity_memLeft_of_memRight_swap hiff (ecomplexity_memRight_linClause_le C' B A)

/-- **Deciding `MemRight` for an integer `ResLin.LinClause`** with `|e.coeff y| ≤ M` on
multi-variable equations (`2 ≤ e.coeff.support.card`):
`≤ (C.filter fun e => 2 ≤ e.coeff.support.card).card * ⌈log₂ (2 M |Y| + 1)⌉ + 2` bits. -/
theorem ecomplexity_memRight_linClause_int_le {n M : ℕ} {Y Z : Type*} [Fintype Y] [Finite Z]
    (C : LinClause (Fin n ⊕ (Y ⊕ Z)) ℤ)
    (hM : ∀ e ∈ C, 2 ≤ e.coeff.support.card → ∀ y, |e.coeff (.inr (.inl y))| ≤ M)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | C.Holds σ})) A B ≤
      (C.filter fun e => 2 ≤ e.coeff.support.card).card *
        Nat.clog 2 (2 * M * Fintype.card Y + 1) + 2 := by
  simpa only [Finset.length_toList, card_Icc_neg_mul] using
    ecomplexity_memRight_linClause_of_multiList C
      (C.filter fun e => 2 ≤ e.coeff.support.card).toList
      (Finset.Icc (-((M * Fintype.card Y : ℕ) : ℤ)) ((M * Fintype.card Y : ℕ) : ℤ))
      (fun _ => by simp only [Finset.mem_toList, Finset.mem_filter, and_assoc])
      (fun e he => sum_coeff_ite_mem_Icc <|
        let ⟨hC, h2⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp he); hM e hC h2) A B

/-- **Deciding `MemRight` for a rational `ResLin.LinClause`** whose multi-variable equations
(`2 ≤ e.coeff.support.card`) have cleared integer weight `≤ M` on `Y`:
`≤ (C.filter fun e => 2 ≤ e.coeff.support.card).card * ⌈log₂ (2 M |Y| + 1)⌉ + 2` bits. -/
theorem ecomplexity_memRight_linClause_rat_le {n M : ℕ} {Y Z : Type*} [Fintype Y] [Finite Z]
    (C : LinClause (Fin n ⊕ (Y ⊕ Z)) ℚ)
    (hM : ∀ e ∈ C, 2 ≤ e.coeff.support.card →
      e.HasClearedWeight (fun w => ∃ y, w = .inr (.inl y)) M)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | C.Holds σ})) A B ≤
      (C.filter fun e => 2 ≤ e.coeff.support.card).card *
        Nat.clog 2 (2 * M * Fintype.card Y + 1) + 2 := by
  let C_lin := C.filter fun e => 2 ≤ e.coeff.support.card
  choose clear hclear_iff hclear_M using fun e : {e // e ∈ C_lin} =>
    let ⟨hC, h2⟩ := Finset.mem_filter.mp e.property; hM e.val hC h2
  let LZ := C_lin.attach.toList.map clear
  have h := ecomplexity_memRight_linClause_of_multiList C LZ
    (Finset.Icc (-((M * Fintype.card Y : ℕ) : ℤ)) ((M * Fintype.card Y : ℕ) : ℤ))
    (fun σ => by
      simp only [LZ, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and, Subtype.exists,
        C_lin, Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨e, ⟨hC, h2⟩, rfl⟩, hH⟩
        exact ⟨e, hC, h2, (hclear_iff ⟨e, Finset.mem_filter.mpr ⟨hC, h2⟩⟩ σ).mp hH⟩
      · rintro ⟨e, hC, h2, hH⟩
        exact ⟨_, ⟨e, ⟨hC, h2⟩, rfl⟩, (hclear_iff ⟨e, Finset.mem_filter.mpr ⟨hC, h2⟩⟩ σ).mpr hH⟩)
    (fun e he => by
      obtain ⟨e₀, -, rfl⟩ := List.mem_map.mp he
      exact sum_coeff_ite_mem_Icc fun y => hclear_M e₀ _ ⟨y, rfl⟩) A B
  simpa only [LZ, List.length_map, Finset.length_toList, Finset.card_attach, card_Icc_neg_mul]
    using h

end ResLin

/-! #### Bounded-weight `ℤ` and `ℚ` interpolation for canonical `LinearEquationalCalculus` -/

namespace LinearEquation

private theorem holds_iff_linEq {V R : Type*} [CommRing R] (coeff : V →₀ R) (rhs : R)
    (σ : V → Bool) :
    (LinearEquation.mk coeff rhs).Holds σ ↔ (ResLin.LinEq.mk coeff (-rhs)).Holds σ := by
  have hsum : (LinearEquation.mk coeff rhs).lhs σ =
      coeff.sum fun v a => if σ v then a else 0 := by
    rw [LinearEquation.lhs_eq_finsuppSum]
    refine Finsupp.sum_congr fun v _ => by cases σ v <;> simp
  simp only [LinearEquation.Holds, ResLin.LinEq.Holds, ResLin.LinEq.eval, hsum, neg_add_eq_zero]
  exact eq_comm

/-- Clearing denominators of `E : LinearEquation ℚ V` by a common positive multiple `D` of all
coefficient denominators yields an exact integer `LinearEquation ℤ V` with the same Boolean
solution set and `|EZ.coeff v| ≤ M` on `P` (using `0 = 1` when `¬ E.rhs.den ∣ D`, in which case
`E` has no 0/1 solutions). -/
theorem exists_int_holds_iff_of_den_dvd {V : Type*} (E : LinearEquation ℚ V) {D M : ℕ} (hD : 0 < D)
    {P : V → Prop} (hden_c : ∀ v, (E.coeff v).den ∣ D)
    (hbd : ∀ v, P v → (D : ℚ) * |E.coeff v| ≤ M) :
    ∃ EZ : LinearEquation ℤ V, (∀ σ, EZ.Holds σ ↔ E.Holds σ) ∧ ∀ v, P v → |EZ.coeff v| ≤ M := by
  obtain ⟨eZ, heZ_iff, heZ_M⟩ := ResLin.LinEq.hasClearedWeight_of_den_dvd
    (ResLin.LinEq.mk E.coeff (-E.rhs)) hD hden_c hbd
  refine ⟨⟨eZ.coeff, -eZ.const⟩, fun σ => ?_, heZ_M⟩
  have h1 := holds_iff_linEq eZ.coeff (-eZ.const) σ
  rw [neg_neg] at h1
  exact h1.trans ((heZ_iff σ).trans (holds_iff_linEq E.coeff E.rhs σ).symm)

/-- **Deciding `MemRight` for a single integer `LinearEquation`** with
`|E.coeff (.inr (.inl y))| ≤ M`: `≤ ⌈log₂ (2 M |Y| + 1)⌉ + 1` bits. -/
theorem ecomplexity_memRight_int_le {M : ℕ} {X Y Z : Type*} [Fintype Y]
    (E : LinearEquation ℤ (X ⊕ (Y ⊕ Z))) (hM : ∀ y, |E.coeff (.inr (.inl y))| ≤ M)
    (A : Set ((X → Bool) × (Y → Bool))) (B : Set ((X → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Decides (MemRight {σ | E.Holds σ})) A B ≤
      Nat.clog 2 (2 * M * Fintype.card Y + 1) + 1 := by
  classical
  have hY (q : Y → Bool) :
      E.lhs (Sum.elim (fun _ => false) (Sum.elim q fun _ => false)) =
        ∑ y : Y, E.coeff (.inr (.inl y)) * ((q y).toNat : ℤ) := by
    let E' : LinearEquation ℤ (Y ⊕ Z) := ⟨E.coeff.comapDomain Sum.inr Sum.inr_injective.injOn, 0⟩
    have hR : E.lhs (Sum.elim (fun _ => false) (Sum.elim q fun _ => false)) =
        E'.lhs (Sum.elim q fun _ => false) := by
      conv_lhs => rw [lhs_eq_finsuppSum, ← E.coeff.comapDomain_sumElim_comapDomain]
      rw [Finsupp.sum_sumElim]
      simp [E', lhs_eq_finsuppSum, Function.comp_def]
    rw [hR, E'.lhs_sumElim q (fun _ => false)]
    simp [E', lhs_eq_finsuppSum]
  have h := Protocol.ecomplexityFun_le_clog_card_finset_succ
    (Finset.Icc (-((M * Fintype.card Y : ℕ) : ℤ)) ((M * Fintype.card Y : ℕ) : ℤ))
    (fun a : (X → Bool) × (Y → Bool) =>
      ∑ y : Y, E.coeff (.inr (.inl y)) * ((a.2 y).toNat : ℤ))
    (fun a => by
      convert sum_coeff_mem_Icc hM a.2 using 2 with y
      cases a.2 y <;> rfl)
    (fun w (b : (X → Bool) × (Z → Bool)) =>
      decide (w + E.lhs (Sum.elim b.1 (Sum.elim (fun _ => false) b.2)) = E.rhs))
  rw [card_Icc_neg_mul] at h
  refine Protocol.ecomplexity_decides_le.trans (le_of_eq_of_le ?_ h)
  congr 1 with a b : 2
  have hadd := E.lhs_eq_add (σ := Sum.elim b.1 (Sum.elim a.2 b.2))
    (τ := Sum.elim (fun _ => false) (Sum.elim a.2 fun _ => false))
    (ρ := Sum.elim b.1 (Sum.elim (fun _ => false) b.2)) (by rintro (_ | _ | _) <;> simp)
  rw [hY a.2] at hadd
  exact decide_eq_decide.2 (iff_of_eq (congrArg (· = E.rhs) hadd))

/-- **Binary search on an integer `LinearEquation`**:
`≤ ⌈log₂ n⌉ · (⌈log₂ (2 M₀ n + 1)⌉ + 1)` bits. -/
theorem ecomplexity_search_int_le {n M₀ : ℕ} {Y Z : Type*}
    (E : LinearEquation ℤ (Fin n ⊕ Y)) (hM₀ : ∀ i, |E.coeff (.inl i)| ≤ M₀)
    (A : Set ((Fin n → Bool) × (Y → Bool))) (B : Set ((Fin n → Bool) × (Z → Bool))) :
    Protocol.ecomplexity (Search {σ | E.Holds σ} DiffersAt) A B ≤
      Nat.clog 2 n * (Nat.clog 2 (2 * M₀ * n + 1) + 1) := by
  classical
  set f : (Fin n → Bool) × (Y → Bool) → Fin n → ℤ :=
    fun a i => E.coeff (.inl i) * ((a.1 i).toNat : ℤ)
  set g : (Fin n → Bool) × (Z → Bool) → Fin n → ℤ :=
    fun b i => E.coeff (.inl i) * ((b.1 i).toNat : ℤ)
  have hf : ∀ a i, |f a i| ≤ M₀ := fun a i => by
    simp only [f, abs_mul]
    cases a.1 i <;> simp [hM₀ i]
  obtain ⟨p, hd, hp⟩ := Protocol.exists_search_append
    (fun a b l => (l.map (g b)).sum ≠ (l.map (f a)).sum) (fun _ _ h => h rfl)
    (fun a b l₁ l₂ h h₁ h₂ => h (by
      simp only [List.map_append, List.sum_append]
      rw [not_ne_iff.mp h₁, h₂]))
    n _ (fun l hl => exists_sublist_rel_Icc f g hf (· ≠ ·) l hl) (List.finRange n) (by simp)
  rw [List.length_finRange] at hd
  refine (Protocol.ecomplexity_le_depth (p := p) ?_).trans (by exact_mod_cast hd)
  intro a _ b _ h1 h2
  have hne : ((List.finRange n).map (g b)).sum ≠ ((List.finRange n).map (f a)).sum := by
    simp only [f, g, ← Fin.sum_univ_def]
    intro heq
    apply h2
    change E.lhs (Sum.elim b.1 a.2) = E.rhs
    rw [E.lhs_sumElim b.1 a.2, heq, ← E.lhs_sumElim a.1 a.2]
    exact h1
  obtain ⟨i, hi, hgi⟩ := hp a b hne
  simp only [List.map_singleton, List.sum_singleton] at hgi
  exact ⟨i, hi, fun heq => hgi (by simp [f, g, heq])⟩

end LinearEquation

namespace LinearEquationalCalculus

private theorem exists_circuit_of_comm {n t : ℕ} {Y Z R : Type*} [Semiring R] [Nontrivial R]
    {ΓA : Set (LinearEquation R (Fin n ⊕ Y))} {ΓB : Set (LinearEquation R (Fin n ⊕ Z))}
    {ls : List (LinearEquation R (Fin n ⊕ (Y ⊕ Z)))}
    (h : LineProof (rules R (Fin n ⊕ (Y ⊕ Z)))
      (LinearEquation.relabel (Sum.map id Sum.inl) '' ΓA ∪
        LinearEquation.relabel (Sum.map id Sum.inr) '' ΓB) ls)
    (hc : LinearEquation.contra ∈ ls)
    (hmem : ∀ E ∈ ls, Protocol.ecomplexity (Decides (MemRight {σ | E.Holds σ}))
      (Models ((fun E => {σ | E.Holds σ}) '' ΓA))
      (Models ((fun E => {σ | E.Holds σ}) '' ΓB)) ≤ t)
    (hsearch : ∀ E ∈ ΓA, Protocol.ecomplexity (Search {σ | E.Holds σ} DiffersAt)
      (Models ((fun E => {σ | E.Holds σ}) '' ΓA))
      (Models ((fun E => {σ | E.Holds σ}) '' ΓB)) ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Boolean.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Boolean.interpretation v 0 = false := by
  obtain ⟨C, hsize, hU, hV⟩ := (isSemanticRefutation h hc).exists_circuit (t := t)
    (fun j => hmem _ (List.mem_reverse.1 (List.getElem_mem j.isLt)))
    (fun _ _ hS _ => by
      obtain ⟨E, hE, rfl⟩ := hS
      exact hsearch E hE)
  rw [List.length_reverse] at hsize
  exact ⟨C, hsize, fun u q hq => hU u q (by simpa [Models] using hq),
    fun v r hr => hV v r (by simpa [Models] using hr)⟩

/-- **Feasible interpolation for canonical `LinearEquationalCalculus` over `ℤ`** with bounded
coefficients (`≤ M₀` on shared variables in `Γ_A` and `≤ M` on `Y`-variables in `ls`). -/
theorem exists_circuit_int {n M₀ M t : ℕ} {Y Z : Type*} [Fintype Y]
    {ΓA : Set (LinearEquation ℤ (Fin n ⊕ Y))} {ΓB : Set (LinearEquation ℤ (Fin n ⊕ Z))}
    {ls : List (LinearEquation ℤ (Fin n ⊕ (Y ⊕ Z)))}
    (h : LineProof (rules ℤ (Fin n ⊕ (Y ⊕ Z)))
      (LinearEquation.relabel (Sum.map id Sum.inl) '' ΓA ∪
        LinearEquation.relabel (Sum.map id Sum.inr) '' ΓB) ls)
    (hc : LinearEquation.contra ∈ ls)
    (hM₀ : ∀ E ∈ ΓA, ∀ i, |E.coeff (.inl i)| ≤ M₀)
    (hM : ∀ E ∈ ls, ∀ y, |E.coeff (.inr (.inl y))| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * Fintype.card Y + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 n * (Nat.clog 2 (2 * M₀ * n + 1) + 1) ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Boolean.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Boolean.interpretation v 0 = false :=
  exists_circuit_of_comm h hc
    (fun E hE => (LinearEquation.ecomplexity_memRight_int_le E (hM E hE) _ _).trans
      (by exact_mod_cast ht₂))
    (fun E hE => (LinearEquation.ecomplexity_search_int_le E (hM₀ E hE) _ _).trans
      (by exact_mod_cast ht₃))

/-- **Feasible interpolation for canonical `LinearEquationalCalculus` over `ℚ`** with cleared
integer weight (`≤ M₀` on shared variables in `Γ_A` and `≤ M` on `Y`-variables in `ls`). -/
theorem exists_circuit_rat {n M₀ M t : ℕ} {Y Z : Type*} [Fintype Y]
    {ΓA : Set (LinearEquation ℚ (Fin n ⊕ Y))} {ΓB : Set (LinearEquation ℚ (Fin n ⊕ Z))}
    {ls : List (LinearEquation ℚ (Fin n ⊕ (Y ⊕ Z)))}
    (h : LineProof (rules ℚ (Fin n ⊕ (Y ⊕ Z)))
      (LinearEquation.relabel (Sum.map id Sum.inl) '' ΓA ∪
        LinearEquation.relabel (Sum.map id Sum.inr) '' ΓB) ls)
    (hc : LinearEquation.contra ∈ ls)
    (hM₀ : ∀ E ∈ ΓA, ∃ EZ : LinearEquation ℤ (Fin n ⊕ Y),
      (∀ σ, EZ.Holds σ ↔ E.Holds σ) ∧ ∀ i, |EZ.coeff (.inl i)| ≤ M₀)
    (hM : ∀ E ∈ ls, ∃ EZ : LinearEquation ℤ (Fin n ⊕ (Y ⊕ Z)),
      (∀ σ, EZ.Holds σ ↔ E.Holds σ) ∧ ∀ y, |EZ.coeff (.inr (.inl y))| ≤ M)
    (ht₂ : Nat.clog 2 (2 * M * Fintype.card Y + 1) + 1 ≤ t)
    (ht₃ : Nat.clog 2 n * (Nat.clog 2 (2 * M₀ * n + 1) + 1) ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      (∀ u q, (∀ E ∈ ΓA, E.Holds (Sum.elim u q)) → C.eval Boolean.interpretation u 0 = true) ∧
      ∀ v r, (∀ E ∈ ΓB, E.Holds (Sum.elim v r)) → C.eval Boolean.interpretation v 0 = false :=
  exists_circuit_of_comm h hc
    (fun E hE => by
      obtain ⟨EZ, hEZ_iff, hEZ_M⟩ := hM E hE
      rw [show ({σ | E.Holds σ} : Set _) = {σ | EZ.Holds σ} from Set.ext fun σ => (hEZ_iff σ).symm]
      exact (LinearEquation.ecomplexity_memRight_int_le EZ hEZ_M _ _).trans (by exact_mod_cast ht₂))
    (fun E hE => by
      obtain ⟨EZ, hEZ_iff, hEZ_M⟩ := hM₀ E hE
      rw [show ({σ | E.Holds σ} : Set _) = {σ | EZ.Holds σ} from Set.ext fun σ => (hEZ_iff σ).symm]
      exact (LinearEquation.ecomplexity_search_int_le EZ hEZ_M _ _).trans (by exact_mod_cast ht₃))

end LinearEquationalCalculus

/-! #### General and monotone feasible interpolation for bounded multi-variable width `Res(lin_R)`
-/

namespace ResLin

private theorem linClause_mem_bound_le {e : ℕ∞} {k d c t : ℕ}
    (he : e ≤ k * c + 2) (hk : k ≤ d) (ht : d * c + 2 ≤ t) : e ≤ t :=
  he.trans <| by exact_mod_cast (Nat.add_le_add_right (Nat.mul_le_mul_right c hk) 2).trans ht

/-- **General feasible interpolation for bounded multi-variable width `Res(lin_R)` over a finite
ring `R`** [Krajíček][Krajicek1997]: every `s`-line `ResLin.IsProof` refutation of
`φ.appendShared ψ` with at most `d` multi-variable equations (`2 ≤ e.coeff.support.card`) per line
yields a De Morgan circuit of size at most `(s · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)`. -/
theorem IsProof.exists_circuit_of_fintype {n d w t : ℕ} {Y Z R : Type*}
    [DecidableEq Y] [DecidableEq Z] [Finite Y] [Finite Z]
    [CommRing R] [DecidableEq R] [Nontrivial R] [Fintype R]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)} {ls : List (LinClause (Fin n ⊕ (Y ⊕ Z)) R)}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls) (hbot : (∅ : LinClause _ R) ∈ ls)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (ht₂ : d * Nat.clog 2 (Fintype.card R) + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Boolean.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Boolean.interpretation u 0 := by
  simpa only [List.length_reverse] using cnf_exists_circuit_of_semRef
    (h.isSemanticRefutation hbot)
    (fun j => linClause_mem_bound_le (ecomplexity_memRight_linClause_le _ _ _)
      (hd _ (List.mem_reverse.1 (List.getElem_mem j.isLt))) ht₂) hw htw

/-- **Monotone `𝒜`-side feasible interpolation for bounded multi-variable width `Res(lin_R)` over
a finite ring `R`** (e.g., `ZMod p`, `p ≥ 2`). -/
theorem IsProof.exists_monotone_circuit_of_fintype {n d w t : ℕ} {Y Z R : Type*}
    [DecidableEq Y] [DecidableEq Z] [Finite Y] [Finite Z]
    [CommRing R] [DecidableEq R] [Nontrivial R] [Fintype R]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)} {ls : List (LinClause (Fin n ⊕ (Y ⊕ Z)) R)}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls) (hbot : (∅ : LinClause _ R) ∈ ls)
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (ht₂ : d * Nat.clog 2 (Fintype.card R) + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  simpa only [List.length_reverse] using cnf_exists_monotone_circuit_of_semRef
    (h.isSemanticRefutation hbot)
    (fun j => linClause_mem_bound_le (ecomplexity_memRight_linClause_le _ _ _)
      (hd _ (List.mem_reverse.1 (List.getElem_mem j.isLt))) ht₂) hpos hw htw

/-- **Monotone `ℬ`-side feasible interpolation for bounded multi-variable width `Res(lin_R)` over
a finite ring `R`** (shared variables negative-only in `ψ`, using Part 1
`exists_monotone_circuit_right`). -/
theorem IsProof.exists_monotone_circuit_right_of_fintype {n d w t : ℕ} {Y Z R : Type*}
    [DecidableEq Y] [DecidableEq Z] [Finite Y] [Finite Z]
    [CommRing R] [DecidableEq R] [Nontrivial R] [Fintype R]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)} {ls : List (LinClause (Fin n ⊕ (Y ⊕ Z)) R)}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls) (hbot : (∅ : LinClause _ R) ∈ ls)
    (hneg : ∀ c ∈ ψ, ∀ i b, (.inl i, b) ∈ c → b = false)
    (hw : ∀ c ∈ ψ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (ht₁ : d * Nat.clog 2 (Fintype.card R) + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  simpa only [List.length_reverse] using cnf_exists_monotone_circuit_right_of_semRef
    (h.isSemanticRefutation hbot)
    (fun j => linClause_mem_bound_le (ecomplexity_memLeft_linClause_le _ _ _)
      (hd _ (List.mem_reverse.1 (List.getElem_mem j.isLt))) ht₁) hneg hw htw

/-- **Monotone `𝒜`-side feasible interpolation for bounded multi-variable width
`Res(lin_{ZMod p})`** (`NeZero p`, `2 ≤ p`). -/
theorem IsProof.exists_monotone_circuit_zmod {n p d w t : ℕ} [NeZero p] (hp : 2 ≤ p)
    {Y Z : Type*} [DecidableEq Y] [DecidableEq Z] [Finite Y] [Finite Z]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)}
    {ls : List (LinClause (Fin n ⊕ (Y ⊕ Z)) (ZMod p))}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls)
    (hbot : (∅ : LinClause _ (ZMod p)) ∈ ls)
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (ht₂ : d * Nat.clog 2 p + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  have : Fact (1 < p) := ⟨by omega⟩
  exact h.exists_monotone_circuit_of_fintype hbot hpos hw hd
    (by simpa [ZMod.card] using ht₂) htw

/-- **Semantic 2-premise `Res(lin_{ZMod p})` monotone interpolation**: holds for ANY semantic
refutation whose lines are `ResLin.LinClause`s over `ZMod p` with at most `d` multi-variable
equations (`2 ≤ e.coeff.support.card`), independent of syntactic rules. -/
theorem exists_monotone_circuit_of_semanticRefutation_linClause_zmod {n k p d w t : ℕ} [NeZero p]
    (hp : 2 ≤ p) {Y Z : Type*} [Finite Y] [Finite Z]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)}
    {L : Fin k → LinClause (Fin n ⊕ (Y ⊕ Z)) (ZMod p)}
    (hD : IsSemanticRefutation (initSets ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ φ})
      ((fun c => {σ | c.eval σ = true}) '' {c | c ∈ ψ}))
      fun j => {σ | (L j).Holds σ})
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ j, ((L j).filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (ht₂ : d * Nat.clog 2 p + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (k * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  have : Fact (1 < p) := ⟨by omega⟩
  exact cnf_exists_monotone_circuit_of_semRef hD
    (fun j => linClause_mem_bound_le (ecomplexity_memRight_linClause_le (L j) _ _) (hd j)
      (by simpa [ZMod.card] using ht₂)) hpos hw htw

/-- **Monotone feasible interpolation for bounded multi-variable width `Res(lin_ℤ)`** (at most `d`
multi-variable equations per line, `Y`-variable coefficients bounded by `M` on multi-variable
equations). -/
theorem IsProof.exists_monotone_circuit_int {n d w M t : ℕ} {Y Z : Type*}
    [DecidableEq Y] [DecidableEq Z] [Fintype Y] [Finite Z]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)} {ls : List (LinClause (Fin n ⊕ (Y ⊕ Z)) ℤ)}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls) (hbot : (∅ : LinClause _ ℤ) ∈ ls)
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (hM : ∀ C ∈ ls, ∀ e ∈ C, 2 ≤ e.coeff.support.card → ∀ y, |e.coeff (.inr (.inl y))| ≤ M)
    (ht₂ : d * Nat.clog 2 (2 * M * Fintype.card Y + 1) + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  simpa only [List.length_reverse] using cnf_exists_monotone_circuit_of_semRef
    (h.isSemanticRefutation hbot)
    (fun j =>
      let hmem := List.mem_reverse.1 (List.getElem_mem j.isLt)
      linClause_mem_bound_le (ecomplexity_memRight_linClause_int_le _ (hM _ hmem) _ _)
        (hd _ hmem) ht₂) hpos hw htw

/-- **Monotone feasible interpolation for bounded multi-variable width `Res(lin_ℚ)`** (at most `d`
multi-variable equations per line, cleared integer weight `≤ M` on `Y`-variables for multi-variable
equations). -/
theorem IsProof.exists_monotone_circuit_rat {n d w M t : ℕ} {Y Z : Type*}
    [DecidableEq Y] [DecidableEq Z] [Fintype Y] [Finite Z]
    {φ : CNF (Fin n ⊕ Y)} {ψ : CNF (Fin n ⊕ Z)} {ls : List (LinClause (Fin n ⊕ (Y ⊕ Z)) ℚ)}
    (h : IsProof (cnfToLinClauses (φ.appendShared ψ)) ls) (hbot : (∅ : LinClause _ ℚ) ∈ ls)
    (hpos : ∀ c ∈ φ, ∀ i b, (.inl i, b) ∈ c → b = true)
    (hw : ∀ c ∈ φ, (CNF.sharedVars c).card ≤ w)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (hM : ∀ C ∈ ls, ∀ e ∈ C, 2 ≤ e.coeff.support.card →
      e.HasClearedWeight (fun w => ∃ y, w = .inr (.inl y)) M)
    (ht₂ : d * Nat.clog 2 (2 * M * Fintype.card Y + 1) + 2 ≤ t)
    (htw : Nat.clog 2 w ≤ t) :
    ∃ C : Circuit Monotone.signature n 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      φ.IsInterpolant ψ fun u => C.eval Monotone.interpretation u 0 := by
  simpa only [List.length_reverse] using cnf_exists_monotone_circuit_of_semRef
    (h.isSemanticRefutation hbot)
    (fun j =>
      let hmem := List.mem_reverse.1 (List.getElem_mem j.isLt)
      linClause_mem_bound_le (ecomplexity_memRight_linClause_rat_le _ (hM _ hmem) _ _)
        (hd _ hmem) ht₂) hpos hw htw

/-! #### Non-vacuous zero-multi-variable compilation of Resolution proofs into `Res(lin_R)` -/

private theorem lit_eq_lit_iff {V R : Type*} [Ring R] [Nontrivial R] {v w : V} {b₁ b₂ : Bool} :
    (LinEq.lit v b₁ : LinEq V R) = LinEq.lit w b₂ ↔ v = w ∧ b₁ = b₂ := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ => by subst h₁; subst h₂; rfl⟩
  · have hv := congrFun (congrArg (fun e : LinEq V R => (e.coeff : V → R)) h) v
    by_contra hne
    cases b₁ <;> cases b₂ <;> simp [LinEq.lit, Finsupp.single_eq_of_ne hne] at hv
  · have hc := congrArg LinEq.const h
    cases b₁ <;> cases b₂ <;> simp [LinEq.lit] at hc ⊢

/-- **Non-vacuity compilation**: every Resolution refutation `φ.IsProof ls` (`[] ∈ ls`) compiles
over any nontrivial commutative ring `R` into a `ResLin.IsProof (cnfToLinClauses φ) ls'` of length
at most `2 * ls.length` whose every line contains **zero** multi-variable equations
(`(C.filter fun e => 2 ≤ e.coeff.support.card).card = 0`). -/
theorem exists_isProof_multiVar_zero_of_isProof {V R : Type*} [DecidableEq V]
    [CommRing R] [DecidableEq R] [Nontrivial R]
    {φ : CNF V} {ls : List (Clause V)} (h : φ.IsProof ls) (hbot : [] ∈ ls) :
    ∃ ls' : List (LinClause V R),
      IsProof (cnfToLinClauses φ) ls' ∧ ∅ ∈ ls' ∧ ls'.length ≤ 2 * ls.length ∧
      ∀ C ∈ ls', (C.filter fun e => 2 ≤ e.coeff.support.card).card = 0 := by
  have hcl_card : ∀ (c : Clause V), ∀ e ∈ (clauseToLinClause (R := R) c),
      e.coeff.support.card ≤ 1 := fun c e he => by
    obtain ⟨⟨v, b⟩, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    cases b <;> simp [LinEq.lit]
  have hsim : ∀ ls₀ : List (Clause V), φ.IsProof ls₀ →
      ∃ ls' : List (LinClause V R),
        IsProof (cnfToLinClauses φ) ls' ∧
        (∀ c ∈ ls₀, clauseToLinClause (R := R) c ∈ ls') ∧
        ls'.length ≤ 2 * ls₀.length ∧
        ∀ C ∈ ls', ∀ e ∈ C, e.coeff.support.card ≤ 1 := by
    intro ls₀ hls₀
    induction hls₀ with
    | nil => exact ⟨[], .nil, by simp, by simp, by simp⟩
    | mem _ hc ih =>
      obtain ⟨ls', hls', hmem, hlen', hcard'⟩ := ih
      refine ⟨clauseToLinClause _ :: ls', hls'.hyp ⟨_, hc, rfl⟩,
        fun c hc' => by rcases List.mem_cons.mp hc' with rfl | hm <;> simp [*],
        by simp; omega,
        fun C hC => by rcases List.mem_cons.mp hC with rfl | hC'; exacts [hcl_card _, hcard' C hC']⟩
    | @resolvent ls₁ c₁ c₂ v _ hc₁ hc₂ hv₁ hv₂ ih =>
      obtain ⟨ls', hls', hmem, hlen', hcard'⟩ := ih
      let C₁ := (clauseToLinClause (R := R) c₁).erase (LinEq.lit v true)
      let C₂ := (clauseToLinClause (R := R) c₂).erase (LinEq.lit v false)
      have hv1 : LinEq.lit v true ∈ (clauseToLinClause (R := R) c₁) :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, true), hv₁, rfl⟩)
      have hv2 : LinEq.lit v false ∈ (clauseToLinClause (R := R) c₂) :=
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v, false), hv₂, rfl⟩)
      have h1 : insert (LinEq.lit v true) C₁ ∈ ls' := by
        rw [Finset.insert_erase hv1]; exact hmem c₁ hc₁
      have h2 : insert (LinEq.lit v false) C₂ ∈ ls' := by
        rw [Finset.insert_erase hv2]; exact hmem c₂ hc₂
      have hcomb_eq : (1 : R) • (LinEq.lit v true : LinEq V R) +
          (-1 : R) • (LinEq.lit v false) = LinEq.ofConst (-1) := by
        ext x <;> simp [LinEq.lit, LinEq.ofConst]
      have hStep1 : IsProof (cnfToLinClauses φ)
          (insert (LinEq.ofConst (-1 : R)) (C₁ ∪ C₂) :: ls') := by
        simpa [hcomb_eq] using hls'.linComb (1 : R) (-1 : R) h1 h2
      have hStep2 : IsProof (cnfToLinClauses φ)
          ((C₁ ∪ C₂) :: insert (LinEq.ofConst (-1 : R)) (C₁ ∪ C₂) :: ls') :=
        hStep1.simplify (neg_ne_zero.mpr one_ne_zero) List.mem_cons_self
      have hsub : C₁ ∪ C₂ = clauseToLinClause (R := R) (c₁.resolvent c₂ v) := by
        ext e
        simp only [C₁, C₂, Finset.mem_union, Finset.mem_erase, clauseToLinClause,
          List.mem_toFinset, List.mem_map, Clause.mem_resolvent, Prod.exists]
        constructor
        · rintro (⟨hne', w, b, hw, rfl⟩ | ⟨hne', w, b, hw, rfl⟩)
          · exact ⟨w, b, Or.inl ⟨hw, fun heq => hne' (lit_eq_lit_iff.2 (Prod.mk.inj heq))⟩, rfl⟩
          · exact ⟨w, b, Or.inr ⟨hw, fun heq => hne' (lit_eq_lit_iff.2 (Prod.mk.inj heq))⟩, rfl⟩
        · rintro ⟨w, b, (⟨hw, hne'⟩ | ⟨hw, hne'⟩), rfl⟩
          · exact Or.inl ⟨fun heq => hne' (Prod.ext (lit_eq_lit_iff.1 heq).1
              (lit_eq_lit_iff.1 heq).2), w, b, hw, rfl⟩
          · exact Or.inr ⟨fun heq => hne' (Prod.ext (lit_eq_lit_iff.1 heq).1
              (lit_eq_lit_iff.1 heq).2), w, b, hw, rfl⟩
      rw [hsub] at hStep2
      refine ⟨_, hStep2, fun c hc => by rcases List.mem_cons.mp hc with rfl | hm <;> simp [*],
        by simp; omega, fun C hC e he => ?_⟩
      rcases List.mem_cons.mp hC with rfl | hC1
      · exact hcl_card _ e he
      · rcases List.mem_cons.mp hC1 with rfl | hC2
        · rcases Finset.mem_insert.mp he with rfl | he'
          · simp [LinEq.ofConst]
          · exact hcl_card (c₁.resolvent c₂ v) e (hsub ▸ he')
        · exact hcard' C hC2 e he
  obtain ⟨ls', hls', hmem, hlen', hcard'⟩ := hsim ls h
  refine ⟨ls', hls', by simpa [clauseToLinClause] using hmem [] hbot, hlen', fun C hC =>
    Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he => by
      have := hcard' C hC e he; omega)⟩

/-- **Unconditional non-vacuity on `CNF.cliqueColoring`**: for all `n, k, r` with `r < k` and every
nontrivial commutative ring `R`, there exists a `ResLin.IsProof` refutation `ls` of
`CNF.cliqueColoring n k r` over `R` whose every line has **zero** multi-variable equations (hence
satisfying the bounded multi-variable width hypotheses of all Part 4 lower bounds for every
`d ≥ 0` and every `M ≥ 0`). -/
theorem exists_isProof_multiVar_zero_cliqueColoring {n k r : ℕ} (hrk : r < k)
    (R : Type*) [CommRing R] [DecidableEq R] [Nontrivial R] :
    ∃ ls : List (LinClause (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)) R),
      IsProof (cnfToLinClauses (CNF.cliqueColoring n k r)) ls ∧ (∅ : LinClause _ R) ∈ ls ∧
      ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card = 0 := by
  obtain ⟨_, lsR, hlsR, hnilR, -⟩ :=
    CNF.exists_refutableInSize_iff_not_satisfiable.2 (CNF.not_satisfiable_cliqueColoring hrk)
  obtain ⟨ls', hls', hbot, -, hzero⟩ := exists_isProof_multiVar_zero_of_isProof (R := R) hlsR hnilR
  exact ⟨ls', hls', hbot, hzero⟩

/-! ### Part 4: Unconditional Exponential Bounded Multi-Variable Width `Res(lin_R)` Lower Bounds on
`CNF.cliqueColoring` -/

section CliqueColoringLowerBounds

private theorem sharedVars_clique_le_one (n k : ℕ) :
    ∀ c ∈ CNF.clique n k, (CNF.sharedVars c).card ≤ 1 := by
  intro c hc
  rcases CNF.mem_clique.mp hc with ⟨u, rfl⟩ | ⟨u, v, -, i, rfl⟩ | ⟨u, v, -, i, j, hij, rfl⟩
  · have hemp : CNF.sharedVars (CNF.cliqueMemberClause n u) = ∅ := by
      ext e; simp [CNF.sharedVars, CNF.cliqueMemberClause]
    simp [hemp]
  · simp [CNF.sharedVars, CNF.cliqueDistinctClause]
  · simp [CNF.sharedVars, CNF.cliqueEdgeClause]

/-- Combine Alon–Boppana (`Monotone.two_pow_lt_size_of_separates_sqrt`) with the semantic-derivation
size bound `(s · 2 ^ (2 t) + 1) · 2 ^ (2 t + 1)` at `t = ⌊n^{1/4}⌋ / 16`. -/
private theorem two_pow_div_eight_lt_of_separates_bound {n k s : ℕ}
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    {C : Circuit Monotone.signature (edgeCount n) 1}
    (hsize : C.size ≤ (s * 2 ^ (2 * (n.sqrt.sqrt / 16)) + 1) * 2 ^ (2 * (n.sqrt.sqrt / 16) + 1))
    (hsep : Separates k (k - 1) fun x => C.eval Monotone.interpretation x 0) :
    2 ^ (n.sqrt.sqrt / 8) < s := by
  have hq : 1024 ≤ n.sqrt.sqrt := Nat.le_sqrt.2 (Nat.le_sqrt.2 (by omega))
  let t := n.sqrt.sqrt / 16
  let l := n.sqrt.sqrt / 2
  have hlt : 4 * t + 2 ≤ l := by dsimp only [t, l]; omega
  have hlb : 2 ^ l < (s * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) :=
    (Monotone.two_pow_lt_size_of_separates_sqrt hn hk hk' hsep).trans_le hsize
  have hpeel : 2 ^ (l - (4 * t + 2)) < s := by
    by_contra hle; push Not at hle
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · have : 2 ^ (2 * t + 1) ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) (by omega)
      simp at hlb; omega
    · have h1 : s * 2 ^ (2 * t) + 1 ≤ 2 * (s * 2 ^ (2 * t)) := by
        have := Nat.mul_pos hs (Nat.two_pow_pos (2 * t)); omega
      have h2 : (s * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ≤ 2 ^ l := calc
        (s * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1)
            ≤ 2 * (s * 2 ^ (2 * t)) * 2 ^ (2 * t + 1) := Nat.mul_le_mul_right _ h1
        _ = s * 2 ^ (4 * t + 2) := by rw [mul_left_comm, mul_assoc, ← pow_succ', ← pow_add]; ring_nf
        _ ≤ 2 ^ (l - (4 * t + 2)) * 2 ^ (4 * t + 2) := Nat.mul_le_mul_right _ hle
        _ = 2 ^ l := by rw [← pow_add, Nat.sub_add_cancel hlt]
      omega
  exact (Nat.pow_le_pow_right (by omega) (by dsimp only [t, l]; omega :
    n.sqrt.sqrt / 8 ≤ l - (4 * t + 2))).trans_lt hpeel

/-- **Monotone feasible interpolation for bounded multi-variable width `Res(lin_{ZMod p})` on
`CNF.cliqueColoring`**. -/
theorem exists_separates_of_isProof_cliqueColoring_zmod {n k r p d t : ℕ} [NeZero p] (hp : 2 ≤ p)
    {ls : List (LinClause (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin r)) (ZMod p))}
    (h : IsProof (cnfToLinClauses (CNF.cliqueColoring n k r)) ls)
    (hbot : (∅ : LinClause _ (ZMod p)) ∈ ls)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (ht : d * Nat.clog 2 p + 2 ≤ t) :
    ∃ C : Circuit Monotone.signature (edgeCount n) 1,
      C.size ≤ (ls.length * 2 ^ (2 * t) + 1) * 2 ^ (2 * t + 1) ∧
      Separates k r fun x => C.eval Monotone.interpretation x 0 := by
  obtain ⟨C, hsize, hint⟩ := h.exists_monotone_circuit_zmod (w := 1) (t := t) hp hbot
    (fun c hc i b hm => CNF.eq_true_of_mem_clique hc hm) (sharedVars_clique_le_one n k) hd ht
    (by simp)
  exact ⟨C, hsize, CNF.isInterpolant_clique_coloring_iff.mp hint⟩

/-- **Explicit `2 ^ Ω(n^{1/4})` exponential bounded multi-variable width `Res(lin_{ZMod p})` lower
bound on `CNF.cliqueColoring`** [Krajíček][Krajicek1997]: for every `n ≥ 2 ^ 40`,
`⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, modulus `p ≥ 2`, and multi-variable width `d` with
`d * ⌈log₂ p⌉ + 2 ≤ ⌊n^{1/4}⌋ / 16`, every `ResLin.IsProof` refutation `ls` of
`CNF.cliqueColoring n k (k - 1)` over `ZMod p` having at most `d` multi-variable equations per
clause has strictly more than `2 ^ (⌊n^{1/4}⌋ / 8)` lines. Non-vacuous for all `d ≥ 0` via
`exists_isProof_multiVar_zero_cliqueColoring`. -/
theorem two_pow_div_eight_lt_length_cliqueColoring_zmod {n k p d : ℕ} [NeZero p] (hp : 2 ≤ p)
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    {ls : List (LinClause (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin (k - 1))) (ZMod p))}
    (h : IsProof (cnfToLinClauses (CNF.cliqueColoring n k (k - 1))) ls)
    (hbot : (∅ : LinClause _ (ZMod p)) ∈ ls)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (hdt : d * Nat.clog 2 p + 2 ≤ n.sqrt.sqrt / 16) :
    2 ^ (n.sqrt.sqrt / 8) < ls.length := by
  obtain ⟨C, hsize, hsep⟩ := exists_separates_of_isProof_cliqueColoring_zmod hp h hbot hd hdt
  exact two_pow_div_eight_lt_of_separates_bound hn hk hk' hsize hsep

private theorem two_pow_div_eight_lt_of_cliqueColoring_interpolant {n k s : ℕ}
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    (hex : ∃ C : Circuit Monotone.signature (edgeCount n) 1,
      C.size ≤ (s * 2 ^ (2 * (n.sqrt.sqrt / 16)) + 1) * 2 ^ (2 * (n.sqrt.sqrt / 16) + 1) ∧
      (CNF.clique n k).IsInterpolant (CNF.coloring n (k - 1))
        fun u => C.eval Monotone.interpretation u 0) :
    2 ^ (n.sqrt.sqrt / 8) < s := by
  obtain ⟨C, hsize, hint⟩ := hex
  exact two_pow_div_eight_lt_of_separates_bound hn hk hk' hsize
    (CNF.isInterpolant_clique_coloring_iff.mp hint)

private theorem pow_four_sixteen_sqrt_bounds {r : ℕ} (hr : 64 ≤ r) :
    ((16 * r) ^ 4).sqrt = (16 * r) ^ 2 ∧
      ((16 * r) ^ 4).sqrt.sqrt = 16 * r ∧ 2 ^ 40 ≤ (16 * r) ^ 4 := by
  have hsqrt : ((16 * r) ^ 4).sqrt = (16 * r) ^ 2 := by
    rw [show (16 * r) ^ 4 = (16 * r) ^ 2 * (16 * r) ^ 2 by ring, Nat.sqrt_eq]
  have hssqrt : ((16 * r) ^ 4).sqrt.sqrt = 16 * r := by
    rw [hsqrt, show (16 * r) ^ 2 = (16 * r) * (16 * r) by ring, Nat.sqrt_eq]
  have h40 : 2 ^ 40 ≤ (16 * r) ^ 4 :=
    (show (2 ^ 40 : ℕ) = 1024 ^ 4 by norm_num) ▸ Nat.pow_le_pow_left (by omega : 1024 ≤ 16 * r) 4
  exact ⟨hsqrt, hssqrt, h40⟩

/-- **Explicit `2 ^ Ω(n^{1/4})` exponential bounded multi-variable width `Res(lin_ℤ)` lower bound
on `CNF.cliqueColoring`**: for every `n ≥ 2 ^ 40`, `⌊√n⌋ < k ≤ ⌊√n⌋ + 2`, multi-variable width `d`,
and `Y`-coefficient bound `M` on multi-variable equations with
`d * ⌈log₂ (2 M k n + 1)⌉ + 2 ≤ ⌊n^{1/4}⌋ / 16`, every `ResLin.IsProof` refutation `ls` of
`CNF.cliqueColoring n k (k - 1)` over `ℤ` has strictly more than `2 ^ (⌊n^{1/4}⌋ / 8)` lines.
Non-vacuous for all `d ≥ 0, M ≥ 0` via `exists_isProof_multiVar_zero_cliqueColoring`. -/
theorem two_pow_div_eight_lt_length_cliqueColoring_int {n k d M : ℕ}
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    {ls : List (LinClause (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin (k - 1))) ℤ)}
    (h : IsProof (cnfToLinClauses (CNF.cliqueColoring n k (k - 1))) ls)
    (hbot : (∅ : LinClause _ ℤ) ∈ ls)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (hM : ∀ C ∈ ls, ∀ e ∈ C, 2 ≤ e.coeff.support.card → ∀ y, |e.coeff (.inr (.inl y))| ≤ M)
    (hdt : d * Nat.clog 2 (2 * M * (k * n) + 1) + 2 ≤ n.sqrt.sqrt / 16) :
    2 ^ (n.sqrt.sqrt / 8) < ls.length :=
  two_pow_div_eight_lt_of_cliqueColoring_interpolant hn hk hk' <|
    h.exists_monotone_circuit_int (w := 1) (t := n.sqrt.sqrt / 16) hbot
      (fun _ hc _ _ hm => CNF.eq_true_of_mem_clique hc hm) (sharedVars_clique_le_one n k) hd hM
      (by simpa [Fintype.card_prod] using hdt) (by simp)

/-- **Explicit `2 ^ Ω(n^{1/4})` exponential bounded multi-variable width `Res(lin_ℚ)` lower bound
on `CNF.cliqueColoring`** (for multi-variable equations with cleared integer weight `≤ M` on
`Y`-variables). Non-vacuous for all `d ≥ 0, M ≥ 0` via
`exists_isProof_multiVar_zero_cliqueColoring`. -/
theorem two_pow_div_eight_lt_length_cliqueColoring_rat {n k d M : ℕ}
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2)
    {ls : List (LinClause (Fin (edgeCount n) ⊕ (Fin k × Fin n ⊕ Fin n × Fin (k - 1))) ℚ)}
    (h : IsProof (cnfToLinClauses (CNF.cliqueColoring n k (k - 1))) ls)
    (hbot : (∅ : LinClause _ ℚ) ∈ ls)
    (hd : ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d)
    (hM : ∀ C ∈ ls, ∀ e ∈ C, 2 ≤ e.coeff.support.card →
      e.HasClearedWeight (fun w => ∃ y, w = .inr (.inl y)) M)
    (hdt : d * Nat.clog 2 (2 * M * (k * n) + 1) + 2 ≤ n.sqrt.sqrt / 16) :
    2 ^ (n.sqrt.sqrt / 8) < ls.length :=
  two_pow_div_eight_lt_of_cliqueColoring_interpolant hn hk hk' <|
    h.exists_monotone_circuit_rat (w := 1) (t := n.sqrt.sqrt / 16) hbot
      (fun _ hc _ _ hm => CNF.eq_true_of_mem_clique hc hm) (sharedVars_clique_le_one n k) hd hM
      (by simpa [Fintype.card_prod] using hdt) (by simp)

/-- **No polynomial-size fixed multi-variable width `Res(lin_{ZMod p})` refutations of
`CNF.cliqueColoring`**. -/
theorem not_exists_polynomiallyBounded_refutation_cliqueColoring_zmod (p d : ℕ) [NeZero p]
    (hp : 2 ≤ p) :
    ¬ ∃ f : ℕ → ℕ, PolynomiallyBounded f ∧
      ∀ n, ∃ ls : List (LinClause (Fin (edgeCount n) ⊕
          (Fin (n.sqrt + 1) × Fin n ⊕ Fin n × Fin n.sqrt)) (ZMod p)),
        IsProof (cnfToLinClauses (CNF.cliqueColoring n (n.sqrt + 1) n.sqrt)) ls ∧
        (∅ : LinClause _ (ZMod p)) ∈ ls ∧ ls.length ≤ f n ∧
        ∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d := by
  rintro ⟨f, hf, hfam⟩
  have hg : PolynomiallyBounded fun k => f ((16 * (k + d * Nat.clog 2 p + 64)) ^ 4) :=
    hf.comp (by fun_prop)
  obtain ⟨k, hk⟩ := hg.eventually_lt_two_pow.exists
  let r := k + d * Nat.clog 2 p + 64
  obtain ⟨n, hn_eq⟩ : ∃ n, n = (16 * r) ^ 4 := ⟨_, rfl⟩
  obtain ⟨-, hssqrt, hn40⟩ := pow_four_sixteen_sqrt_bounds (r := r) (by dsimp only [r]; omega)
  rw [← hn_eq] at hssqrt hn40
  obtain ⟨ls, hls, hbot, hlen, hd⟩ := hfam n
  have hdt : d * Nat.clog 2 p + 2 ≤ n.sqrt.sqrt / 16 := by
    rw [hssqrt]; dsimp only [r]; omega
  have hlb := two_pow_div_eight_lt_length_cliqueColoring_zmod hp hn40 (Nat.lt_succ_self _)
    (by omega) hls hbot hd hdt
  have h2k : 2 ^ k ≤ 2 ^ (n.sqrt.sqrt / 8) :=
    Nat.pow_le_pow_right (by omega) (by rw [hssqrt]; dsimp only [r]; omega)
  exact (h2k.trans_lt hlb).not_ge (hlen.trans (le_of_lt (hn_eq ▸ hk)))

private theorem exists_cliqueColoring_param_of_poly {f g : ℕ → ℕ}
    (hf : PolynomiallyBounded f) (hg : PolynomiallyBounded g) (d : ℕ) :
    ∃ n : ℕ, 2 ^ 40 ≤ n ∧
      d * Nat.clog 2 (2 * g n * ((n.sqrt + 1) * n) + 1) + 2 ≤ n.sqrt.sqrt / 16 ∧
      f n < 2 ^ (n.sqrt.sqrt / 8) := by
  let N : ℕ → ℕ := fun k => (16 * ((d + 1) * (k + 1))) ^ 4
  have hN : PolynomiallyBounded N := by dsimp only [N]; fun_prop
  have hf' : PolynomiallyBounded fun k => f (N k) := hf.comp hN
  have hh' : PolynomiallyBounded fun k =>
      2 * g (N k) * (((16 * ((d + 1) * (k + 1))) ^ 2 + 1) * N k) + 1 := by
    have hgN : PolynomiallyBounded fun k => g (N k) := hg.comp hN
    have hq : PolynomiallyBounded fun k => ((16 * ((d + 1) * (k + 1))) ^ 2 + 1) * N k := by
      dsimp only [N]; fun_prop
    fun_prop
  obtain ⟨k, ⟨hfk, hhk⟩, hk64⟩ :=
    ((hf'.eventually_lt_two_pow.and hh'.eventually_lt_two_pow).and
      (Filter.eventually_ge_atTop 64)).exists
  let r := (d + 1) * (k + 1)
  have hr64 : 64 ≤ r := (by omega : 64 ≤ k + 1).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))
  obtain ⟨hsqrt, hssqrt, hn40⟩ := pow_four_sixteen_sqrt_bounds hr64
  refine ⟨N k, hn40, ?_, ?_⟩
  · have hclog : Nat.clog 2 (2 * g (N k) * (((N k).sqrt + 1) * N k) + 1) ≤ k := by
      rw [hsqrt]
      exact Nat.clog_le_of_le_pow (le_of_lt hhk)
    rw [hssqrt]
    have hmul : d * Nat.clog 2 (2 * g (N k) * (((N k).sqrt + 1) * N k) + 1) ≤ d * k :=
      Nat.mul_le_mul_left d hclog
    have hr : d * k + 2 ≤ r := by
      have hr_eq : r = d * k + d + k + 1 := by
        dsimp only [r]
        ring
      omega
    omega
  · rw [hssqrt]
    have hkr : k ≤ r := (Nat.le_succ k).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos d))
    exact hfk.trans_le (Nat.pow_le_pow_right (by omega) (by omega : k ≤ 16 * r / 8))

/-- **No polynomial-size, polynomial-weight fixed multi-variable width `Res(lin_ℤ)` refutations of
`CNF.cliqueColoring`**. -/
theorem not_exists_polynomiallyBounded_refutation_cliqueColoring_int (d : ℕ) :
    ¬ ∃ (f g : ℕ → ℕ), PolynomiallyBounded f ∧ PolynomiallyBounded g ∧
      ∀ n, ∃ ls : List (LinClause (Fin (edgeCount n) ⊕
          (Fin (n.sqrt + 1) × Fin n ⊕ Fin n × Fin n.sqrt)) ℤ),
        IsProof (cnfToLinClauses (CNF.cliqueColoring n (n.sqrt + 1) n.sqrt)) ls ∧
        (∅ : LinClause _ ℤ) ∈ ls ∧ ls.length ≤ f n ∧
        (∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d) ∧
        ∀ C ∈ ls, ∀ e ∈ C, 2 ≤ e.coeff.support.card →
          ∀ y, |e.coeff (.inr (.inl y))| ≤ g n := by
  rintro ⟨f, g, hf, hg, hfam⟩
  obtain ⟨n, hn40, hdt, hfn⟩ := exists_cliqueColoring_param_of_poly hf hg d
  obtain ⟨ls, hls, hbot, hlen, hd, hM⟩ := hfam n
  have hlb := two_pow_div_eight_lt_length_cliqueColoring_int hn40 (Nat.lt_succ_self _)
    (by omega) hls hbot hd hM hdt
  omega

/-- **No polynomial-size, polynomial-cleared-weight fixed multi-variable width `Res(lin_ℚ)`
refutations of `CNF.cliqueColoring`**. -/
theorem not_exists_polynomiallyBounded_refutation_cliqueColoring_rat (d : ℕ) :
    ¬ ∃ (f g : ℕ → ℕ), PolynomiallyBounded f ∧ PolynomiallyBounded g ∧
      ∀ n, ∃ ls : List (LinClause (Fin (edgeCount n) ⊕
          (Fin (n.sqrt + 1) × Fin n ⊕ Fin n × Fin n.sqrt)) ℚ),
        IsProof (cnfToLinClauses (CNF.cliqueColoring n (n.sqrt + 1) n.sqrt)) ls ∧
        (∅ : LinClause _ ℚ) ∈ ls ∧ ls.length ≤ f n ∧
        (∀ C ∈ ls, (C.filter fun e => 2 ≤ e.coeff.support.card).card ≤ d) ∧
        ∀ C ∈ ls, ∀ e ∈ C, 2 ≤ e.coeff.support.card →
          e.HasClearedWeight (fun w => ∃ y, w = .inr (.inl y)) (g n) := by
  rintro ⟨f, g, hf, hg, hfam⟩
  obtain ⟨n, hn40, hdt, hfn⟩ := exists_cliqueColoring_param_of_poly hf hg d
  obtain ⟨ls, hls, hbot, hlen, hd, hM⟩ := hfam n
  have hlb := two_pow_div_eight_lt_length_cliqueColoring_rat hn40 (Nat.lt_succ_self _)
    (by omega) hls hbot hd hM hdt
  omega

end CliqueColoringLowerBounds

end ResLin

end Cslib.Logic.PL
